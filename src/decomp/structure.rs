use crate::ir::*;
use std::collections::{BTreeMap, HashMap, HashSet};

pub fn successors_of(b: &IRBlock) -> Vec<u64> {
    match &b.term {
        Term::Branch(_, t, fl) => {
            if t == fl {
                vec![*t]
            } else {
                vec![*t, *fl]
            }
        }
        Term::Goto(t) => vec![*t],
        Term::Fall(t) => vec![*t],
        Term::Switch(_, cases, def) => {
            let mut v: Vec<u64> = cases.iter().map(|(_, t)| *t).collect();
            if let Some(d) = def {
                v.push(*d);
            }
            v
        }
        _ => vec![],
    }
}

fn reachable_from(blocks: &BTreeMap<u64, IRBlock>, entry: u64) -> HashSet<u64> {
    let mut seen = HashSet::new();
    let mut work = vec![entry];
    while let Some(a) = work.pop() {
        if !seen.insert(a) {
            continue;
        }
        if let Some(b) = blocks.get(&a) {
            for t in successors_of(b) {
                work.push(t);
            }
        }
    }
    seen
}

fn rpo(blocks: &BTreeMap<u64, IRBlock>, entry: u64, reach: &HashSet<u64>) -> Vec<u64> {
    let mut post = Vec::new();
    let mut seen = HashSet::new();
    let mut work = vec![(entry, 0usize)];
    while let Some((a, idx)) = work.pop() {
        if idx == 0 {
            if !seen.insert(a) {
                continue;
            }
            work.push((a, 1));
            if let Some(b) = blocks.get(&a) {
                for s in successors_of(b) {
                    if reach.contains(&s) {
                        work.push((s, 0));
                    }
                }
            }
        } else {
            post.push(a);
        }
    }
    post.reverse();
    post
}

use petgraph::algo::dominators::simple_fast;
use petgraph::graph::{DiGraph, NodeIndex};

const PDOM_EXIT: u64 = u64::MAX;

struct DomTree {
    idom: HashMap<u64, u64>,
}

impl DomTree {
    fn chain(&self, mut a: u64, out: &mut HashSet<u64>) {
        out.insert(a);
        while let Some(p) = self.idom.get(&a) {
            out.insert(*p);
            a = *p;
        }
    }

    fn dominates(&self, h: u64, t: u64) -> bool {
        let mut cur = t;
        loop {
            if cur == h {
                return true;
            }
            match self.idom.get(&cur) {
                Some(p) => cur = *p,
                None => return false,
            }
        }
    }
}

fn collect_doms(g: &DiGraph<u64, ()>, root: NodeIndex) -> DomTree {
    let doms = simple_fast(g, root);
    let mut idom = HashMap::new();
    for node in g.node_indices() {
        if node == root {
            continue;
        }
        if let Some(parent) = doms.immediate_dominator(node) {
            idom.insert(g[node], g[parent]);
        }
    }
    DomTree { idom }
}

fn build_doms(
    order: &[u64],
    entry: u64,
    reach: &HashSet<u64>,
    succs: &HashMap<u64, Vec<u64>>,
) -> DomTree {
    let mut g = DiGraph::new();
    let mut idx: HashMap<u64, NodeIndex> = HashMap::new();
    for &a in order {
        if reach.contains(&a) {
            idx.insert(a, g.add_node(a));
        }
    }
    for (&a, ss) in succs {
        if let Some(&ai) = idx.get(&a) {
            for s in ss {
                if let Some(&si) = idx.get(s) {
                    g.add_edge(ai, si, ());
                }
            }
        }
    }
    let root = idx[&entry];
    collect_doms(&g, root)
}

fn build_pdoms(
    order: &[u64],
    exits: &[u64],
    succs: &HashMap<u64, Vec<u64>>,
    reach: &HashSet<u64>,
) -> DomTree {
    let mut g = DiGraph::new();
    let mut idx: HashMap<u64, NodeIndex> = HashMap::new();
    for &a in order {
        if reach.contains(&a) {
            idx.insert(a, g.add_node(a));
        }
    }
    let exit_node = g.add_node(PDOM_EXIT);
    for (&a, ss) in succs {
        if let Some(&ai) = idx.get(&a) {
            for s in ss {
                if let Some(&si) = idx.get(s) {
                    g.add_edge(si, ai, ());
                }
            }
        }
    }
    for e in exits {
        if let Some(&ei) = idx.get(e) {
            g.add_edge(exit_node, ei, ());
        }
    }
    collect_doms(&g, exit_node)
}

struct LoopInfo {
    body: HashSet<u64>,
    primary_exit: Option<u64>,
}

fn find_loops(
    blocks: &BTreeMap<u64, IRBlock>,
    reach: &HashSet<u64>,
    doms: &DomTree,
) -> HashMap<u64, LoopInfo> {
    let mut headers: HashMap<u64, HashSet<u64>> = HashMap::new();
    for (&a, b) in blocks {
        if !reach.contains(&a) {
            continue;
        }
        for t in successors_of(b) {
            if doms.dominates(t, a) {
                headers.entry(t).or_default().insert(a);
            }
        }
    }
    let mut out = HashMap::new();
    for (h, latches) in headers {
        let mut body: HashSet<u64> = HashSet::new();
        body.insert(h);
        let mut work: Vec<u64> = latches.iter().copied().collect();
        while let Some(n) = work.pop() {
            if !body.insert(n) {
                continue;
            }
            for p in blocks
                .iter()
                .filter(|(a, bb)| reach.contains(a) && successors_of(bb).contains(&n))
                .map(|(a, _)| *a)
            {
                if p != h && !body.contains(&p) {
                    work.push(p);
                }
            }
        }
        body.insert(h);
        let mut exits = HashSet::new();
        for &n in &body {
            if let Some(b) = blocks.get(&n) {
                for t in successors_of(b) {
                    if !body.contains(&t) {
                        exits.insert(t);
                    }
                }
            }
        }
        let primary_exit = if exits.len() == 1 {
            exits.iter().next().copied()
        } else {
            None
        };
        out.insert(h, LoopInfo { body, primary_exit });
    }
    out
}

fn ncpd(pdoms: &DomTree, a: u64, b: u64) -> Option<u64> {
    let mut chain_a = HashSet::new();
    pdoms.chain(a, &mut chain_a);
    let mut cur = b;
    loop {
        if chain_a.contains(&cur) {
            return Some(cur);
        }
        match pdoms.idom.get(&cur) {
            Some(p) => cur = *p,
            None => return None,
        }
    }
}

enum LoopCtx<'a> {
    Root,
    InLoop {
        header: u64,
        body: &'a HashSet<u64>,
        primary_exit: Option<u64>,
    },
}

pub struct Structurer<'a> {
    blocks: &'a BTreeMap<u64, IRBlock>,
    loops: HashMap<u64, LoopInfo>,
    pdoms: DomTree,
    emitted: HashSet<u64>,
    labels: HashSet<u64>,
    names: &'a HashMap<u64, String>,
    ret_void: bool,
    pub lines: Vec<String>,
    depth: usize,
}

const MAX_DEPTH: usize = 48;

impl<'a> Structurer<'a> {
    fn label(&self, addr: u64) -> String {
        format!("L_{addr:x}")
    }

    fn emit_label_if_needed(&mut self, addr: u64) {
        if self.labels.remove(&addr) {
            self.lines.push(format!("{}:;", self.label(addr)));
        }
    }

    fn emit_stmt(&mut self, s: &Stmt) {
        let line = crate::decomp::emit::stmt_str(s, self.names);
        if !line.is_empty() {
            self.lines.push(line);
        }
    }

    fn render_loop(&mut self, header: u64, ctx: &LoopCtx) -> Option<u64> {
        if self.emitted.contains(&header)
            || !self.blocks.contains_key(&header)
            || self.depth > MAX_DEPTH
        {
            return None;
        }
        let loop_primary = match self.loops.get(&header) {
            Some(l) => l.primary_exit,
            None => return None,
        };
        let body = self.loops[&header].body.clone();
        let block = &self.blocks[&header];
        let mut stay: Option<Expr> = None;
        let mut in_body_start = header;
        let mut exit_target: Option<u64> = None;
        let mut header_empty = false;
        if let Term::Branch(c, t, f) = &block.term {
            let tin = body.contains(t);
            let fin = body.contains(f);
            let is_loop_stmt = |b: &IRBlock| !b.stmts.iter().all(|s| matches!(s, Stmt::Nop));
            header_empty = !is_loop_stmt(block);
            if tin && !fin {
                if *t == header {
                    stay = Some(c.clone());
                    in_body_start = header;
                    header_empty = false;
                } else {
                    stay = Some(c.clone());
                    in_body_start = *t;
                }
                exit_target = Some(*f);
            } else if fin && !tin {
                if *f == header {
                    stay = Some(crate::ir::simplify_neg(c.clone()));
                    in_body_start = header;
                    header_empty = false;
                } else {
                    stay = Some(crate::ir::simplify_neg(c.clone()));
                    in_body_start = *f;
                }
                exit_target = Some(*t);
            }
        }
        let inner = LoopCtx::InLoop {
            header,
            body: &body,
            primary_exit: exit_target.or(loop_primary),
        };
        self.emitted.insert(header);
        let body_ret;
        match stay {
            Some(sc) if header_empty => {
                self.lines
                    .push(format!("while ({}) {{", crate::decomp::emit::expr_str(&sc)));
                self.depth += 1;
                body_ret = self.render_from(in_body_start, &inner, None);
                self.depth -= 1;
                self.lines.push("}".into());
            }
            Some(sc) => {
                self.lines.push("while (true) {".into());
                self.depth += 1;
                self.emit_label_if_needed(header);
                let hb = &self.blocks[&header];
                for s in &hb.stmts {
                    self.emit_stmt(s);
                }
                let neg = crate::ir::simplify_neg(sc);
                self.lines.push(format!(
                    "if ({}) break;",
                    crate::decomp::emit::expr_str(&neg)
                ));
                body_ret = self.render_from(in_body_start, &inner, None);
                self.depth -= 1;
                self.lines.push("}".into());
            }
            None => {
                self.lines.push("while (true) {".into());
                self.depth += 1;
                body_ret = self.render_from(header, &inner, None);
                self.depth -= 1;
                self.lines.push("}".into());
            }
        }
        let _ = ctx;
        body_ret.or(exit_target).or(loop_primary)
    }

    fn render_from(&mut self, start: u64, ctx: &LoopCtx, stop: Option<u64>) -> Option<u64> {
        if self.depth > MAX_DEPTH {
            return None;
        }
        let mut addr = start;
        loop {
            if Some(addr) == stop
                || !self.blocks.contains_key(&addr)
                || self.emitted.contains(&addr)
            {
                return None;
            }
            let is_header = self.loops.contains_key(&addr);
            if is_header {
                let exit = self.render_loop(addr, ctx);
                match exit {
                    Some(e) if self.blocks.contains_key(&e) && !self.emitted.contains(&e) => {
                        addr = e;
                        continue;
                    }
                    _ => return None,
                }
            }
            self.emitted.insert(addr);
            self.emit_label_if_needed(addr);
            let block = self.blocks[&addr].clone();
            for s in &block.stmts {
                self.emit_stmt(s);
            }
            match &block.term {
                Term::Ret(v) => {
                    let bare_rax = matches!(v, Some(Expr::Var(r)) if r.slot == 0);
                    if self.ret_void && bare_rax {
                        self.lines.push("return;".into());
                    } else {
                        match v {
                            Some(e) => self
                                .lines
                                .push(format!("return {};", crate::decomp::emit::expr_str(e))),
                            None => self.lines.push("return;".into()),
                        }
                    }
                    return None;
                }
                Term::Stop => return None,
                Term::Fall(t) => {
                    if let LoopCtx::InLoop { body, .. } = ctx {
                        if !body.contains(t) {
                            return Some(*t);
                        }
                    }
                    addr = *t;
                }
                Term::Goto(t) => {
                    if let LoopCtx::InLoop {
                        header,
                        primary_exit,
                        ..
                    } = ctx
                    {
                        if *t == *header {
                            self.lines.push("continue;".into());
                            return None;
                        }
                        if Some(*t) == *primary_exit {
                            self.lines.push("break;".into());
                            return Some(*t);
                        }
                    }
                    if self.emitted.contains(t) || !self.blocks.contains_key(t) {
                        self.labels.insert(*t);
                        self.lines.push(format!("goto {};", self.label(*t)));
                        return None;
                    }
                    if self.loops.contains_key(t) {
                        let exit = self.render_loop(*t, ctx);
                        match exit {
                            Some(e)
                                if self.blocks.contains_key(&e) && !self.emitted.contains(&e) =>
                            {
                                addr = e;
                                continue;
                            }
                            _ => return None,
                        }
                    }
                    addr = *t;
                }
                Term::Switch(idx, cases, def) => {
                    self.lines.push(format!(
                        "switch ({}) {{",
                        crate::decomp::emit::expr_str(idx)
                    ));
                    for (v, t) in cases {
                        self.labels.insert(*t);
                        self.lines
                            .push(format!("  case {v}: goto {};", self.label(*t)));
                    }
                    if let Some(d) = def {
                        self.labels.insert(*d);
                        self.lines
                            .push(format!("  default: goto {};", self.label(*d)));
                    }
                    self.lines.push("}".into());
                    return None;
                }
                Term::Branch(c, t, f) => {
                    if t == f {
                        addr = *t;
                        continue;
                    }
                    if let LoopCtx::InLoop {
                        header,
                        body,
                        primary_exit,
                    } = ctx
                    {
                        if *t == *header {
                            self.lines.push(format!(
                                "if ({}) continue;",
                                crate::decomp::emit::expr_str(c)
                            ));
                            if !body.contains(f) {
                                return Some(*f);
                            }
                            addr = *f;
                            continue;
                        }
                        if *f == *header {
                            let neg = crate::ir::simplify_neg(c.clone());
                            self.lines.push(format!(
                                "if ({}) continue;",
                                crate::decomp::emit::expr_str(&neg)
                            ));
                            if !body.contains(t) {
                                return Some(*t);
                            }
                            addr = *t;
                            continue;
                        }
                        let t_out = !body.contains(t);
                        let f_out = !body.contains(f);
                        if t_out && !f_out {
                            if Some(*t) == *primary_exit {
                                self.lines.push(format!(
                                    "if ({}) break;",
                                    crate::decomp::emit::expr_str(c)
                                ));
                                addr = *f;
                                continue;
                            } else {
                                self.labels.insert(*t);
                                self.lines.push(format!(
                                    "if ({}) goto {};",
                                    crate::decomp::emit::expr_str(c),
                                    self.label(*t)
                                ));
                                addr = *f;
                                continue;
                            }
                        }
                        if f_out && !t_out {
                            if Some(*f) == *primary_exit {
                                let neg = crate::ir::simplify_neg(c.clone());
                                self.lines.push(format!(
                                    "if ({}) break;",
                                    crate::decomp::emit::expr_str(&neg)
                                ));
                                addr = *t;
                                continue;
                            } else {
                                self.labels.insert(*f);
                                let neg = crate::ir::simplify_neg(c.clone());
                                self.lines.push(format!(
                                    "if ({}) goto {};",
                                    crate::decomp::emit::expr_str(&neg),
                                    self.label(*f)
                                ));
                                addr = *t;
                                continue;
                            }
                        }
                    }
                    let join = ncpd(&self.pdoms, *t, *f);
                    let mut body_lines: Vec<String> = Vec::new();
                    if join == Some(*t) {
                        let neg = crate::ir::simplify_neg(c.clone());
                        self.lines
                            .push(format!("if ({}) {{", crate::decomp::emit::expr_str(&neg)));
                        self.depth += 1;
                        self.render_from(*f, ctx, join);
                        self.depth -= 1;
                        self.lines.push("}".into());
                    } else if join == Some(*f) {
                        self.lines
                            .push(format!("if ({}) {{", crate::decomp::emit::expr_str(c)));
                        self.depth += 1;
                        self.render_from(*t, ctx, join);
                        self.depth -= 1;
                        self.lines.push("}".into());
                    } else {
                        self.lines
                            .push(format!("if ({}) {{", crate::decomp::emit::expr_str(c)));
                        self.depth += 1;
                        let saved = self.lines.len();
                        self.render_from(*t, ctx, join);
                        self.depth -= 1;
                        body_lines.clear();
                        let _ = (saved, &mut body_lines);
                        self.lines.push("} else {".into());
                        self.depth += 1;
                        self.render_from(*f, ctx, join);
                        self.depth -= 1;
                        self.lines.push("}".into());
                    }
                    match join {
                        Some(j) if !self.emitted.contains(&j) => {
                            addr = j;
                            continue;
                        }
                        _ => return None,
                    }
                }
            }
        }
    }
}

pub fn structure_with_names(
    f: &IRFunction,
    names: &HashMap<u64, String>,
    ret_void: bool,
) -> Vec<String> {
    let entry = if f.blocks.contains_key(&f.addr) {
        f.addr
    } else {
        match f.blocks.keys().next() {
            Some(a) => *a,
            None => return Vec::new(),
        }
    };
    let reach = reachable_from(&f.blocks, entry);
    let order = rpo(&f.blocks, entry, &reach);
    let mut preds: HashMap<u64, Vec<u64>> = HashMap::new();
    let mut succs: HashMap<u64, Vec<u64>> = HashMap::new();
    for (&a, b) in &f.blocks {
        if !reach.contains(&a) {
            continue;
        }
        let ss = successors_of(b);
        succs.insert(a, ss.clone());
        for s in ss {
            preds.entry(s).or_default().push(a);
        }
    }
    let doms = build_doms(&order, entry, &reach, &succs);
    let exits: Vec<u64> = f
        .blocks
        .iter()
        .filter(|(a, b)| reach.contains(a) && successors_of(b).is_empty())
        .map(|(a, _)| *a)
        .collect();
    let pdoms = build_pdoms(&order, &exits, &succs, &reach);
    let loops = find_loops(&f.blocks, &reach, &doms);
    let mut st = Structurer {
        blocks: &f.blocks,
        loops,
        pdoms,
        emitted: HashSet::new(),
        labels: HashSet::new(),
        names,
        ret_void,
        lines: Vec::new(),
        depth: 0,
    };
    let mut chain = st.render_from(entry, &LoopCtx::Root, None);
    for _ in 0..8 {
        match chain {
            Some(e) if !st.emitted.contains(&e) => {
                chain = st.render_from(e, &LoopCtx::Root, None);
            }
            _ => break,
        }
    }
    let remaining: Vec<u64> = f
        .blocks
        .keys()
        .copied()
        .filter(|a| !st.emitted.contains(a))
        .collect();
    for a in remaining {
        if st.emitted.contains(&a) {
            continue;
        }
        let _ = st.render_from(a, &LoopCtx::Root, None);
    }
    prune_unused_labels(st.lines)
}

fn prune_unused_labels(lines: Vec<String>) -> Vec<String> {
    let mut used: HashSet<String> = HashSet::new();
    for l in &lines {
        if let Some(pos) = l.find("goto L_") {
            let rest = &l[pos + 7..];
            let end = rest
                .find(|c: char| !c.is_ascii_hexdigit())
                .unwrap_or(rest.len());
            used.insert(format!("L_{}", &rest[..end]));
        }
    }
    let mut out = Vec::new();
    for l in lines {
        if l.ends_with(":;") {
            let name = l.trim_end_matches(":;").to_string();
            if used.contains(&name) {
                out.push(l);
            }
        } else {
            out.push(l);
        }
    }
    out
}
