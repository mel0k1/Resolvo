use super::{Binary, Format, Section, SectionFlags};

pub fn parse(data: &[u8], base: u64) -> Result<Binary, String> {
    if data.is_empty() {
        return Err("empty raw file".into());
    }
    Ok(Binary {
        format: Format::Raw,
        base,
        entry: base,
        sections: vec![Section {
            name: "raw".into(),
            va: base,
            vsize: data.len() as u64,
            bytes: data.to_vec(),
            flags: SectionFlags {
                r: true,
                w: false,
                x: true,
            },
        }],
        symbols: Vec::new(),
    })
}
