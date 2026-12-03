#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CType {
    Void,
    Int,
    I64,
    U8,
    U16,
    U32,
    U64,
    USize,
    CharP,
    ConstCharP,
    VoidP,
    ConstVoidP,
}

impl CType {
    pub fn name(self) -> &'static str {
        match self {
            CType::Void => "void",
            CType::Int => "int",
            CType::I64 => "int64_t",
            CType::U8 => "uint8_t",
            CType::U16 => "uint16_t",
            CType::U32 => "uint32_t",
            CType::U64 => "uint64_t",
            CType::USize => "size_t",
            CType::CharP => "char *",
            CType::ConstCharP => "const char *",
            CType::VoidP => "void *",
            CType::ConstVoidP => "const void *",
        }
    }

    pub fn is_ptr(self) -> bool {
        matches!(
            self,
            CType::CharP | CType::ConstCharP | CType::VoidP | CType::ConstVoidP
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Model {
    None,
    StrLen,
    Alloc,
    Free,
}

pub struct ExtSig {
    pub name: &'static str,
    pub ret: CType,
    pub args: &'static [CType],
    pub varargs: bool,
    pub model: Model,
}

const VOIDP: CType = CType::VoidP;
const CVOIDP: CType = CType::ConstVoidP;
const CHARP: CType = CType::CharP;
const CCHARP: CType = CType::ConstCharP;
const USIZE: CType = CType::USize;
const INT: CType = CType::Int;

pub static EXTERNS: &[ExtSig] = &[
    ExtSig {
        name: "strlen",
        ret: CType::USize,
        args: &[CCHARP],
        varargs: false,
        model: Model::StrLen,
    },
    ExtSig {
        name: "malloc",
        ret: VOIDP,
        args: &[USIZE],
        varargs: false,
        model: Model::Alloc,
    },
    ExtSig {
        name: "calloc",
        ret: VOIDP,
        args: &[USIZE, USIZE],
        varargs: false,
        model: Model::Alloc,
    },
    ExtSig {
        name: "realloc",
        ret: VOIDP,
        args: &[VOIDP, USIZE],
        varargs: false,
        model: Model::Alloc,
    },
    ExtSig {
        name: "free",
        ret: CType::Void,
        args: &[VOIDP],
        varargs: false,
        model: Model::Free,
    },
    ExtSig {
        name: "memcpy",
        ret: VOIDP,
        args: &[VOIDP, CVOIDP, USIZE],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "memmove",
        ret: VOIDP,
        args: &[VOIDP, CVOIDP, USIZE],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "memset",
        ret: VOIDP,
        args: &[VOIDP, INT, USIZE],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "memcmp",
        ret: INT,
        args: &[CVOIDP, CVOIDP, USIZE],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "strcpy",
        ret: CHARP,
        args: &[CHARP, CCHARP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "strncpy",
        ret: CHARP,
        args: &[CHARP, CCHARP, USIZE],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "strcmp",
        ret: INT,
        args: &[CCHARP, CCHARP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "strncmp",
        ret: INT,
        args: &[CCHARP, CCHARP, USIZE],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "strdup",
        ret: CHARP,
        args: &[CCHARP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "puts",
        ret: INT,
        args: &[CCHARP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "putchar",
        ret: INT,
        args: &[INT],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "printf",
        ret: INT,
        args: &[CCHARP],
        varargs: true,
        model: Model::None,
    },
    ExtSig {
        name: "sprintf",
        ret: INT,
        args: &[CHARP, CCHARP],
        varargs: true,
        model: Model::None,
    },
    ExtSig {
        name: "snprintf",
        ret: INT,
        args: &[CHARP, USIZE, CCHARP],
        varargs: true,
        model: Model::None,
    },
    ExtSig {
        name: "exit",
        ret: CType::Void,
        args: &[INT],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "abort",
        ret: CType::Void,
        args: &[],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "atoi",
        ret: INT,
        args: &[CCHARP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "rand",
        ret: INT,
        args: &[],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "srand",
        ret: CType::Void,
        args: &[CType::U32],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "time",
        ret: CType::I64,
        args: &[VOIDP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "fopen",
        ret: VOIDP,
        args: &[CCHARP, CCHARP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "fclose",
        ret: INT,
        args: &[VOIDP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "fread",
        ret: USIZE,
        args: &[VOIDP, USIZE, USIZE, VOIDP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "fwrite",
        ret: USIZE,
        args: &[CVOIDP, USIZE, USIZE, VOIDP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "fseek",
        ret: INT,
        args: &[VOIDP, INT, INT],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "ftell",
        ret: INT,
        args: &[VOIDP],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "qsort",
        ret: CType::Void,
        args: &[VOIDP, USIZE, USIZE, CType::U64],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "abs",
        ret: INT,
        args: &[INT],
        varargs: false,
        model: Model::None,
    },
    ExtSig {
        name: "labs",
        ret: CType::I64,
        args: &[CType::I64],
        varargs: false,
        model: Model::None,
    },
];

pub fn lookup(name: &str) -> Option<&'static ExtSig> {
    EXTERNS.iter().find(|e| e.name == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strlen_signature() {
        let s = lookup("strlen").unwrap();
        assert_eq!(s.ret, CType::USize);
        assert_eq!(s.args, &[CType::ConstCharP]);
        assert_eq!(s.model, Model::StrLen);
    }

    #[test]
    fn printf_is_varargs() {
        let s = lookup("printf").unwrap();
        assert!(s.varargs);
        assert_eq!(s.ret, CType::Int);
    }

    #[test]
    fn malloc_models_alloc() {
        let s = lookup("malloc").unwrap();
        assert_eq!(s.model, Model::Alloc);
        assert_eq!(s.args, &[CType::USize]);
    }

    #[test]
    fn unknown_name_is_none() {
        assert!(lookup("definitely_not_libc").is_none());
    }
}
