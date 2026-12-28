//! What the output knows about the definitions and types of a program, in particular which definitions of the standard
//! library have a faster version in the C runtime.

use crate::code::{Code, Id, OwnedDef, Program};
use tautic_extracted::{Data, Facts, Module, Node, Ty, Type};
use tautic_kernel::term::{Fast, Name, Names};
use tautic_syntax::Session;

/// A version of a definition in the C runtime.
#[derive(Clone, Copy, Debug)]
pub struct Version {
    /// The file of the definition.
    pub file: &'static str,
    /// The name without `taut_`.
    pub function: &'static str,
    /// How it takes each argument: `o`wned or `r`ead.
    pub passing: &'static str,
    /// The version that takes its integers as plain numbers.
    pub raw: Option<&'static str>,
}

macro_rules! versions {
    ($($file:literal { $($name:literal $function:literal $passing:literal $($raw:literal)?;)* })*) => {
        const VERSIONS: &[(&str, Version)] = &[$($(($name, Version { file: $file, function: $function, passing: $passing,
            raw: versions!(@ $($raw)?) }),)*)*];
    };
    (@) => { None };
    (@ $raw:literal) => { Some($raw) };
}

versions! {
    "Array" {
        "arrayOf" "array_of" "o"; "arrayToList" "array_to_list" "o"; "arrayEmpty" "array_empty" ""; "arrayFill" "array_fill" "rr";
        "arraySize" "array_size" "r"; "arrayGet" "array_get" "rr" "array_get_at"; "arraySet" "array_set" "oro" "array_set_at";
        "arrayUpdate" "array_update" "orr" "array_update_at"; "arrayPush" "array_push" "oo"; "arrayPop" "array_pop" "o";
        "arrayFold" "array_fold" "ror"; "arraySort" "array_sort" "or"; "arraySortIntegers" "array_sort_integers" "o";
    }
    "Dict" {
        "dictEmpty" "dict_empty" ""; "dictGet" "dict_get" "rr"; "dictHas" "dict_has" "rr"; "dictPut" "dict_put" "ooo";
        "dictUpdate" "dict_update" "ooor"; "dictAlter" "dict_alter" "oor"; "dictRemove" "dict_remove" "or";
        "dictSize" "dict_size" "r"; "dictToList" "dict_to_list" "o"; "dictFold" "dict_fold" "ror";
    }
    "IntDict" {
        "intDictEmpty" "int_dict_empty" ""; "intDictGet" "int_dict_get" "rr" "int_dict_get_at";
        "intDictHas" "int_dict_has" "rr" "int_dict_has_at"; "intDictPut" "int_dict_put" "oro" "int_dict_put_at";
        "intDictUpdate" "int_dict_update" "oror" "int_dict_update_at"; "intDictAlter" "int_dict_alter" "orr" "int_dict_alter_at";
        "intDictRemove" "int_dict_remove" "or" "int_dict_remove_at"; "intDictSize" "int_dict_size" "r";
        "intDictToList" "int_dict_to_list" "o"; "intDictFold" "int_dict_fold" "ror";
    }
    "Bytes" {
        "bytesOf" "bytes_of" "o"; "bytesToList" "bytes_to_list" "o"; "bytesEmpty" "bytes_empty" ""; "bytesSize" "bytes_size" "r";
        "bytesGet" "bytes_get" "rr" "bytes_get_at"; "bytesSlice" "bytes_slice" "rrr"; "bytesConcat" "bytes_concat" "or";
        "bytesIndexOf" "bytes_index_of" "rrr"; "textBytes" "text_bytes_of" "r"; "bytesText" "bytes_text" "r";
    }
    "Hash" {
        "sha256" "hash_sha256" "o"; "hmacSha256" "hash_hmac" "oo"; "pbkdf2Sha256" "hash_pbkdf2" "oor";
        "pbkdf2More" "hash_pbkdf2_more" "oor";
    }
    "Bits" {
        "bitAnd" "bits_and" "rr"; "bitOr" "bits_or" "rr"; "bitXor" "bits_xor" "rr"; "shiftLeft" "bits_shl" "rr";
        "shiftRight" "bits_shr" "rr";
    }
    "Float" {
        "floatAdd" "float_add" "rr"; "floatSub" "float_sub" "rr"; "floatMul" "float_mul" "rr"; "floatDiv" "float_div" "rr";
        "floatEquals" "float_equals" "rr"; "floatLess" "float_less" "rr"; "floatAtMost" "float_at_most" "rr";
        "floatDecimal" "float_decimal" "rr"; "floatFixed" "float_fixed" "rr"; "floatSqrt" "float_sqrt" "r";
        "floatNegate" "float_negate" "r"; "floatAbs" "float_abs" "r"; "floatIsNaN" "float_is_nan" "r"; "floatOf" "float_of" "r";
        "floatBits" "float_bits" "r"; "floatFromBits" "float_from_bits" "r"; "floatTruncate" "float_truncate" "r";
        "floatFloor" "float_floor" "r"; "floatText" "float_text" "r";
    }
}

/// A definition that is computed with floating point instructions.
#[derive(Clone, Copy, Debug)]
pub enum FloatOp {
    /// The function that computes the result.
    Call(&'static str),
    /// A comparison.
    Test(&'static str),
    /// From an integer.
    Of,
}

const FLOAT_OPS: &[(&str, FloatOp)] = {
    use FloatOp::*;
    &[
        ("floatAdd", Call("float_add")),
        ("floatSub", Call("float_sub")),
        ("floatMul", Call("float_mul")),
        ("floatDiv", Call("float_div")),
        ("floatSqrt", Call("llvm.sqrt.f64")),
        ("floatNegate", Call("float_negate")),
        ("floatAbs", Call("llvm.fabs.f64")),
        ("floatOf", Of),
        ("floatEquals", Test("oeq")),
        ("floatLess", Test("olt")),
        ("floatAtMost", Test("ole")),
        ("floatIsNaN", Test("uno")),
    ]
};

/// Literals of `Float64`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FloatConstant {
    NaN,
    Infinity,
    Decimal,
}

/// Definitions that the output treats in a special way.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Special {
    ArrayGet,
    IntDictGet,
    DictGet,
    ArrayFill,
    /// Folds of a collection.
    Fold,
    /// Only reads its arguments and returns a word.
    Size,
    NumberToInt,
}

const SPECIALS: &[(&str, Special)] = {
    use Special::*;
    &[
        ("arrayGet", ArrayGet),
        ("intDictGet", IntDictGet),
        ("dictGet", DictGet),
        ("arrayFill", ArrayFill),
        ("arrayFold", Fold),
        ("dictFold", Fold),
        ("intDictFold", Fold),
        ("arraySize", Size),
        ("dictSize", Size),
        ("dictHas", Size),
        ("intDictSize", Size),
        ("intDictHas", Size),
        ("bigUIntToBigInt", NumberToInt),
    ]
};

#[derive(Clone, Copy, Default)]
pub struct About {
    pub version: Option<Version>,
    /// The way in which the version takes its arguments is not that of the definition.
    pub unexpected: bool,
    pub float_op: Option<FloatOp>,
    pub constant: Option<FloatConstant>,
    pub special: Option<Special>,
    /// A function that finds an element of a collection.
    pub lookup: bool,
}

pub struct Library<'a> {
    pub p: &'a Program,
    pub m: &'a Module,
    data: Fast<Name, u32>,
    defs: Fast<Name, u32>,
    about: Vec<About>,
    words: Vec<bool>,
    /// Types whose values the runtime represents in its own way.
    built_in: Vec<Name>,
    float: Option<Name>,
    pub rc: Option<Name>,
}

impl<'a> Library<'a> {
    pub fn new(p: &'a Program, names: &Names, facts: &Facts, session: &Session) -> Library<'a> {
        let m = &p.module;
        let from = |n: Name, file: &str| {
            let Some(at) = facts.sites.get(&n) else { return false };
            let path = &session.sources[at.file as usize].path;
            path.rsplit(['/', '\\']).next().is_some_and(|last| last.contains(&format!("{file}.taut")))
        };
        let types = [("Array", "Array"), ("Dict", "Dict"), ("IntDict", "IntDict"), ("Float64", "Float"), ("Bytes", "Host")];
        let built_in: Vec<Name> = types.iter().filter_map(|(n, file)| names.find(n).filter(|n| from(*n, file))).collect();
        let is_built_in = |n: &str| names.find(n).is_some_and(|n| built_in.contains(&n));
        let float = is_built_in("Float64");
        let mut known: Fast<Name, About> = Fast::default();
        for (n, v) in VERSIONS {
            let Some(n) = names.find(n) else { continue };
            let usable = match v.file {
                "Hash" => facts.fast.contains_key(&n),
                "Bits" => true,
                "Float" => float,
                file => is_built_in(file),
            };
            if usable && from(n, v.file) {
                let about = known.entry(n).or_default();
                about.version = Some(*v);
                about.lookup = matches!(v.function, "array_get" | "dict_get" | "int_dict_get");
            }
        }
        for (n, op) in FLOAT_OPS {
            if let Some(n) = names.find(n).filter(|n| float && from(*n, "Float")) {
                known.entry(n).or_default().float_op = Some(*op);
            }
        }
        let constants = [("floatNaN", FloatConstant::NaN), ("floatInfinity", FloatConstant::Infinity), ("floatDecimal", FloatConstant::Decimal)];
        for (n, c) in constants {
            if let Some(n) = names.find(n).filter(|n| float && from(*n, "Float")) {
                known.entry(n).or_default().constant = Some(c);
            }
        }
        for (n, s) in SPECIALS {
            if let Some(n) = names.find(n) {
                known.entry(n).or_default().special = Some(*s);
            }
        }
        let about = p.defs.iter().map(|d| {
            let mut about = known.get(&d.name).copied().unwrap_or_default();
            about.unexpected = about.version.is_some_and(|v| !d.params.iter().map(|p| if p.1 { b'o' } else { b'r' }).eq(v.passing.bytes()));
            about
        });
        let about = about.collect();
        let data: Fast<Name, u32> = m.data.iter().enumerate().map(|(i, d)| (d.name, i as u32)).collect();
        let is_word = |t: usize| match m.types.get(Ty(t as u32)) {
            Type::Unit => true,
            Type::Data(n, _) => data.get(&n).is_some_and(|d| m.data[*d as usize].constructors.iter().all(|c| c.fields.is_empty())),
            _ => false,
        };
        let words = (0..m.types.len()).map(is_word).collect();
        let defs = p.defs.iter().enumerate().map(|(i, d)| (d.name, i as u32)).collect();
        let float = names.find("Float64");
        Library { p, m, data, defs, about, words, built_in, float, rc: names.find("Rc") }
    }

    pub fn def(&self, name: Name) -> &'a OwnedDef {
        &self.p.defs[self.defs[&name] as usize]
    }
    pub fn find(&self, name: Name) -> Option<&'a OwnedDef> {
        self.defs.get(&name).map(|d| &self.p.defs[*d as usize])
    }
    pub fn about(&self, name: Name) -> &About {
        &self.about[self.defs[&name] as usize]
    }
    pub fn version(&self, name: Name) -> Option<Version> {
        self.about(name).version
    }
    pub fn data(&self, name: Name) -> Option<&'a Data> {
        self.data.get(&name).map(|d| &self.m.data[*d as usize])
    }
    /// The position of a constructor in its type.
    pub fn tag(&self, ind: Name, ctor: Name) -> i64 {
        self.data(ind).and_then(|d| d.constructors.iter().position(|c| c.name == ctor)).map_or(-1, |i| i as i64)
    }
    /// Types whose values are always a single word. They need no owner.
    pub fn is_word(&self, t: Ty) -> bool {
        self.words[t.0 as usize]
    }
    pub fn is_built_in(&self, ind: Name) -> bool {
        self.built_in.contains(&ind)
    }
    /// Whether values of `Float64` are those of the library.
    pub fn floats(&self) -> bool {
        self.float.is_some_and(|f| self.is_built_in(f))
    }
    /// Whether a type is called `Float64`.
    pub fn is_named_float(&self, t: Ty) -> bool {
        matches!(self.m.types.get(t), Type::Data(n, _) if Some(n) == self.float)
    }
    pub fn is_float(&self, t: Ty) -> bool {
        self.is_named_float(t) && self.floats()
    }
    /// The number of a literal that fits into 64 bits.
    pub fn small_literal(&self, c: Id) -> Option<i64> {
        match self.p.get(c) {
            Code::Literal(e) => if let Node::Int(n) = self.m.get(e) { Some(n) } else { None },
            _ => None,
        }
    }
    /// The type of a variable.
    pub fn ty(&self, v: crate::code::Var) -> Ty {
        self.p.var(v).ty
    }
}
