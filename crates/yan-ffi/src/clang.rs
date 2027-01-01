//! What `yan ffi import` asks of libclang's C interface, which LLVM keeps stable from version to version. The library
//! is loaded when it is needed, so that `yan` runs, and builds, where there is none.

use std::ffi::{CStr, CString, c_char, c_int, c_longlong, c_uint, c_ulonglong, c_void};
use std::path::{Path, PathBuf};

#[repr(C)]
#[derive(Clone, Copy)]
struct RawString {
    data: *const c_void,
    flags: c_uint,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RawCursor {
    kind: c_int,
    xdata: c_int,
    data: [*const c_void; 3],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RawType {
    kind: c_int,
    data: [*mut c_void; 2],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RawLocation {
    data: [*const c_void; 2],
    at: c_uint,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RawRange {
    data: [*const c_void; 2],
    begin: c_uint,
    end: c_uint,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RawToken {
    words: [c_uint; 4],
    data: *mut c_void,
}

#[repr(C)]
struct UnsavedFile {
    name: *const c_char,
    contents: *const c_char,
    length: std::ffi::c_ulong,
}

type Visit = extern "C" fn(RawCursor, RawCursor, *mut c_void) -> c_int;

macro_rules! functions {
    ($($name:ident($($a:ty),*) $(-> $r:ty)?;)*) => {
        #[allow(non_snake_case)]
        struct Functions {
            $($name: unsafe extern "C" fn($($a),*) $(-> $r)?,)*
        }

        impl Functions {
            fn of(lib: &Loaded) -> Result<Functions, String> {
                Ok(Functions {
                    // SAFETY: the declarations below are those of `clang-c/Index.h`.
                    $($name: unsafe { std::mem::transmute::<*mut c_void, unsafe extern "C" fn($($a),*) $(-> $r)?>(
                        lib.find(stringify!($name))?,
                    ) },)*
                })
            }
        }
    };
}

functions! {
    clang_createIndex(c_int, c_int) -> *mut c_void;
    clang_disposeIndex(*mut c_void);
    clang_parseTranslationUnit2(*mut c_void, *const c_char, *const *const c_char, c_int, *mut UnsavedFile, c_uint, c_uint, *mut *mut c_void) -> c_int;
    clang_disposeTranslationUnit(*mut c_void);
    clang_getNumDiagnostics(*mut c_void) -> c_uint;
    clang_getDiagnostic(*mut c_void, c_uint) -> *mut c_void;
    clang_disposeDiagnostic(*mut c_void);
    clang_getDiagnosticSeverity(*mut c_void) -> c_int;
    clang_formatDiagnostic(*mut c_void, c_uint) -> RawString;
    clang_getCString(RawString) -> *const c_char;
    clang_disposeString(RawString);
    clang_getTranslationUnitCursor(*mut c_void) -> RawCursor;
    clang_visitChildren(RawCursor, Visit, *mut c_void) -> c_uint;
    clang_getCursorSpelling(RawCursor) -> RawString;
    clang_getCursorType(RawCursor) -> RawType;
    clang_getCursorLocation(RawCursor) -> RawLocation;
    clang_getCursorExtent(RawCursor) -> RawRange;
    clang_getCursorDefinition(RawCursor) -> RawCursor;
    clang_Cursor_isNull(RawCursor) -> c_int;
    clang_Cursor_isAnonymous(RawCursor) -> c_uint;
    clang_Cursor_isMacroFunctionLike(RawCursor) -> c_uint;
    clang_Cursor_isBitField(RawCursor) -> c_uint;
    clang_Cursor_getOffsetOfField(RawCursor) -> c_longlong;
    clang_getFieldDeclBitWidth(RawCursor) -> c_int;
    clang_Cursor_getNumArguments(RawCursor) -> c_int;
    clang_Cursor_getArgument(RawCursor, c_uint) -> RawCursor;
    clang_Cursor_getStorageClass(RawCursor) -> c_int;
    clang_Cursor_isFunctionInlined(RawCursor) -> c_uint;
    clang_getEnumConstantDeclValue(RawCursor) -> c_longlong;
    clang_getEnumDeclIntegerType(RawCursor) -> RawType;
    clang_getTypedefDeclUnderlyingType(RawCursor) -> RawType;
    clang_getTypeSpelling(RawType) -> RawString;
    clang_getCanonicalType(RawType) -> RawType;
    clang_isConstQualifiedType(RawType) -> c_uint;
    clang_getPointeeType(RawType) -> RawType;
    clang_getResultType(RawType) -> RawType;
    clang_isFunctionTypeVariadic(RawType) -> c_uint;
    clang_getArrayElementType(RawType) -> RawType;
    clang_getArraySize(RawType) -> c_longlong;
    clang_getTypeDeclaration(RawType) -> RawCursor;
    clang_Type_getSizeOf(RawType) -> c_longlong;
    clang_Type_getNamedType(RawType) -> RawType;
    clang_Type_getModifiedType(RawType) -> RawType;
    clang_Type_getNullability(RawType) -> c_int;
    clang_getExpansionLocation(RawLocation, *mut *mut c_void, *mut c_uint, *mut c_uint, *mut c_uint);
    clang_getFileName(*mut c_void) -> RawString;
    clang_tokenize(*mut c_void, RawRange, *mut *mut RawToken, *mut c_uint);
    clang_disposeTokens(*mut c_void, *mut RawToken, c_uint);
    clang_getTokenSpelling(*mut c_void, RawToken) -> RawString;
    clang_getTokenKind(RawToken) -> c_int;
    clang_Cursor_Evaluate(RawCursor) -> *mut c_void;
    clang_EvalResult_getKind(*mut c_void) -> c_int;
    clang_EvalResult_isUnsignedInt(*mut c_void) -> c_uint;
    clang_EvalResult_getAsUnsigned(*mut c_void) -> c_ulonglong;
    clang_EvalResult_getAsLongLong(*mut c_void) -> c_longlong;
    clang_EvalResult_getAsDouble(*mut c_void) -> f64;
    clang_EvalResult_getAsStr(*mut c_void) -> *const c_char;
    clang_EvalResult_dispose(*mut c_void);
}

/// A shared library that stays loaded.
struct Loaded(*mut c_void);

#[cfg(unix)]
impl Loaded {
    fn open(path: &str) -> Result<Loaded, String> {
        let name = CString::new(path).map_err(|e| e.to_string())?;
        // SAFETY: loading a library runs its initializers; the caller names a libclang.
        let p = unsafe { libc::dlopen(name.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        if !p.is_null() {
            return Ok(Loaded(p));
        }
        // SAFETY: the text is this thread's until the next call, and null where there is none.
        let why = unsafe { libc::dlerror() };
        if why.is_null() {
            return Err("it does not load".to_owned());
        }
        // SAFETY: as above.
        Err(unsafe { CStr::from_ptr(why) }
            .to_string_lossy()
            .into_owned())
    }

    fn find(&self, name: &str) -> Result<*mut c_void, String> {
        let c = CString::new(name).expect("a C name");
        // SAFETY: the library is loaded.
        let p = unsafe { libc::dlsym(self.0, c.as_ptr()) };
        if p.is_null() {
            return Err(format!(
                "this libclang has no `{name}`: `yan ffi import` needs LLVM 16 or later"
            ));
        }
        Ok(p)
    }
}

#[cfg(not(unix))]
impl Loaded {
    fn open(_: &str) -> Result<Loaded, String> {
        Err("not supported on this system yet".to_owned())
    }

    fn find(&self, name: &str) -> Result<*mut c_void, String> {
        Err(format!("no `{name}`"))
    }
}

/// Where a libclang is looked for after `YAN_LIBCLANG`, newest first, by name and then by path.
fn names() -> Vec<String> {
    let mut out = Vec::new();
    for v in (16..=30).rev() {
        out.push(format!("libclang-{v}.so.1"));
        out.push(format!("libclang.so.{v}"));
        out.push(format!("/usr/lib/llvm-{v}/lib/libclang.so.1"));
        out.push(format!("/opt/homebrew/opt/llvm@{v}/lib/libclang.dylib"));
        out.push(format!("/usr/local/opt/llvm@{v}/lib/libclang.dylib"));
    }
    out.extend(
        [
            "libclang.so.1",
            "libclang.so",
            "libclang.dylib",
            "/opt/homebrew/opt/llvm/lib/libclang.dylib",
            "/usr/local/opt/llvm/lib/libclang.dylib",
            "/Library/Developer/CommandLineTools/usr/lib/libclang.dylib",
            "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/libclang.dylib",
        ]
        .map(str::to_owned),
    );
    out
}

/// The headers of C that come with the compiler and not with the system. A libclang without its compiler has none, so
/// these are behind the system's.
const HEADERS: [(&str, &str); 5] = [
    ("stddef.h", include_str!("headers/stddef.h")),
    ("stdarg.h", include_str!("headers/stdarg.h")),
    ("stdbool.h", include_str!("headers/stdbool.h")),
    ("limits.h", include_str!("headers/limits.h")),
    ("float.h", include_str!("headers/float.h")),
];
/// Where clang is told that they are. They are in no directory.
const HEADERS_AT: &str = "/yan-ffi-headers";

pub struct Clang {
    f: Functions,
    index: *mut c_void,
}

impl Clang {
    /// The libclang of `YAN_LIBCLANG`, or the first that this system has.
    pub fn load() -> Result<Clang, String> {
        let lib = match std::env::var("YAN_LIBCLANG") {
            Ok(p) if !p.is_empty() => {
                Loaded::open(&p).map_err(|e| format!("`YAN_LIBCLANG` names {p}: {e}"))?
            }
            _ => names().iter().find_map(|n| Loaded::open(n).ok()).ok_or_else(|| {
                "`yan ffi import` reads C with libclang, and this system has none: install LLVM 16 or later, or name \
                 the library in `YAN_LIBCLANG`"
                    .to_owned()
            })?,
        };
        let f = Functions::of(&lib)?;
        // SAFETY: no arguments are pointers.
        let index = unsafe { (f.clang_createIndex)(0, 0) };
        Ok(Clang { f, index })
    }

    /// Reads and frees `s`; an absent string is empty.
    fn text(&self, s: RawString) -> String {
        // SAFETY: `s` came from the library and is freed here, once.
        unsafe {
            let p = (self.f.clang_getCString)(s);
            let out = if p.is_null() {
                String::new()
            } else {
                CStr::from_ptr(p).to_string_lossy().into_owned()
            };
            (self.f.clang_disposeString)(s);
            out
        }
    }

    /// The unit that `text`, as a file `name`, is with `args`. An error that clang reports is an error here.
    pub fn parse(&self, name: &Path, text: &str, args: &[String]) -> Result<Unit<'_>, String> {
        let c = |s: &str| CString::new(s).map_err(|_| format!("a NUL in `{s}`"));
        let name = c(&name.to_string_lossy())?;
        let last = ["-idirafter".to_owned(), HEADERS_AT.to_owned()];
        let args = args
            .iter()
            .chain(&last)
            .map(|a| c(a))
            .collect::<Result<Vec<_>, _>>()?;
        let argv: Vec<_> = args.iter().map(|a| a.as_ptr()).collect();
        let of = |name: &CString, text: &str| UnsavedFile {
            name: name.as_ptr(),
            contents: text.as_ptr().cast(),
            length: text.len() as std::ffi::c_ulong,
        };
        let own: Vec<_> = (HEADERS.iter())
            .map(|(n, _)| c(&format!("{HEADERS_AT}/{n}")))
            .collect::<Result<_, _>>()?;
        let mut files = vec![of(&name, text)];
        files.extend(own.iter().zip(HEADERS).map(|(n, (_, t))| of(n, t)));
        let mut unit = std::ptr::null_mut();
        const PREPROCESSING_RECORD: c_uint = 1;
        const SKIP_BODIES: c_uint = 64;
        // SAFETY: every pointer is valid for the call, which copies what it keeps.
        let code = unsafe {
            (self.f.clang_parseTranslationUnit2)(
                self.index,
                name.as_ptr(),
                argv.as_ptr(),
                argv.len() as c_int,
                files.as_mut_ptr(),
                files.len() as c_uint,
                PREPROCESSING_RECORD | SKIP_BODIES,
                &raw mut unit,
            )
        };
        if code != 0 || unit.is_null() {
            return Err(format!("libclang could not read the header (code {code})"));
        }
        let unit = Unit { c: self, unit };
        let mut errors = unit.errors();
        // GCC's `malloc(free)` names what frees the result. Clang takes the argument from version 21 on.
        errors.retain(|e| !e.contains("'malloc' attribute takes no arguments"));
        match errors {
            e if e.is_empty() => Ok(unit),
            e => Err(e.join("\n")),
        }
    }
}

impl Drop for Clang {
    fn drop(&mut self) {
        // SAFETY: made in `load`, and every unit borrows `self`.
        unsafe { (self.f.clang_disposeIndex)(self.index) }
    }
}

/// A header with what it includes, read.
pub struct Unit<'c> {
    c: &'c Clang,
    unit: *mut c_void,
}

impl Drop for Unit<'_> {
    fn drop(&mut self) {
        // SAFETY: made in `parse`, and every cursor borrows `self`.
        unsafe { (self.c.f.clang_disposeTranslationUnit)(self.unit) }
    }
}

impl Unit<'_> {
    fn errors(&self) -> Vec<String> {
        const ERROR: c_int = 3;
        const LOCATION_AND_COLUMN: c_uint = 3;
        let f = &self.c.f;
        // SAFETY: the unit lives, and each diagnostic is freed after its last use.
        unsafe {
            (0..(f.clang_getNumDiagnostics)(self.unit))
                .filter_map(|i| {
                    let d = (f.clang_getDiagnostic)(self.unit, i);
                    let bad = (f.clang_getDiagnosticSeverity)(d) >= ERROR;
                    let text = bad.then(|| {
                        self.c
                            .text((f.clang_formatDiagnostic)(d, LOCATION_AND_COLUMN))
                    });
                    (f.clang_disposeDiagnostic)(d);
                    text
                })
                .collect()
        }
    }

    pub fn root(&self) -> Cursor<'_> {
        // SAFETY: the unit lives.
        self.cursor(unsafe { (self.c.f.clang_getTranslationUnitCursor)(self.unit) })
    }

    fn cursor(&self, raw: RawCursor) -> Cursor<'_> {
        Cursor { u: self, raw }
    }

    fn ty(&self, raw: RawType) -> Type<'_> {
        Type { u: self, raw }
    }
}

/// The cursors that the importer tells apart (`CXCursorKind`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Struct,
    Union,
    Enum,
    Field,
    EnumConstant,
    Function,
    Variable,
    Typedef,
    Macro,
    Other,
}

#[derive(Clone, Copy)]
pub struct Cursor<'u> {
    u: &'u Unit<'u>,
    raw: RawCursor,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Constant {
    Int(i128),
    Float(f64),
    Text(String),
}

/// A place in a file.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Place {
    pub file: PathBuf,
    pub line: u32,
}

impl<'u> Cursor<'u> {
    fn f(&self) -> &'u Functions {
        &self.u.c.f
    }

    pub fn kind(&self) -> Kind {
        match self.raw.kind {
            2 => Kind::Struct,
            3 => Kind::Union,
            5 => Kind::Enum,
            6 => Kind::Field,
            7 => Kind::EnumConstant,
            8 => Kind::Function,
            9 => Kind::Variable,
            20 => Kind::Typedef,
            501 => Kind::Macro,
            _ => Kind::Other,
        }
    }

    pub fn name(&self) -> String {
        // SAFETY: the unit of the cursor lives, here and below.
        self.u
            .c
            .text(unsafe { (self.f().clang_getCursorSpelling)(self.raw) })
    }

    pub fn ty(&self) -> Type<'u> {
        // SAFETY: as in `name`.
        self.u
            .ty(unsafe { (self.f().clang_getCursorType)(self.raw) })
    }

    pub fn children(&self) -> Vec<Cursor<'u>> {
        extern "C" fn visit(c: RawCursor, _: RawCursor, out: *mut c_void) -> c_int {
            // SAFETY: `out` is the vector below, which nothing else uses during the call.
            unsafe { (*out.cast::<Vec<RawCursor>>()).push(c) };
            1
        }
        let mut raw: Vec<RawCursor> = Vec::new();
        // SAFETY: `visit` takes the vector as it is given.
        unsafe { (self.f().clang_visitChildren)(self.raw, visit, (&raw mut raw).cast()) };
        raw.into_iter().map(|c| self.u.cursor(c)).collect()
    }

    /// The place where it is written, with a macro's use for what the macro makes.
    pub fn place(&self) -> Option<Place> {
        let mut file = std::ptr::null_mut();
        let (mut line, mut column, mut offset) = (0, 0, 0);
        // SAFETY: as in `name`, with room for each answer.
        unsafe {
            let at = (self.f().clang_getCursorLocation)(self.raw);
            (self.f().clang_getExpansionLocation)(
                at,
                &raw mut file,
                &raw mut line,
                &raw mut column,
                &raw mut offset,
            );
            (!file.is_null()).then(|| Place {
                file: PathBuf::from(self.u.c.text((self.f().clang_getFileName)(file))),
                line,
            })
        }
    }

    /// The tokens that it is written in, macros as they stand.
    pub fn tokens(&self) -> Vec<String> {
        let f = self.f();
        let (mut at, mut n) = (std::ptr::null_mut(), 0);
        const COMMENT: c_int = 4;
        // SAFETY: as in `name`; the tokens are freed after their last use.
        unsafe {
            (f.clang_tokenize)(
                self.u.unit,
                (f.clang_getCursorExtent)(self.raw),
                &raw mut at,
                &raw mut n,
            );
            let out = (0..n as usize)
                .map(|i| *at.add(i))
                .filter(|t| (f.clang_getTokenKind)(*t) != COMMENT)
                .map(|t| self.u.c.text((f.clang_getTokenSpelling)(self.u.unit, t)))
                .collect();
            if !at.is_null() {
                (f.clang_disposeTokens)(self.u.unit, at, n);
            }
            out
        }
    }

    pub fn definition(&self) -> Option<Cursor<'u>> {
        // SAFETY: as in `name`.
        unsafe {
            let d = (self.f().clang_getCursorDefinition)(self.raw);
            ((self.f().clang_Cursor_isNull)(d) == 0).then(|| self.u.cursor(d))
        }
    }

    /// A record or an enum without a name of its own.
    pub fn anonymous(&self) -> bool {
        // SAFETY: as in `name`.
        unsafe { (self.f().clang_Cursor_isAnonymous)(self.raw) != 0 }
    }

    pub fn macro_takes_arguments(&self) -> bool {
        // SAFETY: as in `name`.
        unsafe { (self.f().clang_Cursor_isMacroFunctionLike)(self.raw) != 0 }
    }

    /// The width of a bit field.
    pub fn bits(&self) -> Option<u32> {
        let f = self.f();
        // SAFETY: as in `name`.
        unsafe {
            ((f.clang_Cursor_isBitField)(self.raw) != 0)
                .then(|| (f.clang_getFieldDeclBitWidth)(self.raw) as u32)
        }
    }

    /// Where a field starts, in bits.
    pub fn offset(&self) -> Option<u64> {
        // SAFETY: as in `name`.
        u64::try_from(unsafe { (self.f().clang_Cursor_getOffsetOfField)(self.raw) }).ok()
    }

    pub fn parameters(&self) -> Vec<Cursor<'u>> {
        // SAFETY: as in `name`, with each index below the count.
        unsafe {
            (0..(self.f().clang_Cursor_getNumArguments)(self.raw).max(0))
                .map(|i| {
                    self.u
                        .cursor((self.f().clang_Cursor_getArgument)(self.raw, i as c_uint))
                })
                .collect()
        }
    }

    /// Whether only the file that it is in has it: `static`, or `inline` with no symbol to link.
    pub fn is_local(&self) -> bool {
        const STATIC: c_int = 3;
        let f = self.f();
        // SAFETY: as in `name`.
        unsafe {
            (f.clang_Cursor_getStorageClass)(self.raw) == STATIC
                || (f.clang_Cursor_isFunctionInlined)(self.raw) != 0
        }
    }

    /// What the variable that it declares starts as, where that is a constant.
    pub fn constant(&self) -> Option<Constant> {
        let f = self.f();
        // SAFETY: as in `name`; the answer is freed after its last use.
        unsafe {
            let r = (f.clang_Cursor_Evaluate)(self.raw);
            if r.is_null() {
                return None;
            }
            let v = match (f.clang_EvalResult_getKind)(r) {
                1 if (f.clang_EvalResult_isUnsignedInt)(r) != 0 => {
                    Some(Constant::Int((f.clang_EvalResult_getAsUnsigned)(r).into()))
                }
                1 => Some(Constant::Int((f.clang_EvalResult_getAsLongLong)(r).into())),
                2 => Some(Constant::Float((f.clang_EvalResult_getAsDouble)(r))),
                4 => {
                    let p = (f.clang_EvalResult_getAsStr)(r);
                    let text = (!p.is_null())
                        .then(|| CStr::from_ptr(p).to_str().ok())
                        .flatten();
                    text.map(|t| Constant::Text(t.to_owned()))
                }
                _ => None,
            };
            (f.clang_EvalResult_dispose)(r);
            v
        }
    }

    pub fn value(&self) -> i64 {
        // SAFETY: as in `name`.
        unsafe { (self.f().clang_getEnumConstantDeclValue)(self.raw) }
    }

    pub fn integer(&self) -> Type<'u> {
        // SAFETY: as in `name`.
        self.u
            .ty(unsafe { (self.f().clang_getEnumDeclIntegerType)(self.raw) })
    }

    pub fn underlying(&self) -> Type<'u> {
        // SAFETY: as in `name`.
        self.u
            .ty(unsafe { (self.f().clang_getTypedefDeclUnderlyingType)(self.raw) })
    }
}

/// What a C type is, with the names and attributes around it taken off.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Void,
    Bool,
    /// The name that `core.ffi` has for it.
    Number(&'static str),
    Wide128,
    Pointer,
    Record,
    Enum,
    Array,
    OpenArray,
    Function,
    Typedef,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Nullability {
    NonNull,
    Nullable,
    Unspecified,
}

#[derive(Clone, Copy)]
pub struct Type<'u> {
    u: &'u Unit<'u>,
    raw: RawType,
}

impl<'u> Type<'u> {
    fn f(&self) -> &'u Functions {
        &self.u.c.f
    }

    fn to(self, f: unsafe extern "C" fn(RawType) -> RawType) -> Type<'u> {
        // SAFETY: the unit of the type lives, here and below.
        self.u.ty(unsafe { f(self.raw) })
    }

    pub fn shape(&self) -> Shape {
        match self.raw.kind {
            2 => Shape::Void,
            3 => Shape::Bool,
            // `char` is signed or not by the target, and has one name here.
            4 | 13 => Shape::Number("c_char"),
            14 => Shape::Number("c_schar"),
            5 => Shape::Number("c_uchar"),
            8 => Shape::Number("c_ushort"),
            9 => Shape::Number("c_uint"),
            10 => Shape::Number("c_ulong"),
            11 => Shape::Number("c_ulonglong"),
            16 => Shape::Number("c_short"),
            17 => Shape::Number("c_int"),
            18 => Shape::Number("c_long"),
            19 => Shape::Number("c_longlong"),
            21 => Shape::Number("c_float"),
            22 => Shape::Number("c_double"),
            12 | 20 => Shape::Wide128,
            101 => Shape::Pointer,
            105 => Shape::Record,
            106 => Shape::Enum,
            107 => Shape::Typedef,
            110 | 111 => Shape::Function,
            112 => Shape::Array,
            114 => Shape::OpenArray,
            // `struct S`, and a type with an attribute.
            119 => self.to(self.f().clang_Type_getNamedType).shape(),
            163 => self.to(self.f().clang_Type_getModifiedType).shape(),
            // A way to write a type that this does not know: LLVM 22 has one for the `size_t` of a built-in function.
            k => match self.canonical() {
                t if t.raw.kind != k => t.shape(),
                _ => Shape::Other,
            },
        }
    }

    /// Without what only says how it is written: `struct` before a name, and attributes.
    pub fn plain(self) -> Type<'u> {
        match self.raw.kind {
            119 => self.to(self.f().clang_Type_getNamedType).plain(),
            163 => self.to(self.f().clang_Type_getModifiedType).plain(),
            _ => self,
        }
    }

    pub fn canonical(self) -> Type<'u> {
        self.to(self.f().clang_getCanonicalType)
    }

    pub fn text(&self) -> String {
        // SAFETY: as in `to`.
        self.u
            .c
            .text(unsafe { (self.f().clang_getTypeSpelling)(self.raw) })
    }

    pub fn is_const(&self) -> bool {
        // SAFETY: as in `to`.
        unsafe { (self.f().clang_isConstQualifiedType)(self.raw) != 0 }
    }

    pub fn pointee(self) -> Type<'u> {
        self.to(self.f().clang_getPointeeType)
    }

    pub fn result(self) -> Type<'u> {
        self.to(self.f().clang_getResultType)
    }

    pub fn is_variadic(&self) -> bool {
        // SAFETY: as in `to`.
        unsafe { (self.f().clang_isFunctionTypeVariadic)(self.raw) != 0 }
    }

    pub fn element(self) -> Type<'u> {
        self.to(self.f().clang_getArrayElementType)
    }

    pub fn length(&self) -> u64 {
        // SAFETY: as in `to`.
        u64::try_from(unsafe { (self.f().clang_getArraySize)(self.raw) }).unwrap_or(0)
    }

    pub fn declaration(&self) -> Cursor<'u> {
        // SAFETY: as in `to`.
        self.u
            .cursor(unsafe { (self.f().clang_getTypeDeclaration)(self.raw) })
    }

    /// Its bytes, or `None` for a type whose size this header does not say.
    pub fn size(&self) -> Option<u64> {
        // SAFETY: as in `to`.
        u64::try_from(unsafe { (self.f().clang_Type_getSizeOf)(self.raw) }).ok()
    }

    pub fn nullability(&self) -> Nullability {
        // SAFETY: as in `to`.
        match unsafe { (self.f().clang_Type_getNullability)(self.raw) } {
            0 => Nullability::NonNull,
            1 => Nullability::Nullable,
            _ => Nullability::Unspecified,
        }
    }
}
