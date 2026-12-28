//! Compiles the C runtime of native programs, so that `tautic run` does with files, sockets and C functions what they do.

use std::fmt::Write;
use std::path::Path;

fn main() {
    let c = Path::new("../../src/main/resources/tautic/llvm");
    println!("cargo:rerun-if-changed={}", c.display());
    println!("cargo:rerun-if-changed=src/host.c");
    println!("cargo:rerun-if-changed=build.rs");

    // The compiler gives each constructor a number in a native program. Any numbers will do here.
    let io = std::fs::read_to_string(c.join("io.c")).expect("io.c");
    let declared = io.split_once("extern const int32_t").and_then(|s| s.1.split_once(';')).expect("the tags in io.c").0;
    let tags = declared.split(',').filter_map(|s| s.trim().strip_prefix("taut_tag_"));
    let (mut defined, mut table) = (String::new(), String::from("pub const TAGS: &[&str] = &["));
    for (i, tag) in tags.enumerate() {
        writeln!(defined, "const int32_t taut_tag_{tag} = {i};").unwrap();
        write!(table, "\"{tag}\", ").unwrap();
    }
    let out = std::env::var("OUT_DIR").expect("OUT_DIR");
    std::fs::write(Path::new(&out).join("tags.h"), defined).expect("tags.h");
    std::fs::write(Path::new(&out).join("tags.rs"), table + "];\n").expect("tags.rs");

    let target = |key: &str| std::env::var(format!("CARGO_CFG_TARGET_{key}")).unwrap_or_default();
    let mut build = cc::Build::new();
    build.file("src/host.c").include(c).include(&out).define("_GNU_SOURCE", None).std("c11");
    build.flag("-fno-strict-aliasing").warnings(false).flag("-w").flag("-Werror=implicit-function-declaration").flag_if_supported("-fno-semantic-interposition");
    if target("OS") == "windows" {
        // The runtime is not written for the compiler of Visual Studio.
        if target("ENV") == "msvc" && std::env::var_os("CC").is_none() {
            build.compiler("clang");
        }
        for library in ["shell32", "ws2_32", "advapi32", "secur32", "crypt32", "ncrypt", "bcrypt"] {
            println!("cargo:rustc-link-lib={library}");
        }
    } else if target("OS") == "linux" {
        println!("cargo:rustc-link-lib=dl");
        println!("cargo:rustc-link-lib=pthread");
    }
    build.compile("tautic_host");
}
