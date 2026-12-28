//! Gives the module the stack that `tautic_kernel::STACK` promises.

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-link-arg-cdylib=-zstack-size={}", 64 << 20);
}
