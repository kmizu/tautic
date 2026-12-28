#!/usr/bin/env bash
# Checks the Lean proofs, and compares the kernel and the ownership check in Rust with their Lean models.
# Usage: verification/verify.sh [STAGE...], where the stages are those below. All of them run without arguments.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
lean=$repo/verification/lean
out=$lean/.lake
compare=$repo/rust/target/release/tautic-lean

check() { (cd "$lean" && lake env lean -DwarningAsError=true "$@"); }
run() { (cd "$lean" && lake env lean --run "$@"); }

# The proofs, and the axioms that they use.
proofs() {
  (cd "$lean" && lake build)
  check Assumptions.lean
}
# The text of the kernel: the generated files, and the code that calls them.
sources() {
  run Generate.lean --check
  check -s 131072 "$lean/RustCheck.lean"
}
# What the kernel computes about chosen terms.
observations() {
  (cd "$repo" && "$compare" observe "$out/Observed.lean")
  check .lake/Observed.lean
}
# The decisions of the models on many small cases.
decisions() {
  run Replay.lean "$out/reference.txt"
  (cd "$repo" && "$compare" replay "$out/reference.txt")
}
# Every declaration of the standard library and the examples.
declarations() {
  (cd "$repo" && "$compare" graph "$out/graph.txt")
  run Audit.lean "$out/graph.txt"
}
ownership() {
  (cd "$repo" && "$compare" owned "$out/owned.txt")
  run OwnedReplay.lean "$out/owned.txt"
}

[ $# -gt 0 ] || set -- proofs sources observations decisions declarations ownership
cargo build --release --locked --manifest-path "$repo/rust/Cargo.toml" -p tautic-lean
for stage in "$@"; do
  case $stage in
    proofs | sources | observations | decisions | declarations | ownership) echo "== $stage"; $stage ;;
    *) echo "Unknown stage: $stage" >&2; exit 2 ;;
  esac
done
