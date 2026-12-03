#!/usr/bin/env bash
# Rebuild and check everything:
#   1. Lean proofs (and the pinned lean-svm compiler)   2. sorry / axiom audit
#   3. compile the program with lean-svm --certify       4. LiteSVM scenarios + fuzz on the compiled .so
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== 1. lake build (proofs + compiler)"; lake build
echo "== 2. audit"
if grep -rnE '\bsorry\b|\badmit\b|^axiom ' Kernel/*.lean | grep -v -- '--' | grep -v 'No `sorry`'; then echo "found sorry/axiom"; exit 1; fi
lake env lean Check.lean
echo "== 3. compile (certified)"
LEANSVM=.lake/packages/lean-svm/.lake/build/bin/lean-svm
lake build lean-svm/lean-svm 2>/dev/null || (cd .lake/packages/lean-svm && lake build lean-svm)
mkdir -p build
lake env "$LEANSVM" build Kernel.Program Kernel.Program.entrypoint -o build/perps_kernel.cert.so --certify
sha256sum build/perps_kernel.cert.so
echo "== 4. LiteSVM end-to-end"
(cd litesvm-test && cargo run --release)
