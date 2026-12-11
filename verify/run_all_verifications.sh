#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
VERIFY_DIR="$ROOT_DIR/verify"

echo "================================================================"
echo "  Ulam Permutation Codes — Full Independent Verification Suite  "
echo "================================================================"
echo ""

echo "[1/3] Running Python lower-bound & single-group verifier..."
python3 "$VERIFY_DIR/verify_all_codes.py"
echo ""

echo "[2/3] Running Python 100% exact rational (Q) SDP verifier (n=5,6,7)..."
python3 "$VERIFY_DIR/verify_rational_certs.py"
echo ""

echo "[3/3] Compiling & running portable C++17 S_8 interval Rump-Gershgorin + S_10 verifier..."
CXX="${CXX:-clang++}"
"$CXX" -O2 -std=c++17 -fno-fast-math -ffp-contract=off -pthread \
    "$VERIFY_DIR/verify_s8_and_large_code.cpp" -o "$VERIFY_DIR/verify_s8_and_large_code"
"$VERIFY_DIR/verify_s8_and_large_code"
echo ""
echo "================================================================"
echo "  ALL VERIFICATIONS PASSED 100% (ZERO ERRORS, ZERO DEPENDENCIES)"
echo "================================================================"
