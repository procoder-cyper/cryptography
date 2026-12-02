#!/usr/bin/env bash
set -euo pipefail
OUT="verification_report.txt"
: > "$OUT"
run_step() { echo "=== $1 ===" | tee -a "$OUT"; shift; "$@" 2>&1 | tee -a "$OUT"; echo "" >> "$OUT"; }

run_step "1. TAMARIN PROVER" tamarin-prover --prove CW_TKDF_v35_MPCS.spthy
run_step "2. EASYCRYPT (HtE_SIV_CMT + CW_HPRF_Sel)" bash -c "easycrypt check HtE_SIV_CMT.ec && easycrypt check CW_HPRF_Sel.ec"
run_step "3. CARGO TEST + REAL KATS" cargo test --release -- --nocapture
echo "=== 4. DUDECT CONSTANT-TIME TEST ===" | tee -a "$OUT"
timeout --signal=INT "${DUDECT_SECS:-120}s" \
  cargo run --release --example dudect_ct -- --continuous ct_parse_and_eval 2>&1 | tee -a "$OUT" || true
echo "" >> "$OUT"
run_step "5A. CARGO FUZZ" cargo +nightly fuzz run fuzz_cw -- -max_total_time="${FUZZ_SECS:-3600}"
run_step "5B. CRITERION BENCH" cargo bench --bench cw_vs_trie

echo "Complete verification report saved to $OUT"
