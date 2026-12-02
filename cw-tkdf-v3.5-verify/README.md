# CW-TKDF v3.5 Verification Bundle (`VERSION = 0x0304`)

Turnkey verification repository for **CW-TKDF v3.5** (Calkin-Wilf Tree-Based Hierarchical Key Derivation), patched to resolve `M1-v35` (EasyCrypt `seq`/inlining, `fel` repeat-query guard, self-contained `Bigreal` sum induction) and `L1-v35` (`dudect_ct` Cargo example + CLI flags).

## Quickest Path: Run 100% Online via GitHub Actions

1. Create a new GitHub repository (public repos get unlimited free Linux Actions minutes).
2. Unzip this archive and upload all files (including the hidden `.github/workflows/verify.yml` folder) to the `main` branch.
3. Open the **Actions** tab -> select **CW-TKDF v3.5 Full Verification** -> click **Run workflow**.
   - Tip: use `fuzz_seconds = 60` for a fast smoke test, then `fuzz_seconds = 3600` for the full 1-hour 94/100 release run.
4. When finished, download the **`verification_report`** artifact (`verification_report.txt`) from the workflow run summary and paste its contents into Part III of your Judge packet.

## Local Execution (Ubuntu/macOS)

```bash
chmod +x verify_all.sh
./verify_all.sh
```

## Included Files (13)

- `.github/workflows/verify.yml` — Automated parallel CI workflow (Tamarin 1.12.0, EasyCrypt `r2026.06`, Rust KATs, `dudect`, `cargo-fuzz`, Criterion)
- `CW_TKDF_v35_MPCS.spthy` — Tamarin Prover protocol & security model
- `CW_HPRF_Sel.ec` — EasyCrypt Theorem 1 selective reduction
- `HtE_SIV_CMT.ec` — EasyCrypt CMT-4, MRAE `byequiv` bridges & `fel` birthday bound (patched `M1-v35`)
- `Cargo.toml` — `#![no_std]` crate manifest (patched `L1-v35`)
- `src/lib.rs` — Zero-heap `#![no_std]` core (`u192` CT parser, `eval_tree_ct`, `CwPprf`, role-isolated `NodeCapCache`)
- `tests/kat_gen.rs` — Real HMAC-SHA-256, KMAC256, AES-256-GCM-SIV KAT & 1-bit tamper harness
- `benches/cw_vs_trie.rs` — Criterion benchmarks vs. flat HKDF & bounded binary trie
- `examples/dudect_ct.rs` — Welch t-test constant-time harness (`1/1` vs. `F_258/F_257`)
- `fuzz/Cargo.toml` & `fuzz/fuzz_targets/fuzz_cw.rs` — `cargo-fuzz` libFuzzer target
- `verify_all.sh` — One-shot local verification script
