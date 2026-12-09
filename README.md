# `Swan-BTC` v4: Formally Verified `16.3 FO4` Bitcoin `SHA-256d` Pipeline, ZK R1CS & BitVM2 Tapscript

Machine-checked **pure-kernel Lean 4** proofs (`v4.36.0`, **37 pure-kernel theorems**, **0 Mathlib**, **0 `sorryAx`**, **0 `bv_decide`**) paired with:
1. **Verified 4-Level 32-Bit Ling Kogge-Stone Adder/Subtractor & 57-Cell Brent-Kung Library (`teaser_rtl/swan_ling_add32.v`)** — all 4 circuits (`swan_ling_add32`, `swan_ling_sub32`, `swan_bk_add32`, `swan_bk_sub32`) are proven bit-exact in Lean 4 and via **Yosys SAT across all $2^{64}$ inputs**, cutting the 1-round/cycle Bitcoin SHA-256d critical path from `19.9 FO4` (commercial Quasi-Pipelined SOTA) to **`16.3 FO4`** with **`-23.5%` fewer CMOS4 cells per round** (`3,220` vs `4,207`), **`-14.4%` lower full-lane total GE** (`602,217` vs `703,237`), and **`+14.56%` iso-V / `+30.49%` conservative 5nm / `+41.12%` ideal `J/TH`**.
2. **Zero-Dependency Rust R1CS & BIP-342 Bitcoin Tapscript (`BitVM2`) Suite (`zk_btc/`)** — exact A/B constraint (`-4.31%` to `-11.53%`) and serialized script-byte (`-44 KB` to `-64 KB`) benchmarks verified on **Bitcoin Genesis Block #0** and **Block #170** (with real BIP-342 stack VM execution, `peak stack = 200 / 1000`).

---

## Quick Verification (< 30 Seconds)

```bash
# 1. Pure-kernel Lean 4 formal proofs (37 theorems, 0 sorryAx, 0 bv_decide)
lean BitcoinPipeline.lean

# 2. Rust R1CS (A*z o B*z = C*z) & real BIP-342 Bitcoin Tapscript Stack VM A/B benchmarks
cargo run --release --manifest-path zk_btc/Cargo.toml

# 3. Yosys SAT equivalence proofs on ALL 4 Verilog-2001 arithmetic circuits (2^64 inputs each)
yosys -s eda/verify_ling_yosys.ys
```

---

## Highlights & Documentation

- **[`BitcoinPipeline.lean`](BitcoinPipeline.lean):** **37 pure-kernel theorems** covering Symmetric Lag-2 `(Q, R) + (U, W)`, K-folded 4-input `Pre-Q` (`lag2_preq4_k_exact`), 4-level Ling Kogge-Stone adder & Zero-CSA subtractor (`lingAdd32_eq_add`, `lingSub32_eq_sub`), 57-cell Brent-Kung library (`bkAdd32_eq_add`, `bkSub32_eq_sub`), Block-2 → Outer Triple Seam Collapse, Outer constant schedule folding (`btc_outer_w2_const_folding`), Paired-MSB nonce R3 invariant (`btc_paired_msb_nonce_r3_invariant`), universal $k$-bit carry-free CSA XNOR zero detector, $k^* = 4$ speculative dead-bit pruning, 96-bit modern difficulty target soundness, R1CS/BitVM2 normal forms, and exact arithmetic-XOR `Ch` duality (`2*Ch(e,f,g) = f + g + (e^g) - (e^f)`).
- **[`GRANT_PROPOSAL_ZK_BITVM2.md`](GRANT_PROPOSAL_ZK_BITVM2.md):** Exact R1CS (`-4.31%` Full-256, `-5.96%` PoW-96, `-7.79%` Midstate PoW-96, `-11.53%` Stratum Private-Nonce) and BIP-342 Tapscript (`-44 KB` to `-64 KB` executed bytecode) A/B benchmarks + Circom 2.1 template (`zk_btc/circom/swan_btc_header.circom`).
- **[`SHOWCASE_SILICON_DATASHEET.md`](SHOWCASE_SILICON_DATASHEET.md):** Full **`Swan-BTC` v4** Silicon IP Data Sheet comparing `Swan-BTC v4 (16.3 FO4)` against a fair `19.9 FO4` Quasi-Pipelined SOTA baseline (Yosys `0.66` + ABC `cmos4`: `-23.5%` cells, `-11.1%` FFs/round; Full-lane A/B: `-15.9%` FFs & live toggles/cyc, `-14.4%` total GE, `+14.56%` iso-V / **`+30.49%` conservative 5nm** / `+41.12%` ideal `J/TH`).

---

## Commercial ASIC RTL Licensing

This public repository contains the full 37-theorem Lean 4 formal proofs, the `swan_ling_add32.v` teaser module (4 SAT-proved arithmetic blocks), and the complete ZK/BitVM2 Rust suite.
The full synthesizable 16-lane `16.3 FO4` Verilog-2001 **`Swan-BTC` v4** ASIC core (`swan_btc_top`, `swan_btc_core_chip`, Zero-CSA Ling `Pre-R`, K-folded `swan_lag2_stage_k`, early-scheduled `U61`/`U62` tail, 96-bit modern target clock-gated Stage-2b, `swan_icg`, fair `19.9 FO4` SOTA baseline RTL, and Yosys/ASAP7/Verilator A/B scripts) is available under commercial PDK Evaluation or Production IP License (**USDT / USDC / BTC settlement supported**). See [`SHOWCASE_SILICON_DATASHEET.md`](SHOWCASE_SILICON_DATASHEET.md) for tiers.

# Contacts
telegram: @imafukka
imafukka@proton.me
