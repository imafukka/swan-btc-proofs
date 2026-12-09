# `Swan-BTC`: Formally Verified `16.3 FO4` Bitcoin `SHA-256d` Pipeline, ZK R1CS & BitVM2 Tapscript

Machine-checked **pure-kernel Lean 4** proofs (`v4.36.0`, **0 Mathlib**, **0 `sorryAx`**, **0 `bv_decide`**) paired with:
1. **Verified 4-Level 32-Bit Ling Kogge-Stone Adder (`teaser_rtl/swan_ling_add32.v`)** — proven bit-exact in Lean 4 (`lingAdd32_eq_add`) and via Yosys SAT across all $2^{64}$ inputs, cutting 1-round/cycle SHA-256 critical path from `19.9 FO4` (commercial Quasi-Pipelined SOTA) to **`16.3 FO4`**.
2. **Zero-Dependency Rust R1CS & BIP-342 Bitcoin Tapscript (`BitVM2`) Suite (`zk_btc/`)** — exact A/B constraint & script-byte benchmarks verified on **Bitcoin Genesis Block #0** and **Block #170** (with real BIP-342 stack VM execution, `peak stack = 200 / 1000`).

---

## Quick Verification (< 30 Seconds)

```bash
# 1. Pure-kernel Lean 4 formal proofs (31 theorems, 0 sorryAx, 0 bv_decide)
lean BitcoinPipeline.lean

# 2. Rust R1CS (A*z o B*z = C*z) & real BIP-342 Bitcoin Tapscript Stack VM A/B benchmarks
cargo run --release --manifest-path zk_btc/Cargo.toml

# 3. Yosys SAT equivalence proof on the 4-level Ling Kogge-Stone Verilog adder (all 2^64 inputs)
yosys -s eda/verify_ling_yosys.ys
```

---

## Highlights & Documentation

- **[`BitcoinPipeline.lean`](BitcoinPipeline.lean):** 31 pure-kernel theorems covering Symmetric Lag-2 `(Q, R) + (U, W)`, 4-level Ling Kogge-Stone adder, Block-2 → Outer Triple Seam Collapse, universal $k$-bit carry-free CSA XNOR zero detector, $k^* = 4$ speculative dead-bit pruning, 96-bit modern difficulty target soundness, R1CS/BitVM2 normal forms, and exact arithmetic-XOR `Ch` duality (`2*Ch(e,f,g) = f + g + (e^g) - (e^f)`).
- **[`GRANT_PROPOSAL_ZK_BITVM2.md`](GRANT_PROPOSAL_ZK_BITVM2.md):** Exact R1CS (`-4.31%` Full-256, `-5.96%` PoW-96, `-7.79%` Midstate PoW-96, `-11.53%` Stratum Private-Nonce) and BIP-342 Tapscript (`-44 KB` to `-64 KB` executed bytecode) A/B benchmarks + Circom 2.1 template (`zk_btc/circom/swan_btc_header.circom`).
- **[`SHOWCASE_SILICON_DATASHEET.md`](SHOWCASE_SILICON_DATASHEET.md):** Full Silicon IP Data Sheet comparing `Swan-BTC (16.3 FO4)` against a fair `19.9 FO4` Quasi-Pipelined SOTA baseline (`-9.5%` to `-15.2%` FFs & live bit-toggles/cycle; `+26.7%` to `+30.6%` conservative 5nm iso-frequency `J/TH`).

---

## Commercial ASIC RTL Licensing

This public repository contains the full Lean 4 formal proofs, the `swan_ling_add32.v` teaser module, and the complete ZK/BitVM2 Rust suite.
The full synthesizable 16-lane `16.3 FO4` Verilog-2001 ASIC core (`swan_btc_top`, `swan_btc_core_chip`, 96-bit modern target clock-gated Stage-2b, `swan_icg`, fair `19.9 FO4` SOTA baseline RTL, and Yosys/ASAP7/Verilator A/B scripts) is available under commercial PDK Evaluation or Production IP License (**USDT / USDC / BTC settlement supported**). See [`SHOWCASE_SILICON_DATASHEET.md`](SHOWCASE_SILICON_DATASHEET.md) for tiers.

# Contacts
telegram: @imafukka
imafukka@proton.me
