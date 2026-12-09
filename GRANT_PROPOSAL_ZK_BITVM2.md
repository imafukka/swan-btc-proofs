# Grant & Bounty Technical Proposal: `Swan-BTC-ZK`
## Formally Verified Algebraic `SHA-256d` Verifier for BitVM2 Tapscript & ZK Light Clients (Lean 4, 0 `sorry`, 0 `bv_decide`)

> **Target Programs (Crypto-Native / Permissionless Evaluation):** BitVM Alliance / `BitVM/BitVM` / Citrea / Alpen (Strata) / Botanix (BTC/USDC), Succinct SP1 / RISC Zero / OnlyDust / ZPrize (USDC), plus OpenSats (BTC) & Ethereum Foundation PSE / Formal Verification (ETH/USDC).
> **Reproducible Artifacts Included:** `BitcoinPipeline.lean` (Lean 4 `v4.36.0`, **37 pure-kernel theorems**, 0 `sorryAx`, 0 `bv_decide`) + `zk_btc/` (zero-dependency Rust R1CS compiler/verifier + real BIP-342 Bitcoin Tapscript compiler & stack VM + Circom 2.1 template).

---

## 1. Executive Summary & Problem Statement

Bitcoin light-client bridges, BitVM2 fraud-proof challengers, and ZK Stratum share proofs all pay their dominant proving/script cost on **double-SHA-256 (`SHA256(SHA256(header80)) <= T`)**. Existing circuits and Tapscript compilers treat the 3 compressions (`Block-1`, `Block-2`, `Outer`) as generic black boxes—leaving thousands of redundant R1CS constraints and tens of kilobytes of Bitcoin Tapscript on the table—while ad-hoc hand-optimized circuits carry severe **soundness/under-constrained audit risk** on bridges securing hundreds of millions of dollars in TVL.

**`Swan-BTC-ZK` delivers both at once:**
1. **Machine-checked formal equivalence proofs in pure Lean 4** (`BitcoinPipeline.lean`: 0 Mathlib, 0 `sorryAx`, **0 `bv_decide` / `Lean.trustCompiler`**—every proof is checked purely by Lean's trusted kernel!).
2. **Working, zero-dependency Rust implementations & exact A/B benchmarks** for **both** R1CS (Groth16 / PLONK / Circom / Gnark) **and** genuine **BIP-342 Bitcoin Tapscript** executed byte-for-byte on a stack VM (`peak stack = 200 / 1000` BIP-342 compliant) against Bitcoin Genesis Block #0 and Block #170!

---

## 2. Formally Proved Algebraic Reductions (`BitcoinPipeline.lean`)

| Reduction | Formal Lean 4 Theorem (0 `sorry`, 0 `bv_decide`) | Cryptographic / Circuit Effect |
| :--- | :--- | :--- |
| **Zero-Constraint MSB Addition** | `add_msb_eq_xor_msb` | $x + 2^{31} \equiv x \oplus 2^{31}$: collapses `W_in[20]` and `W_out[24]` padding additions to 0-constraint single-bit flips |
| **Block-2 → Outer Triple Seam Collapse** | `btc_seam_triple_collapse` | Folds `mid[4]` into `H_in[4]` and `mid[0] + C_E0` into `e_out[1]`, deleting `H_in[4]`, `H_in[0]`, and entire Outer Round 0 |
| **Outer Round 1 Zero-Constraint `Maj`/`Ch`** | `btc_outer_r1_maj_split`, `btc_outer_r1_ch_split` | Reduces Outer R1 `Maj(a1, IV0, IV1)` and `Ch(e1, IV4, IV5)` to compile-time linear bit masks (**0 nonlinear constraints / 0 Tapscript gates!**) |
| **Outer Round 2 1-Constraint `Maj`/`Ch`** | `zk_maj_const_r1cs_form`, `zk_ch_const_r1cs_form` | Cuts Outer R2 `Maj(a2, a1, IV0)` from 2 constraints/bit to 1 constraint/bit (-50%) and 1-byte `OP_BOOLAND`/`OP_BOOLOR` in Tapscript |
| **96-Bit Modern PoW Tail Pruning** | `btc_96bit_tail_indep`, `btc_96bit_target_zero_equiv` | Proves `H_out[7,6,5]` are 100% independent of `T2[59..62]`, `W_out[63]`, `R_out[63]`; checks `H_out[7]==0 ∧ H_out[6]==0` directly as `e61 = -IV7 ∧ e62 = -IV6` (0 Davies-Meyer adders!) |
| **Deferred-Carry Multi-Operand Add** | `zk_deferred_carry_add_sound` | Certifies single-decomposition R1CS modular addition soundness (`X = y + 2^32 * q → y mod 2^32 = X mod 2^32`) |
| **Exact `Ch` Arithmetic-XOR Duality** | `ch_arith_xor_duality`, `ch_arith_xor_duality_u4` | Proves `2*Ch(e,f,g) = f + g + (e^g) - (e^f)` over arbitrary word/nibble widths (`u4`/`u32`), enabling carry-free nibble/arithmetic `Ch` gadgets in BitVM2 |
| **Outer Constant Schedule Folding** | `btc_outer_w2_const_folding` | Proves `W_out[25]` (`s0(256) = 0x00400022`) and sparse Outer message-schedule constants fold at compile time with zero extra constraints |

---

## 3. Exact Measured A/B Benchmarks (Reproducible via `cargo run --release`)

All benchmarks below are **exact counts from real compiled circuits** verified 100% on **Bitcoin Genesis Block #0**, **Bitcoin Block #170**, 10 random 80-byte headers, and negative witness-tampering soundness checks.

### 3.1 Exact R1CS Constraint System (`A*z ∘ B*z = C*z` over prime field $\mathbb{F}_p$)

| Circuit Variant | Exact Constraints | Witnesses | Reduction vs Generic |
| :--- | ---: | ---: | :---: |
| **Baseline** (Generic 3× `SHA-256d`, Full 256-bit) | `81,040` | `80,489` | `0.00%` |
| **Swan-BTC Full-256** (Exact 256-bit `block_hash` Light Client / Bridge) | **`77,548`** | `77,002` | **`-4.31%`** (`-3,492`) |
| **Swan-BTC PoW-96** (96-bit Modern Difficulty / BitVM2 Verifier) | **`76,209`** | `75,676` | **`-5.96%`** (`-4,831`) |
| **Midstate Baseline** (Generic 2×: `Block-2 + Outer`, Full 256-bit) | `54,112` | — | `0.00%` |
| **Midstate Swan-BTC Full-256** (`Block-2 + Outer`) | **`51,235`** | — | **`-5.32%`** (`-2,877`) |
| **Midstate Swan-BTC PoW-96** (`Block-2 + Outer`) | **`49,895`** | — | **`-7.79%`** (`-4,217`) |
| **Stratum Private-Nonce PoW-96** (Fixed Job `midstate, w0..w2`, Private `nonce`) | **`47,873`** | — | **`-11.53%`** (`-6,239`) |

### 3.2 Real BIP-342 Bitcoin Tapscript (`BitVM2`) — Executed on Stack VM

| Bitcoin Tapscript Variant (`0x00..0xa4` real opcodes) | Script Bytes | Opcodes | Peak Stack | Savings |
| :--- | ---: | ---: | :---: | :---: |
| **Baseline Tapscript** (3× `SHA-256d`, Full 256-bit) | `1,409,481` | `1,167,669` | `200 / 1000` | `0.00%` |
| **Swan-BTC Tapscript Full-256** (Exact 256-bit `block_hash`) | **`1,365,523`** | `1,131,352` | `200 / 1000` | **`-3.12%`** (`-43,958 B`) |
| **Swan-BTC Tapscript PoW-96** (Modern 96-bit Difficulty Check) | **`1,345,810`** | `1,115,081` | `200 / 1000` | **`-4.52%`** (`-63,671 B`) |
| **Midstate Baseline** (2×: `Block-2 + Outer`, Full 256-bit) | `939,814` | `778,537` | `200 / 1000` | `0.00%` |
| **Midstate Swan-BTC PoW-96** (`Block-2 + Outer`) | **`885,874`** | `733,954` | `200 / 1000` | **`-5.74%`** (`-53,940 B`) |

---

## 4. Proposed Grant Milestones (Deliverables Paid on Verified Code / PR)

1. **Milestone 1 ($25k–$40k in BTC/USDC, 3 weeks):** Drop-in production PR & audited gadget library for **BitVM2 (`BitVM/BitVM` Rust Tapscript nibble-lookup SHA-256d)** + **Circom 2.1 / Gnark / Plonky3** integrating all proved `Swan-BTC` algebraic reductions + CI Lean 4 soundness check.
2. **Milestone 2 ($35k–$60k in BTC/USDC, 4 weeks):** Machine-checked **end-to-end R1CS / AIR extraction proof in Lean 4** (proving zero under-constrained witnesses for the full 80-byte Bitcoin header PoW verifier, including `nBits` compact target expansion and Merkle root inclusion).
3. **Milestone 3 ($40k–$75k in BTC/USDC, 4 weeks):** Batch Bitcoin header-chain verifier (100–2,016 difficulty-epoch headers in Plonky3/Halo2 + GPU/Vulkan prover kernel) with formal Lean 4 soundness certificate.

---

## 5. One-Command Verification (Takes < 15 Seconds)

```bash
# 1. Compile & run Rust R1CS + BIP-342 Tapscript VM A/B suite (zero external dependencies)
cargo run --release --manifest-path zk_btc/Cargo.toml

# 2. Verify all 37 pure-kernel Lean 4 theorems (0 sorryAx, 0 bv_decide)
lean BitcoinPipeline.lean
```
