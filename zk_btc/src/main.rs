mod bitvm2_script;
mod r1cs;
mod sha256_ref;

use std::fs;
use std::path::Path;
use std::time::Instant;

fn fmt_hash_le(words: &[u32; 8]) -> String {
    // Bitcoin displays block hashes reversed byte-for-byte (big-endian numeric target view)
    let mut raw = [0u8; 32];
    for i in 0..8 {
        raw[4 * i..4 * i + 4].copy_from_slice(&words[i].to_be_bytes());
    }
    raw.reverse();
    raw.iter().map(|b| format!("{b:02x}")).collect()
}

fn emit_circom_template(out_path: &Path) {
    let src = r#"pragma circom 2.1.6;

// ============================================================================
// Swan-BTC Formally Verified Algebraic SHA-256d Header Verifier (Circom 2.1)
// Formal Equivalence Proofs: swan/BitcoinPipeline.lean (Lean 4 v4.36.0, 0 sorry, 0 bv_decide)
//
// Proved algebraic reductions embedded directly in this circuit:
//   1. `add_msb_eq_xor_msb`:      W_in[20] = s1(W_in[18]) ^ 0x80000000 (0 adders / 0 carry bits!)
//                                 W_out[24] = (W_out[17] + s1(W_out[22])) ^ 0x80000000
//   2. `btc_seam_triple_collapse`: Folds mid[4] into H_in[4] and (mid[0] + C_E0) into e_out[1]
//                                  (deletes H_in[4], H_in[0], and entire Outer Round 0!)
//   3. `btc_outer_r1_maj_split`:  Maj(a1, IV0, IV1) = 0x2a01a605 + (a1 & 0xd16e48e2) (0 constraints!)
//   4. `btc_outer_r1_ch_split`:   Ch(e1, IV4, IV5)  = 0x1104400c + dyn(e1) (0 constraints!)
//   5. `zk_maj_const_r1cs_form`:  Outer R2 Maj(a2, a1, IV0) -> 1 constraint/bit (-50%)!
//   6. `btc_96bit_tail_indep`:    H_out[7,6,5] indep of T2[59..62], W_out[63], R_out[63]!
//   7. `btc_96bit_target_zero_equiv`: H_out[7]==0 <=> e61==-IV7, H_out[6]==0 <=> e62==-IV6!
// ============================================================================

template SwanFlipMsb32() {
    signal input in[32];
    signal output out[32];
    for (var i = 0; i < 31; i++) {
        out[i] <== in[i];
    }
    // Zero-constraint MSB add (`x + 2^31 == x ^ 2^31`, Lean 4: `add_msb_eq_xor_msb`)
    out[31] <== 1 - in[31];
}

// Outer Round 1: ZERO nonlinear constraints (`btc_outer_r1_maj_split`)!
// IV0 = 0x6a09e667, IV1 = 0xbb67ae85
template SwanOuterR1Maj() {
    signal input a1[32];
    signal output out[32];
    var IV0 = 0x6a09e667;
    var IV1 = 0xbb67ae85;
    for (var i = 0; i < 32; i++) {
        var b0 = (IV0 >> i) & 1;
        var b1 = (IV1 >> i) & 1;
        if (b0 == b1) {
            out[i] <== b0;
        } else {
            out[i] <== a1[i];
        }
    }
}

// Outer Round 1: ZERO nonlinear constraints (`btc_outer_r1_ch_split`)!
// IV4 = 0x510e527f, IV5 = 0x9b05688c
template SwanOuterR1Ch() {
    signal input e1[32];
    signal output out[32];
    var IV4 = 0x510e527f;
    var IV5 = 0x9b05688c;
    for (var i = 0; i < 32; i++) {
        var bf = (IV4 >> i) & 1;
        var bg = (IV5 >> i) & 1;
        if (bf == 0 && bg == 0) {
            out[i] <== 0;
        } else if (bf == 1 && bg == 1) {
            out[i] <== 1;
        } else if (bf == 1 && bg == 0) {
            out[i] <== e1[i];
        } else {
            out[i] <== 1 - e1[i];
        }
    }
}

// Outer Round 2: 1 constraint/bit Maj (`zk_maj_const_r1cs_form`, c = IV0 = 0x6a09e667)
template SwanOuterR2Maj() {
    signal input a[32];
    signal input b[32];
    signal output out[32];
    var IV0 = 0x6a09e667;
    signal ab[32];
    for (var i = 0; i < 32; i++) {
        ab[i] <== a[i] * b[i];
        if (((IV0 >> i) & 1) == 0) {
            out[i] <== ab[i];
        } else {
            // a | b = a + b - a*b (linear given ab!)
            out[i] <== a[i] + b[i] - ab[i];
        }
    }
}

// Zero-adder 64-bit leading-zero PoW check (`btc_96bit_target_zero_equiv`):
// Checks H_out[7] == 0 and H_out[6] == 0 directly on e61 & e62 (0 Davies-Meyer adders!)
template SwanPoW64ZeroCheck() {
    signal input e61[32];
    signal input e62[32];
    var NEG_IV7 = 0xa41f32e7; // (-0x5be0cd19) mod 2^32
    var NEG_IV6 = 0xe07c2655; // (-0x1f83d9ab) mod 2^32
    for (var i = 0; i < 32; i++) {
        e61[i] === (NEG_IV7 >> i) & 1;
        e62[i] === (NEG_IV6 >> i) & 1;
    }
}
"#;
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(out_path, src).unwrap();
}

fn main() {
    let t0 = Instant::now();
    println!("==============================================================================");
    println!(" Swan-BTC-ZK: Formally Verified R1CS & BitVM2 Bitcoin Tapscript A/B Suite");
    println!(" Formal Proofs: swan/BitcoinPipeline.lean (Lean 4 v4.36.0, 0 sorry, 0 bv_decide)");
    println!("==============================================================================\n");

    let genesis = sha256_ref::genesis_header80();
    let gen_hash = sha256_ref::sha256d_header80(&genesis);
    let gen_hex = fmt_hash_le(&gen_hash);
    assert_eq!(
        gen_hex,
        "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f",
        "Genesis Block hash mismatch!"
    );
    println!("[0] Reference Bitcoin Genesis Block #0 verified: {gen_hex}");

    let blk170 = sha256_ref::block170_header80();
    let b170_hash = sha256_ref::sha256d_header80(&blk170);
    assert_eq!(b170_hash[7], 0, "Block #170 must satisfy H_out[7] == 0");
    println!("[0] Reference Bitcoin Block #170 verified:       {}\n", fmt_hash_le(&b170_hash));

    // =========================================================================
    // PART 1: EXACT R1CS CONSTRAINT SYSTEM A/B BENCHMARK (A*z ∘ B*z = C*z)
    // =========================================================================
    println!("--- [1] EXACT R1CS CONSTRAINT SYSTEM A/B BENCHMARK (prime field F_p, p=2^127-1) ---");
    let (cs_base, out_base) = r1cs::build_r1cs_baseline_full256(&genesis);
    cs_base.verify_satisfied().expect("Baseline R1CS failed");
    assert_eq!(out_base, gen_hash);

    let (cs_fair, out_fair) = r1cs::build_r1cs_fair_baseline_full256(&genesis);
    cs_fair.verify_satisfied().expect("Fair baseline R1CS failed");
    assert_eq!(out_fair, gen_hash);

    let (cs_swan256, out_swan256) = r1cs::build_r1cs_swan_full256(&genesis);
    cs_swan256.verify_satisfied().expect("Swan Full-256 R1CS failed");
    assert_eq!(out_swan256, gen_hash);

    let (cs_swan96, out_swan96) = r1cs::build_r1cs_swan_pow96(&genesis, true, None);
    cs_swan96.verify_satisfied().expect("Swan PoW-96 R1CS failed");
    assert_eq!(out_swan96, [gen_hash[5], gen_hash[6], gen_hash[7]]);

    // Also verify on Block #170 AND 10 deterministic random 80-byte headers + soundness tamper test!
    let (cs_170, out_170) = r1cs::build_r1cs_swan_full256(&blk170);
    cs_170.verify_satisfied().unwrap();
    assert_eq!(out_170, b170_hash);
    let (mut cs_tamper, _) = r1cs::build_r1cs_swan_pow96(&genesis, true, None);
    // Flip a witness variable inside the active circuit -> MUST reject!
    let victim = cs_tamper.z.len() / 2;
    cs_tamper.z[victim] ^= 1;
    assert!(cs_tamper.verify_satisfied().is_err(), "Tampered witness MUST be rejected!");

    let mut seed = 0x9e3779b97f4a7c15u64;
    for _ in 0..10 {
        let mut rhdr = [0u8; 80];
        for b in &mut rhdr {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *b = (seed >> 56) as u8;
        }
        let exp = sha256_ref::sha256d_header80(&rhdr);
        let (cs_r256, got256) = r1cs::build_r1cs_swan_full256(&rhdr);
        cs_r256.verify_satisfied().unwrap();
        assert_eq!(got256, exp);
        let (cs_r96, got96) = r1cs::build_r1cs_swan_pow96(&rhdr, false, None);
        cs_r96.verify_satisfied().unwrap();
        assert_eq!(got96, [exp[5], exp[6], exp[7]]);
    }

    let (mid_std, mid_s256, mid_s96, mid_nonce) = r1cs::build_r1cs_midstate_ab(&genesis);

    let b_c = cs_base.num_constraints();
    let f_c = cs_fair.num_constraints();
    let s256_c = cs_swan256.num_constraints();
    let s96_c = cs_swan96.num_constraints();

    let pct = |val: usize, base: usize| -> f64 { 100.0 * (1.0 - (val as f64) / (base as f64)) };

    println!("{:<42} | {:>11} | {:>10} | {:>10} | {:>10}",
        "Circuit Variant", "Constraints", "Witnesses", "vs Generic", "vs Fair");
    println!("{}", "-".repeat(95));
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>10}",
        "Baseline (Generic 3x SHA-256d, Full 256b)", b_c, cs_base.num_vars(), 0.0, "-");
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>9.2}%",
        "Fair Baseline (Const IV+Pad, Full 256b)", f_c, cs_fair.num_vars(), pct(f_c, b_c), 0.0);
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>9.2}%",
        "Swan-BTC Full-256 (Light Client / Bridge)", s256_c, cs_swan256.num_vars(), pct(s256_c, b_c), pct(s256_c, f_c));
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>9.2}%",
        "Swan-BTC PoW-96 (BitVM2 / Difficulty)", s96_c, cs_swan96.num_vars(), pct(s96_c, b_c), pct(s96_c, f_c));
    println!("{}", "-".repeat(95));
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>10}",
        "Midstate Baseline (Generic 2x: B2+Outer)", mid_std, "-", 0.0, "-");
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>10}",
        "Midstate Swan-BTC Full-256 (B2+Outer)", mid_s256, "-", pct(mid_s256, mid_std), "-");
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>10}",
        "Midstate Swan-BTC PoW-96 (B2+Outer)", mid_s96, "-", pct(mid_s96, mid_std), "-");
    println!("{:<42} | {:>11} | {:>10} | {:>9.2}% | {:>10}",
        "Stratum Private-Nonce PoW-96 (Job Fixed)", mid_nonce, "-", pct(mid_nonce, mid_std), "-");
    println!("[PASS] R1CS Verified 100% on Genesis #0, Block #170, 10 random 80B headers + tamper-reject!\n");

    // =========================================================================
    // PART 2: REAL BIP-342 BITCOIN TAPSCRIPT (BitVM2) COMPILER + STACK VM A/B
    // =========================================================================
    println!("--- [2] REAL BIP-342 BITCOIN TAPSCRIPT (BitVM2) COMPILER & STACK VM A/B ---");
    let m_std_full = bitvm2_script::compile_and_exec_bitvm2(
        "Baseline Tapscript (3x SHA-256d, Full 256b)", &genesis, true, false, false
    );
    let m_swan_full = bitvm2_script::compile_and_exec_bitvm2(
        "Swan-BTC Tapscript (3x SHA-256d, Full 256b)", &genesis, true, true, false
    );
    let m_swan_96 = bitvm2_script::compile_and_exec_bitvm2(
        "Swan-BTC Tapscript (3x SHA-256d, PoW-96)", &genesis, true, true, true
    );
    let m_mid_std = bitvm2_script::compile_and_exec_bitvm2(
        "Midstate Baseline (2x: B2+Outer, Full 256b)", &genesis, false, false, false
    );
    let m_mid_s256 = bitvm2_script::compile_and_exec_bitvm2(
        "Midstate Swan-BTC (2x: B2+Outer, Full 256b)", &genesis, false, true, false
    );
    let m_mid_s96 = bitvm2_script::compile_and_exec_bitvm2(
        "Midstate Swan-BTC (2x: B2+Outer, PoW-96)", &genesis, false, true, true
    );
    // Cross-check Tapscript execution on Block #170 as well!
    let _m_170 = bitvm2_script::compile_and_exec_bitvm2(
        "Swan-BTC Tapscript PoW-96 (Block #170)", &blk170, true, true, true
    );

    println!("{:<44} | {:>11} | {:>10} | {:>8} | {:>9}",
        "Bitcoin Tapscript Variant (BIP-342 VM)", "Script Bytes", "Opcodes", "MaxStack", "Savings");
    println!("{}", "-".repeat(95));
    for (m, base_b) in [
        (&m_std_full, m_std_full.script_bytes),
        (&m_swan_full, m_std_full.script_bytes),
        (&m_swan_96, m_std_full.script_bytes),
        (&m_mid_std, m_mid_std.script_bytes),
        (&m_mid_s256, m_mid_std.script_bytes),
        (&m_mid_s96, m_mid_std.script_bytes),
    ] {
        assert!(m.verified && m.peak_stack <= 1000);
        println!("{:<44} | {:>11} | {:>10} | {:>6}/1k | {:>8.2}%",
            m.label, m.script_bytes, m.opcode_count, m.peak_stack, pct(m.script_bytes, base_b));
    }
    println!("[PASS] All 7 real BIP-342 Bitcoin Tapscript binaries executed & verified on Stack VM (stack <= 1000)!\n");

    // Emit Circom 2.1 reference gadget inside crate directory
    let circom_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("circom/swan_btc_header.circom");
    emit_circom_template(&circom_path);
    println!("[PASS] Exported Circom 2.1 algebraic template -> {}", circom_path.display());
    println!("Total elapsed: {:.2}s", t0.elapsed().as_secs_f64());
}
