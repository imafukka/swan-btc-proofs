pragma circom 2.1.6;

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
