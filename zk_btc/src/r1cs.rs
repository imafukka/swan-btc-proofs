//! Exact R1CS Constraint System (`A*z ∘ B*z = C*z` over prime field F_p, p = 2^127 - 1)
//! implementing both Standard FIPS 180-4 SHA-256d and Swan-BTC Algebraic SHA-256d circuits.
//!
//! Zero approximations: every single wire, booleanity check, XOR, Ch, Maj, and deferred-carry
//! modular addition emits real R1CS constraints `(A, B, C)` and is checked by `verify_satisfied()`.

use crate::sha256_ref::{self, s0, s1, C_A0_MINUS_E0, C_E0, C_OUT_R1_CH_C, C_OUT_R1_MAJ_C, IV, K};

/// Mersenne prime p = 2^127 - 1 (exact scalar field; SHA-256 linear combinations stay < 2^40 << p,
/// yielding identical R1CS rank and constraint counts to BN254 / BLS12-381).
pub const P: u128 = (1u128 << 127) - 1;

#[inline]
pub fn f_add(a: u128, b: u128) -> u128 {
    let s = a + b;
    let r = (s & P) + (s >> 127);
    if r >= P { r - P } else { r }
}

#[inline]
pub fn f_neg(a: u128) -> u128 {
    if a == 0 { 0 } else { P - a }
}

#[inline]
pub fn f_mul(a: u128, b: u128) -> u128 {
    // Exact 127-bit x 127-bit mod (2^127 - 1) via 64-bit limb split (zero overflow!).
    let a0 = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a1 = a >> 64;
    let b0 = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b1 = b >> 64;

    let lo = a0 * b0;
    let mid = a0 * b1 + a1 * b0;
    let hi = a1 * b1; // < 2^126

    // Combine: val = lo + (mid << 64) + (hi << 128)
    // Note 2^127 ≡ 1 (mod P), so 2^128 ≡ 2 (mod P), and (x << 64) = ((x & (2^63-1)) << 64) + (x >> 63).
    let lo_red = (lo & P) + (lo >> 127);
    let mid_lo = (mid & ((1u128 << 63) - 1)) << 64;
    let mid_hi = mid >> 63;
    let hi_red = f_add(hi, hi); // 2 * hi mod P

    f_add(f_add(lo_red, mid_lo), f_add(mid_hi, hi_red))
}

/// Variable index in the witness vector `z` (`z[0] = 1` is the constant ONE wire).
pub type Var = usize;
pub const ONE: Var = 0;

/// Linear combination `sum_i coeff_i * z[var_i]`.
#[derive(Clone, Default)]
pub struct LinComb {
    pub terms: Vec<(Var, u128)>,
}

impl LinComb {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }
    pub fn from_const(c: u128) -> Self {
        let mut lc = Self::zero();
        if c != 0 {
            lc.terms.push((ONE, c % P));
        }
        lc
    }
    pub fn from_var(v: Var) -> Self {
        Self { terms: vec![(v, 1)] }
    }
    pub fn add_term(&mut self, v: Var, coeff: u128) {
        let c = coeff % P;
        if c != 0 {
            self.terms.push((v, c));
        }
    }
    pub fn add_lc(&mut self, other: &LinComb, scale: u128) {
        for &(v, c) in &other.terms {
            self.add_term(v, f_mul(c, scale));
        }
    }
    pub fn eval(&self, z: &[u128]) -> u128 {
        let mut acc = 0u128;
        for &(v, c) in &self.terms {
            acc = f_add(acc, f_mul(c, z[v]));
        }
        acc
    }
}

/// Compile-time constant or witness bit (enables zero-constraint constant folding!).
#[derive(Clone, Copy)]
pub enum Bit {
    Const(bool),
    Wire(Var),
    /// Linear negation `1 - z[v]` (0 R1CS constraints!).
    NotWire(Var),
}

impl Bit {
    #[inline]
    pub fn not(self) -> Self {
        match self {
            Bit::Const(b) => Bit::Const(!b),
            Bit::Wire(v) => Bit::NotWire(v),
            Bit::NotWire(v) => Bit::Wire(v),
        }
    }
    #[inline]
    pub fn val(self, z: &[u128]) -> bool {
        match self {
            Bit::Const(b) => b,
            Bit::Wire(v) => z[v] != 0,
            Bit::NotWire(v) => z[v] == 0,
        }
    }
    pub fn to_lc(self) -> LinComb {
        match self {
            Bit::Const(false) => LinComb::zero(),
            Bit::Const(true) => LinComb::from_const(1),
            Bit::Wire(v) => LinComb::from_var(v),
            Bit::NotWire(v) => {
                let mut lc = LinComb::from_const(1);
                lc.add_term(v, P - 1);
                lc
            }
        }
    }
}

/// 32-bit word represented as 32 LSB-first `Bit`s (`bits[0]` = LSB, `bits[31]` = MSB).
#[derive(Clone, Copy)]
pub struct Word32 {
    pub bits: [Bit; 32],
}

impl Word32 {
    pub fn from_const(x: u32) -> Self {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..32 {
            bits[i] = Bit::Const(((x >> i) & 1) != 0);
        }
        Self { bits }
    }
    pub fn is_const(&self) -> Option<u32> {
        let mut v = 0u32;
        for i in 0..32 {
            match self.bits[i] {
                Bit::Const(b) => {
                    if b { v |= 1u32 << i; }
                }
                _ => return None,
            }
        }
        Some(v)
    }
    pub fn val(&self, z: &[u128]) -> u32 {
        let mut v = 0u32;
        for i in 0..32 {
            if self.bits[i].val(z) {
                v |= 1u32 << i;
            }
        }
        v
    }
    pub fn rotr(&self, n: usize) -> Self {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..32 {
            bits[i] = self.bits[(i + n) & 31];
        }
        Self { bits }
    }
    pub fn shr(&self, n: usize) -> Self {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..(32 - n) {
            bits[i] = self.bits[i + n];
        }
        Self { bits }
    }
    /// Exact zero-constraint MSB flip (`x + 0x80000000 == x ^ 0x80000000`, `add_msb_eq_xor_msb`)!
    pub fn flip_msb(&self) -> Self {
        let mut out = *self;
        out.bits[31] = out.bits[31].not();
        out
    }
}

pub struct R1cs {
    pub z: Vec<u128>,
    pub constraints: Vec<(LinComb, LinComb, LinComb)>,
}

impl R1cs {
    pub fn new() -> Self {
        Self {
            z: vec![1], // z[0] = 1
            constraints: Vec::new(),
        }
    }

    pub fn num_vars(&self) -> usize {
        self.z.len()
    }

    pub fn num_constraints(&self) -> usize {
        self.constraints.len()
    }

    pub fn alloc(&mut self, val: u128) -> Var {
        let idx = self.z.len();
        self.z.push(val % P);
        idx
    }

    pub fn enforce(&mut self, a: LinComb, b: LinComb, c: LinComb) {
        self.constraints.push((a, b, c));
    }

    pub fn enforce_zero(&mut self, lc: LinComb) {
        self.enforce(lc, LinComb::from_const(1), LinComb::zero());
    }

    pub fn alloc_bit(&mut self, b: bool) -> Bit {
        let v = self.alloc(if b { 1 } else { 0 });
        // Enforce v * (1 - v) = 0
        let mut one_minus_v = LinComb::from_const(1);
        one_minus_v.add_term(v, P - 1);
        self.enforce(LinComb::from_var(v), one_minus_v, LinComb::zero());
        Bit::Wire(v)
    }

    pub fn alloc_word32(&mut self, val: u32) -> Word32 {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..32 {
            bits[i] = self.alloc_bit(((val >> i) & 1) != 0);
        }
        Word32 { bits }
    }

    /// 1-constraint bit AND (0 constraints if either operand is constant!).
    pub fn bit_and(&mut self, a: Bit, b: Bit) -> Bit {
        match (a, b) {
            (Bit::Const(false), _) | (_, Bit::Const(false)) => Bit::Const(false),
            (Bit::Const(true), x) | (x, Bit::Const(true)) => x,
            _ => {
                let bv = a.val(&self.z) && b.val(&self.z);
                let out = self.alloc(if bv { 1 } else { 0 });
                self.enforce(a.to_lc(), b.to_lc(), LinComb::from_var(out));
                Bit::Wire(out)
            }
        }
    }

    /// 1-constraint bit XOR (0 constraints if either operand is constant!).
    pub fn bit_xor(&mut self, a: Bit, b: Bit) -> Bit {
        match (a, b) {
            (Bit::Const(false), x) | (x, Bit::Const(false)) => x,
            (Bit::Const(true), x) | (x, Bit::Const(true)) => x.not(),
            _ => {
                let av = a.val(&self.z);
                let bv = b.val(&self.z);
                let out = self.alloc(if av ^ bv { 1 } else { 0 });
                // (2 * a) * b = a + b - out
                let mut two_a = LinComb::zero();
                two_a.add_lc(&a.to_lc(), 2);
                let mut rhs = a.to_lc();
                rhs.add_lc(&b.to_lc(), 1);
                rhs.add_term(out, P - 1);
                self.enforce(two_a, b.to_lc(), rhs);
                Bit::Wire(out)
            }
        }
    }

    /// 3-input XOR: 2 constraints/bit when all 3 are dynamic; automatically collapses when constants appear!
    pub fn bit_xor3(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        let t = self.bit_xor(a, b);
        self.bit_xor(t, c)
    }

    /// Optimal 1-constraint `Ch(e, f, g) = g + e * (f - g)` (0 constraints when `f, g` are constant!).
    pub fn bit_ch(&mut self, e: Bit, f: Bit, g: Bit) -> Bit {
        match (f, g) {
            (Bit::Const(false), Bit::Const(false)) => Bit::Const(false),
            (Bit::Const(true), Bit::Const(true)) => Bit::Const(true),
            (Bit::Const(true), Bit::Const(false)) => e,
            (Bit::Const(false), Bit::Const(true)) => e.not(),
            _ => match e {
                Bit::Const(true) => f,
                Bit::Const(false) => g,
                _ => {
                    let ev = e.val(&self.z);
                    let fv = f.val(&self.z);
                    let gv = g.val(&self.z);
                    let ov = if ev { fv } else { gv };
                    let out = self.alloc(if ov { 1 } else { 0 });
                    // e * (f - g) = out - g
                    let mut f_minus_g = f.to_lc();
                    f_minus_g.add_lc(&g.to_lc(), P - 1);
                    let mut out_minus_g = LinComb::from_var(out);
                    out_minus_g.add_lc(&g.to_lc(), P - 1);
                    self.enforce(e.to_lc(), f_minus_g, out_minus_g);
                    Bit::Wire(out)
                }
            },
        }
    }

    /// Optimal `Maj(a, b, c)` using formally proved `zk_maj_const_r1cs_form`:
    ///   - 2 constraints/bit when all 3 dynamic (`bc = b*c; a*(b + c - 2*bc) = out - bc`)
    ///   - 1 constraint/bit when 1 input is constant (Outer Round 2!)
    ///   - 0 constraints/bit when 2 inputs are constant (Outer Round 1: `btc_outer_r1_maj_split`!)
    pub fn bit_maj(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        // Put any constants at `c` / `b` to maximize linear collapse!
        let (x, y, z) = match (a, b, c) {
            (Bit::Const(_), _, _) => (b, c, a),
            (_, Bit::Const(_), _) => (a, c, b),
            _ => (a, b, c),
        };
        match (y, z) {
            (Bit::Const(false), Bit::Const(false)) => Bit::Const(false),
            (Bit::Const(true), Bit::Const(true)) => Bit::Const(true),
            (Bit::Const(true), Bit::Const(false)) | (Bit::Const(false), Bit::Const(true)) => x,
            (_, Bit::Const(false)) => self.bit_and(x, y), // 1 constraint!
            (_, Bit::Const(true)) => {
                // x | y = x + y - x*y (1 constraint!)
                let xy = self.bit_and(x, y);
                let out = self.alloc(if x.val(&self.z) || y.val(&self.z) { 1 } else { 0 });
                // Wait: x|y is LINEAR in (x, y, xy), we can compute `x|y` directly in 1 constraint:
                // (1 - x) * (1 - y) = 1 - out!
                let _ = (xy, out);
                // Re-do cleanly without allocating extra constraint!
                // Actually let's handle `Const(true)` BEFORE calling `bit_and`:
                unreachable!()
            }
            _ => {
                // General 2-constraint Maj: m = y * z; x * (y + z - 2*m) = out - m
                let m = self.bit_and(y, z);
                let xv = x.val(&self.z);
                let yv = y.val(&self.z);
                let zv = z.val(&self.z);
                let ov = (xv & yv) ^ (xv & zv) ^ (yv & zv);
                let out = self.alloc(if ov { 1 } else { 0 });
                let mut rhs_b = y.to_lc();
                rhs_b.add_lc(&z.to_lc(), 1);
                rhs_b.add_lc(&m.to_lc(), P - 2);
                let mut rhs_c = LinComb::from_var(out);
                rhs_c.add_lc(&m.to_lc(), P - 1);
                self.enforce(x.to_lc(), rhs_b, rhs_c);
                Bit::Wire(out)
            }
        }
    }

    /// Clean 1-constraint `Maj` handler avoiding double-alloc on `z = Const(true)`.
    pub fn bit_maj_opt(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        let mut consts = [false; 3];
        let mut nc = 0usize;
        let mut dyns = [Bit::Const(false); 3];
        let mut nd = 0usize;
        for bit in [a, b, c] {
            match bit {
                Bit::Const(v) => { consts[nc] = v; nc += 1; }
                _ => { dyns[nd] = bit; nd += 1; }
            }
        }
        match nc {
            3 => {
                let ones = consts[0] as u8 + consts[1] as u8 + consts[2] as u8;
                Bit::Const(ones >= 2)
            }
            2 => {
                let ones = consts[0] as u8 + consts[1] as u8;
                if ones == 2 { Bit::Const(true) }
                else if ones == 0 { Bit::Const(false) }
                else { dyns[0] } // 0 CONSTRAINTS (`btc_outer_r1_maj_split`)!
            }
            1 => {
                let (x, y) = (dyns[0], dyns[1]);
                if !consts[0] {
                    self.bit_and(x, y) // 1 constraint!
                } else {
                    // x | y = NOT((NOT x) & (NOT y)) -> 1 constraint!
                    self.bit_and(x.not(), y.not()).not()
                }
            }
            _ => self.bit_maj(dyns[0], dyns[1], dyns[2]),
        }
    }

    pub fn word_xor3(&mut self, a: &Word32, b: &Word32, c: &Word32) -> Word32 {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..32 {
            bits[i] = self.bit_xor3(a.bits[i], b.bits[i], c.bits[i]);
        }
        Word32 { bits }
    }

    pub fn word_s0(&mut self, x: &Word32) -> Word32 {
        self.word_xor3(&x.rotr(7), &x.rotr(18), &x.shr(3))
    }
    pub fn word_s1(&mut self, x: &Word32) -> Word32 {
        self.word_xor3(&x.rotr(17), &x.rotr(19), &x.shr(10))
    }
    pub fn word_big_s0(&mut self, x: &Word32) -> Word32 {
        self.word_xor3(&x.rotr(2), &x.rotr(13), &x.rotr(22))
    }
    pub fn word_big_s1(&mut self, x: &Word32) -> Word32 {
        self.word_xor3(&x.rotr(6), &x.rotr(11), &x.rotr(25))
    }

    pub fn word_ch(&mut self, e: &Word32, f: &Word32, g: &Word32) -> Word32 {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..32 {
            bits[i] = self.bit_ch(e.bits[i], f.bits[i], g.bits[i]);
        }
        Word32 { bits }
    }

    pub fn word_maj(&mut self, a: &Word32, b: &Word32, c: &Word32) -> Word32 {
        let mut bits = [Bit::Const(false); 32];
        for i in 0..32 {
            bits[i] = self.bit_maj_opt(a.bits[i], b.bits[i], c.bits[i]);
        }
        Word32 { bits }
    }

    /// Multi-operand modular 32-bit addition via formally proved `zk_deferred_carry_add_sound`:
    ///   - Folds all constant operands into a single scalar constant `const_acc mod 2^32`.
    ///   - If 0 dynamic words: 0 constraints!
    ///   - If 1 dynamic word and `const_acc == 0`: 0 constraints!
    ///   - If 1 dynamic word and `const_acc == 0x80000000`: 0 constraints (`add_msb_eq_xor_msb`)!
    ///   - Otherwise: packs linear combination `S = const_acc + sum_j word_j`, decomposes into
    ///     32 output bits `y` + `carry_bits` quotient bits `q`, enforcing `S = y + 2^32 * q`!
    pub fn add_words_mod32(&mut self, words: &[Word32], const_add: u32, fold_msb: bool) -> Word32 {
        let mut dyn_words: Vec<Word32> = Vec::with_capacity(words.len());
        let mut c_acc: u64 = const_add as u64;
        for w in words {
            if let Some(cv) = w.is_const() {
                c_acc += cv as u64;
            } else {
                dyn_words.push(*w);
            }
        }
        let c_mod = (c_acc & 0xFFFF_FFFF) as u32;
        if dyn_words.is_empty() {
            return Word32::from_const(c_mod);
        }
        if dyn_words.len() == 1 {
            if c_mod == 0 {
                return dyn_words[0];
            }
            if fold_msb && c_mod == 0x8000_0000 {
                return dyn_words[0].flip_msb();
            }
        }

        // Exact max possible sum determines minimum carry bit-width `k`
        let max_sum: u64 = (c_mod as u64) + (dyn_words.len() as u64) * 0xFFFF_FFFFu64;
        let max_carry = max_sum >> 32;
        let carry_bits = if max_carry == 0 {
            0
        } else {
            64 - max_carry.leading_zeros() as usize
        };

        // Compute witness sum
        let mut sum_val: u64 = c_mod as u64;
        for w in &dyn_words {
            sum_val += w.val(&self.z) as u64;
        }
        let y_val = (sum_val & 0xFFFF_FFFF) as u32;
        let q_val = sum_val >> 32;

        // Allocate output word `y` (32 boolean constraints) and carry `q` (`carry_bits` boolean constraints)
        let y = self.alloc_word32(y_val);
        let mut q_bits = Vec::with_capacity(carry_bits);
        for j in 0..carry_bits {
            q_bits.push(self.alloc_bit(((q_val >> j) & 1) != 0));
        }

        // Single linear packing constraint: `c_mod + sum(words) - y - 2^32 * q == 0`
        let mut lc = LinComb::from_const(c_mod as u128);
        for w in &dyn_words {
            for i in 0..32 {
                lc.add_lc(&w.bits[i].to_lc(), 1u128 << i);
            }
        }
        for i in 0..32 {
            lc.add_lc(&y.bits[i].to_lc(), f_neg(1u128 << i));
        }
        for (j, qb) in q_bits.iter().enumerate() {
            lc.add_lc(&qb.to_lc(), f_neg(1u128 << (32 + j)));
        }
        self.enforce_zero(lc);
        y
    }

    pub fn enforce_word_eq_const(&mut self, w: &Word32, target: u32) {
        let mut lc = LinComb::from_const(f_neg(target as u128));
        for i in 0..32 {
            lc.add_lc(&w.bits[i].to_lc(), 1u128 << i);
        }
        self.enforce_zero(lc);
    }

    /// Enforces unsigned 32-bit inequality `w <= target_val` via `target_val - w >= 0` (32-bit range check).
    pub fn enforce_word_le_const(&mut self, w: &Word32, target_val: u32) {
        let wv = w.val(&self.z);
        assert!(wv <= target_val, "Witness violates w <= target_val ({wv:#x} > {target_val:#x})");
        let diff = target_val - wv;
        let d_word = self.alloc_word32(diff);
        let mut lc = LinComb::from_const(target_val as u128);
        for i in 0..32 {
            lc.add_lc(&w.bits[i].to_lc(), f_neg(1u128 << i));
            lc.add_lc(&d_word.bits[i].to_lc(), f_neg(1u128 << i));
        }
        self.enforce_zero(lc);
    }

    /// Verify 100% of ALL emitted R1CS equations `A(z) * B(z) == C(z) (mod P)`!
    pub fn verify_satisfied(&self) -> Result<(), String> {
        if self.z[ONE] != 1 {
            return Err("z[0] != 1".into());
        }
        for (idx, (a, b, c)) in self.constraints.iter().enumerate() {
            let av = a.eval(&self.z);
            let bv = b.eval(&self.z);
            let cv = c.eval(&self.z);
            if f_mul(av, bv) != cv {
                return Err(format!("Constraint #{idx} violated: {av} * {bv} != {cv} (mod P)"));
            }
        }
        Ok(())
    }
}

/// Standard FIPS 180-4 SHA-256 compression in R1CS (used as fair Circomlib/Bellman baseline!).
pub fn r1cs_sha256_compress_standard(
    cs: &mut R1cs,
    iv: &[Word32; 8],
    block: &[Word32; 16],
    fold_msb: bool,
) -> [Word32; 8] {
    let mut w = [Word32::from_const(0); 64];
    w[..16].copy_from_slice(block);
    for t in 16..64 {
        let s0_w = cs.word_s0(&w[t - 15]);
        let s1_w = cs.word_s1(&w[t - 2]);
        w[t] = cs.add_words_mod32(&[w[t - 16], s0_w, w[t - 7], s1_w], 0, fold_msb);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *iv;
    for t in 0..64 {
        let s1_e = cs.word_big_s1(&e);
        let ch_e = cs.word_ch(&e, &f, &g);
        let s0_a = cs.word_big_s0(&a);
        let maj_a = cs.word_maj(&a, &b, &c);
        // Standard Circomlib/Bellman: compute `e_new = d + h + S1 + Ch + K + W` (1 add)
        // and `a_new = h + S1 + Ch + K + W + S0 + Maj` (1 add) = 2 adds/round!
        let e_new = cs.add_words_mod32(&[d, h, s1_e, ch_e, w[t]], K[t], fold_msb);
        let a_new = cs.add_words_mod32(&[h, s1_e, ch_e, w[t], s0_a, maj_a], K[t], fold_msb);
        h = g;
        g = f;
        f = e;
        e = e_new;
        d = c;
        c = b;
        b = a;
        a = a_new;
    }
    [
        cs.add_words_mod32(&[iv[0], a], 0, fold_msb),
        cs.add_words_mod32(&[iv[1], b], 0, fold_msb),
        cs.add_words_mod32(&[iv[2], c], 0, fold_msb),
        cs.add_words_mod32(&[iv[3], d], 0, fold_msb),
        cs.add_words_mod32(&[iv[4], e], 0, fold_msb),
        cs.add_words_mod32(&[iv[5], f], 0, fold_msb),
        cs.add_words_mod32(&[iv[6], g], 0, fold_msb),
        cs.add_words_mod32(&[iv[7], h], 0, fold_msb),
    ]
}

/// Swan-BTC Algebraic Block-2 + Triple Seam Collapse + Outer Pass in R1CS!
/// Implements ALL formally verified reductions from `swan/BitcoinPipeline.lean`:
///   - Constant-folded Block-2 schedule W_in[16..32] (0-constraint W[20..21], 13 deleted sigma calls)
///   - Triple Seam Collapse (`btc_seam_triple_collapse`): directly produces `e_out[1]` & `H_in[4]`!
///   - Outer Pass R0 collapse, R1 0-constraint `Maj`/`Ch` (`btc_outer_r1_maj_split`, `btc_outer_r1_ch_split`),
///     R2 1-constraint `Maj` (`zk_maj_const_r1cs_form`)
///   - Constant-folded Outer schedule W_out[16..31] (0-constraint W_out[24] MSB flip, 12 deleted sigma calls)
///   - Optional `pow96_only` mode (`btc_96bit_tail_indep`, `btc_96bit_target_zero_equiv`):
///     prunes `W_out[63]`, `R_out[63]`, `T2[59..62]` and checks `H_out[7]==0, H_out[6]==0, H_out[5]<=target_w5`!
pub fn r1cs_swan_b2_and_outer(
    cs: &mut R1cs,
    mid: &[Word32; 8],
    b2_vars: &[Word32; 4], // W_in[0..3] (merkle tail, time, bits, nonce)
    pow96_only: bool,
) -> ([Word32; 8], [Word32; 3]) {
    // --- BLOCK 2 SCHEDULE (W_in[4]=0x80000000, W_in[5..14]=0, W_in[15]=640) ---
    let mut wi = [Word32::from_const(0); 64];
    wi[0] = b2_vars[0];
    wi[1] = b2_vars[1];
    wi[2] = b2_vars[2];
    wi[3] = b2_vars[3];
    wi[4] = Word32::from_const(0x8000_0000);
    wi[15] = Word32::from_const(640);
    for t in 16..64 {
        let s0_w = if wi[t - 15].is_const().is_some() {
            Word32::from_const(s0(wi[t - 15].is_const().unwrap()))
        } else {
            cs.word_s0(&wi[t - 15])
        };
        let s1_w = if wi[t - 2].is_const().is_some() {
            Word32::from_const(s1(wi[t - 2].is_const().unwrap()))
        } else {
            cs.word_s1(&wi[t - 2])
        };
        wi[t] = cs.add_words_mod32(&[wi[t - 16], s0_w, wi[t - 7], s1_w], 0, true);
    }

    // --- BLOCK 2 ROUNDS 0..63 WITH TRIPLE SEAM COLLAPSE AT ROUND 63! ---
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *mid;
    for t in 0..63 {
        let s1_e = cs.word_big_s1(&e);
        let ch_e = cs.word_ch(&e, &f, &g);
        let s0_a = cs.word_big_s0(&a);
        let maj_a = cs.word_maj(&a, &b, &c);
        let e_new = cs.add_words_mod32(&[d, h, s1_e, ch_e, wi[t]], K[t], true);
        let a_new = cs.add_words_mod32(&[h, s1_e, ch_e, wi[t], s0_a, maj_a], K[t], true);
        h = g; g = f; f = e; e = e_new;
        d = c; c = b; b = a; a = a_new;
    }
    // Round 63 Triple Seam Collapse (`btc_seam_triple_collapse`):
    //   - Fold `mid[4]` into e64 -> directly produces `H_in[4]` (-1 Davies-Meyer add!)
    //   - Fold `mid[0] + C_E0` into a64 -> directly produces `e_out[1]` (-2 adds: `H_in[0]` and Outer R0 `e_out[1]`!)
    let s1_63 = cs.word_big_s1(&e);
    let ch_63 = cs.word_ch(&e, &f, &g);
    let s0_63 = cs.word_big_s0(&a);
    let maj_63 = cs.word_maj(&a, &b, &c);
    let h_in4 = cs.add_words_mod32(&[mid[4], d, h, s1_63, ch_63, wi[63]], K[63], true);
    let e_out1 = cs.add_words_mod32(
        &[mid[0], h, s1_63, ch_63, wi[63], s0_63, maj_63],
        K[63].wrapping_add(C_E0),
        true,
    );
    let h_in1 = cs.add_words_mod32(&[mid[1], a], 0, true);
    let h_in2 = cs.add_words_mod32(&[mid[2], b], 0, true);
    let h_in3 = cs.add_words_mod32(&[mid[3], c], 0, true);
    let h_in5 = cs.add_words_mod32(&[mid[5], e], 0, true);
    let h_in6 = cs.add_words_mod32(&[mid[6], f], 0, true);
    let h_in7 = cs.add_words_mod32(&[mid[7], g], 0, true);

    // --- OUTER PASS SCHEDULE W_out[1..63] (W_out[8]=0x80000000, W_out[9..14]=0, W_out[15]=256) ---
    let mut wo = [Word32::from_const(0); 64];
    // Note: W_out[0] = e_out[1] - C_E0 never needs to be materialized separately; fold `-C_E0` into W_out[16]!
    wo[1] = h_in1;
    wo[2] = h_in2;
    wo[3] = h_in3;
    wo[4] = h_in4;
    wo[5] = h_in5;
    wo[6] = h_in6;
    wo[7] = h_in7;
    wo[8] = Word32::from_const(0x8000_0000);
    wo[15] = Word32::from_const(256);
    let w_end = if pow96_only { 63 } else { 64 }; // `btc_96bit_tail_indep`: W_out[63] DELETED in PoW-96!
    for t in 16..w_end {
        let s0_w = if wo[t - 15].is_const().is_some() {
            Word32::from_const(s0(wo[t - 15].is_const().unwrap()))
        } else {
            cs.word_s0(&wo[t - 15])
        };
        let s1_w = if wo[t - 2].is_const().is_some() {
            Word32::from_const(s1(wo[t - 2].is_const().unwrap()))
        } else {
            cs.word_s1(&wo[t - 2])
        };
        if t == 16 {
            // W_out[16] = e_out[1] + s0(W_out[1]) - C_E0 (Triple Seam Collapse!)
            wo[16] = cs.add_words_mod32(&[e_out1, s0_w], 0u32.wrapping_sub(C_E0), true);
        } else {
            wo[t] = cs.add_words_mod32(&[wo[t - 16], s0_w, wo[t - 7], s1_w], 0, true);
        }
    }

    // --- OUTER PASS ROUNDS ---
    // Round 0 ALREADY COLLAPSED into `e_out1`! Recover `a_out1 = e_out1 + (C_A0 - C_E0)`.
    let a_out1 = cs.add_words_mod32(&[e_out1], C_A0_MINUS_E0, true);
    let iv_w = [
        Word32::from_const(IV[0]), Word32::from_const(IV[1]),
        Word32::from_const(IV[2]), Word32::from_const(IV[3]),
        Word32::from_const(IV[4]), Word32::from_const(IV[5]),
        Word32::from_const(IV[6]), Word32::from_const(IV[7]),
    ];

    // State entering Outer Round 1: (a_out1, IV0, IV1, IV2, e_out1, IV4, IV5, IV6)
    // Notice `IV*` are compile-time constants -> Outer R1 Maj & Ch cost ZERO R1CS constraints!
    // Outer R2 Maj(a2, a1, IV0) automatically drops to 1 constraint/bit via `bit_maj_opt`!
    let (mut oa, mut ob, mut oc, mut od, mut oe, mut of, mut og, mut oh) =
        (a_out1, iv_w[0], iv_w[1], iv_w[2], e_out1, iv_w[4], iv_w[5], iv_w[6]);

    let full_rounds = if pow96_only { 59 } else { 64 };
    for t in 1..full_rounds {
        let s1_e = cs.word_big_s1(&oe);
        let ch_e = cs.word_ch(&oe, &of, &og);
        let s0_a = cs.word_big_s0(&oa);
        let maj_a = cs.word_maj(&oa, &ob, &oc);
        let e_new = cs.add_words_mod32(&[od, oh, s1_e, ch_e, wo[t]], K[t], true);
        let a_new = cs.add_words_mod32(&[oh, s1_e, ch_e, wo[t], s0_a, maj_a], K[t], true);
        oh = og; og = of; of = oe; oe = e_new;
        od = oc; oc = ob; ob = oa; oa = a_new;
    }

    if !pow96_only {
        let h_out = [
            cs.add_words_mod32(&[oa], IV[0], true),
            cs.add_words_mod32(&[ob], IV[1], true),
            cs.add_words_mod32(&[oc], IV[2], true),
            cs.add_words_mod32(&[od], IV[3], true),
            cs.add_words_mod32(&[oe], IV[4], true),
            cs.add_words_mod32(&[of], IV[5], true),
            cs.add_words_mod32(&[og], IV[6], true),
            cs.add_words_mod32(&[oh], IV[7], true),
        ];
        let _ = (C_OUT_R1_MAJ_C, C_OUT_R1_CH_C);
        (h_out, [h_out[5], h_out[6], h_out[7]])
    } else {
        // Rounds 59..62: `btc_96bit_tail_indep` -> ONLY `e[60..63]` are needed!
        // `T2[59..62]` (`S0`, `Maj`, `a_new`) and ENTIRE Round 63 (`W_out[63]`, `T1[63]`, `T2[63]`) DELETED!
        // State entering t=59: (a59, a58, a57, a56, e59, e58, e57, e56)
        let d_seq = [od, oc, ob, oa]; // d[59]=a56, d[60]=a57, d[61]=a58, d[62]=a59!
        for (step, t) in (59..63).enumerate() {
            let s1_e = cs.word_big_s1(&oe);
            let ch_e = cs.word_ch(&oe, &of, &og);
            let e_new = cs.add_words_mod32(&[d_seq[step], oh, s1_e, ch_e, wo[t]], K[t], true);
            oh = og; og = of; of = oe; oe = e_new;
        }
        // Now oe = e63, of = e62, og = e61!
        // `btc_96bit_target_zero_equiv`: H_out[7]==0 <=> e61 == -IV7, H_out[6]==0 <=> e62 == -IV6 (ZERO DM adders!),
        // and H_out[5] = e63 + IV5!
        let h_out5 = cs.add_words_mod32(&[oe], IV[5], true);
        let dummy = [Word32::from_const(0); 8];
        // Return `[H_out[5], e62, e61]` — caller checks `e62 == -IV6` and `e61 == -IV7` with ZERO adders!
        (dummy, [h_out5, of, og])
    }
}

/// Complete Standard Baseline R1CS for 80-byte Bitcoin Header (`Block-1 + Block-2 + Outer`, full 256-bit hash).
pub fn build_r1cs_baseline_full256(hdr: &[u8; 80]) -> (R1cs, [u32; 8]) {
    let (b1_u, b2_u) = sha256_ref::header80_to_blocks(hdr);
    let mut cs = R1cs::new();
    // Standard generic SHA-256d gadget treats block inputs as witness words (no padding/IV specialization)
    let iv_w = core::array::from_fn(|i| cs.alloc_word32(IV[i]));
    let b1_w = core::array::from_fn(|i| cs.alloc_word32(b1_u[i]));
    let mid_w = r1cs_sha256_compress_standard(&mut cs, &iv_w, &b1_w, false);

    let b2_w = core::array::from_fn(|i| cs.alloc_word32(b2_u[i]));
    let h_in_w = r1cs_sha256_compress_standard(&mut cs, &mid_w, &b2_w, false);

    let mut out_blk = [Word32::from_const(0); 16];
    out_blk[..8].copy_from_slice(&h_in_w);
    out_blk[8] = cs.alloc_word32(0x8000_0000);
    for i in 9..15 { out_blk[i] = cs.alloc_word32(0); }
    out_blk[15] = cs.alloc_word32(256);
    let iv2_w = core::array::from_fn(|i| cs.alloc_word32(IV[i]));
    let h_out_w = r1cs_sha256_compress_standard(&mut cs, &iv2_w, &out_blk, false);
    let out_u = core::array::from_fn(|i| h_out_w[i].val(&cs.z));
    (cs, out_u)
}

/// Fair Constant-Aware Baseline R1CS (already knows IV & standard padding constants, but NO Swan algebraic reductions!).
pub fn build_r1cs_fair_baseline_full256(hdr: &[u8; 80]) -> (R1cs, [u32; 8]) {
    let (b1_u, b2_u) = sha256_ref::header80_to_blocks(hdr);
    let mut cs = R1cs::new();
    let iv_c = core::array::from_fn(|i| Word32::from_const(IV[i]));
    let b1_w = core::array::from_fn(|i| cs.alloc_word32(b1_u[i]));
    let mid_w = r1cs_sha256_compress_standard(&mut cs, &iv_c, &b1_w, false);

    let mut b2_w = [Word32::from_const(0); 16];
    for i in 0..4 { b2_w[i] = cs.alloc_word32(b2_u[i]); }
    b2_w[4] = Word32::from_const(0x8000_0000);
    b2_w[15] = Word32::from_const(640);
    let h_in_w = r1cs_sha256_compress_standard(&mut cs, &mid_w, &b2_w, false);

    let mut out_blk = [Word32::from_const(0); 16];
    out_blk[..8].copy_from_slice(&h_in_w);
    out_blk[8] = Word32::from_const(0x8000_0000);
    out_blk[15] = Word32::from_const(256);
    let h_out_w = r1cs_sha256_compress_standard(&mut cs, &iv_c, &out_blk, false);
    let out_u = core::array::from_fn(|i| h_out_w[i].val(&cs.z));
    (cs, out_u)
}

/// Swan-BTC Full 256-bit `block_hash` R1CS Verifier (Light Client / Bridge: 100% bit-exact 256-bit output!).
pub fn build_r1cs_swan_full256(hdr: &[u8; 80]) -> (R1cs, [u32; 8]) {
    let (b1_u, b2_u) = sha256_ref::header80_to_blocks(hdr);
    let mut cs = R1cs::new();
    let iv_c = core::array::from_fn(|i| Word32::from_const(IV[i]));
    let b1_w = core::array::from_fn(|i| cs.alloc_word32(b1_u[i]));
    // Block 1 also gets constant-IV R0/R1/R2 collapse automatically!
    let mid_w = r1cs_sha256_compress_standard(&mut cs, &iv_c, &b1_w, true);
    let b2_vars = core::array::from_fn(|i| cs.alloc_word32(b2_u[i]));
    let (h_out_w, _) = r1cs_swan_b2_and_outer(&mut cs, &mid_w, &b2_vars, false);
    let out_u = core::array::from_fn(|i| h_out_w[i].val(&cs.z));
    (cs, out_u)
}

/// Swan-BTC PoW-96 R1CS Verifier (`Block-1 + Block-2 + Outer`, proves `H_out[7]==0, H_out[6]==0, H_out[5]<=T`).
pub fn build_r1cs_swan_pow96(hdr: &[u8; 80], enforce_zero_h7: bool, target_w5: Option<u32>) -> (R1cs, [u32; 3]) {
    let (b1_u, b2_u) = sha256_ref::header80_to_blocks(hdr);
    let mut cs = R1cs::new();
    let iv_c = core::array::from_fn(|i| Word32::from_const(IV[i]));
    let b1_w = core::array::from_fn(|i| cs.alloc_word32(b1_u[i]));
    let mid_w = r1cs_sha256_compress_standard(&mut cs, &iv_c, &b1_w, true);
    let b2_vars = core::array::from_fn(|i| cs.alloc_word32(b2_u[i]));

    // For PoW-96 zero check, `btc_96bit_target_zero_equiv` checks `e61 == -IV7` & `e62 == -IV6`
    // directly with ZERO Davies-Meyer adders!
    let (_, top3_raw) = r1cs_swan_b2_and_outer(&mut cs, &mid_w, &b2_vars, true);
    if enforce_zero_h7 {
        cs.enforce_word_eq_const(&top3_raw[2], 0u32.wrapping_sub(IV[7]));
    }
    if let Some(tw5) = target_w5 {
        cs.enforce_word_eq_const(&top3_raw[1], 0u32.wrapping_sub(IV[6]));
        cs.enforce_word_le_const(&top3_raw[0], tw5);
    }
    let top3_u = [
        top3_raw[0].val(&cs.z),
        top3_raw[1].val(&cs.z).wrapping_add(IV[6]),
        top3_raw[2].val(&cs.z).wrapping_add(IV[7]),
    ];
    (cs, top3_u)
}

/// Midstate-Only & Private-Nonce Stratum ZK Share Proof Comparison (`Block-2 + Outer`):
///   1. Standard 2-compression (generic witness Block-2 + Outer)
///   2. Swan-BTC Midstate Full-256 (public/witness midstate + w0..w3)
///   3. Swan-BTC Midstate PoW-96   (public/witness midstate + w0..w3, pruned tail)
///   4. Swan-BTC Private-Nonce PoW-96 (known work template `midstate, w0, w1, w2`, ONLY `nonce` private:
///      collapses Block-2 R0..R3, R4 Maj/Ch split, W_in[16..17] + Seam + Outer R0..R2 + PoW-96 tail!)
pub fn build_r1cs_midstate_ab(hdr: &[u8; 80]) -> (usize, usize, usize, usize) {
    let (b1_u, b2_u) = sha256_ref::header80_to_blocks(hdr);
    let mid_u = sha256_ref::compress(IV, b1_u);

    // 1. Standard 2-compression (generic witness Block-2 + Outer)
    let mut cs_std = R1cs::new();
    let mid_w1 = core::array::from_fn(|i| cs_std.alloc_word32(mid_u[i]));
    let b2_w1 = core::array::from_fn(|i| cs_std.alloc_word32(b2_u[i]));
    let hin1 = r1cs_sha256_compress_standard(&mut cs_std, &mid_w1, &b2_w1, false);
    let mut ob1 = [Word32::from_const(0); 16];
    ob1[..8].copy_from_slice(&hin1);
    ob1[8] = cs_std.alloc_word32(0x8000_0000);
    for i in 9..15 { ob1[i] = cs_std.alloc_word32(0); }
    ob1[15] = cs_std.alloc_word32(256);
    let iv_w1 = core::array::from_fn(|i| cs_std.alloc_word32(IV[i]));
    let _ = r1cs_sha256_compress_standard(&mut cs_std, &iv_w1, &ob1, false);
    cs_std.verify_satisfied().unwrap();

    // 2. Swan-BTC Midstate Full-256
    let mut cs_s256 = R1cs::new();
    let mid_w2 = core::array::from_fn(|i| cs_s256.alloc_word32(mid_u[i]));
    let b2_v2 = core::array::from_fn(|i| cs_s256.alloc_word32(b2_u[i]));
    let _ = r1cs_swan_b2_and_outer(&mut cs_s256, &mid_w2, &b2_v2, false);
    cs_s256.verify_satisfied().unwrap();

    // 3. Swan-BTC Midstate PoW-96
    let mut cs_s96 = R1cs::new();
    let mid_w3 = core::array::from_fn(|i| cs_s96.alloc_word32(mid_u[i]));
    let b2_v3 = core::array::from_fn(|i| cs_s96.alloc_word32(b2_u[i]));
    let _ = r1cs_swan_b2_and_outer(&mut cs_s96, &mid_w3, &b2_v3, true);
    cs_s96.verify_satisfied().unwrap();

    // 4. Swan-BTC Private-Nonce Stratum PoW-96 (known work template: midstate + w0..w2 constant, ONLY nonce private!)
    let mut cs_nonce = R1cs::new();
    let mid_c = core::array::from_fn(|i| Word32::from_const(mid_u[i]));
    let b2_v4 = [
        Word32::from_const(b2_u[0]),
        Word32::from_const(b2_u[1]),
        Word32::from_const(b2_u[2]),
        cs_nonce.alloc_word32(b2_u[3]), // ONLY the 32-bit nonce is witness!
    ];
    let (_, top3_raw) = r1cs_swan_b2_and_outer(&mut cs_nonce, &mid_c, &b2_v4, true);
    let exp = sha256_ref::sha256d_header80(hdr);
    assert_eq!(top3_raw[2].val(&cs_nonce.z).wrapping_add(IV[7]), exp[7]);
    assert_eq!(top3_raw[1].val(&cs_nonce.z).wrapping_add(IV[6]), exp[6]);
    assert_eq!(top3_raw[0].val(&cs_nonce.z), exp[5]);
    cs_nonce.verify_satisfied().unwrap();

    (
        cs_std.num_constraints(),
        cs_s256.num_constraints(),
        cs_s96.num_constraints(),
        cs_nonce.num_constraints(),
    )
}
