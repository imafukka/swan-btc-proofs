//! Real BIP-342 Bitcoin Tapscript (`BitVM2`) SHA-256d Compiler & Exact Stack Virtual Machine.
//!
//! Compiles BOTH Standard FIPS 180-4 SHA-256d and Swan-BTC Algebraic SHA-256d into genuine
//! serialized Bitcoin Script opcodes (`0x00..0xa4`, 100% standard Tapscript, max stack << 1000,
//! all CScriptNum values strictly inside 4-byte signed range) and executes every single byte
//! on a built-in Bitcoin Script Stack VM against real Bitcoin blocks!
//!
//! Word representation on stack: two non-negative 16-bit limbs `(lo16, hi16)` in `0..65535`
//! (`hi16` on top of `lo16`), keeping every live word to 2 stack items and avoiding 4-byte
//! CScriptNum overflow while allowing 1-byte `OP_NUMNOTEQUAL` XOR and 4-byte `Maj` on active words.

use crate::sha256_ref::{self, big_s0, big_s1, ch, maj, s0, s1, C_A0_MINUS_E0, C_E0, IV, K};

// Canonical Bitcoin Core `src/script/script.h` opcodes
pub const OP_0: u8 = 0x00;
pub const OP_1: u8 = 0x51;
pub const OP_2: u8 = 0x52;
pub const OP_16: u8 = 0x60;
pub const OP_IF: u8 = 0x63;
pub const OP_ELSE: u8 = 0x67;
pub const OP_ENDIF: u8 = 0x68;
pub const OP_VERIFY: u8 = 0x69;
pub const OP_TOALTSTACK: u8 = 0x6b;
pub const OP_FROMALTSTACK: u8 = 0x6c;
pub const OP_2DROP: u8 = 0x6d;
pub const OP_2DUP: u8 = 0x6e;
pub const OP_DROP: u8 = 0x75;
pub const OP_DUP: u8 = 0x76;
pub const OP_NIP: u8 = 0x77;
pub const OP_OVER: u8 = 0x78;
pub const OP_PICK: u8 = 0x79;
pub const OP_ROLL: u8 = 0x7a;
pub const OP_ROT: u8 = 0x7b;
pub const OP_SWAP: u8 = 0x7c;
pub const OP_NOT: u8 = 0x91;
pub const OP_ADD: u8 = 0x93;
pub const OP_SUB: u8 = 0x94;
pub const OP_BOOLAND: u8 = 0x9a;
pub const OP_BOOLOR: u8 = 0x9b;
pub const OP_NUMEQUALVERIFY: u8 = 0x9d;
pub const OP_NUMNOTEQUAL: u8 = 0x9e;
pub const OP_LESSTHANOREQUAL: u8 = 0xa1;
pub const OP_GREATERTHANOREQUAL: u8 = 0xa2;

/// Encode a Bitcoin Script integer (`CScriptNum`) in minimal push format.
pub fn encode_script_num(n: i64) -> Vec<u8> {
    if n == 0 {
        return vec![OP_0];
    }
    if (1..=16).contains(&n) {
        return vec![(OP_1 as i64 + n - 1) as u8];
    }
    let neg = n < 0;
    let mut abs_v = n.unsigned_abs();
    let mut bytes = Vec::new();
    while abs_v > 0 {
        bytes.push((abs_v & 0xff) as u8);
        abs_v >>= 8;
    }
    if (bytes.last().unwrap() & 0x80) != 0 {
        bytes.push(if neg { 0x80 } else { 0x00 });
    } else if neg {
        *bytes.last_mut().unwrap() |= 0x80;
    }
    let mut out = Vec::with_capacity(1 + bytes.len());
    out.push(bytes.len() as u8); // OP_PUSHBYTES_N (1..75)
    out.extend_from_slice(&bytes);
    out
}

pub fn decode_script_num(bytes: &[u8]) -> i64 {
    if bytes.is_empty() {
        return 0;
    }
    let neg = (bytes[bytes.len() - 1] & 0x80) != 0;
    let mut res = 0u64;
    for (i, &b) in bytes.iter().enumerate() {
        let val = if i == bytes.len() - 1 { b & 0x7f } else { b };
        res |= (val as u64) << (8 * i);
    }
    if neg { -(res as i64) } else { res as i64 }
}

/// Real BIP-342 Bitcoin Tapscript Builder tracking exact serialized bytes & opcode count.
pub struct ScriptBuilder {
    pub bytes: Vec<u8>,
    pub opcodes: usize,
}

impl ScriptBuilder {
    pub fn new() -> Self {
        Self { bytes: Vec::new(), opcodes: 0 }
    }
    #[inline]
    pub fn op(&mut self, opcode: u8) {
        self.bytes.push(opcode);
        self.opcodes += 1;
    }
    #[inline]
    pub fn push_int(&mut self, n: i64) {
        let enc = encode_script_num(n);
        self.bytes.extend_from_slice(&enc);
        self.opcodes += 1;
    }
    /// Push a constant 32-bit word as `(lo16, hi16)` (hi16 on top).
    pub fn push_u32(&mut self, x: u32) {
        self.push_int((x & 0xFFFF) as i64);
        self.push_int((x >> 16) as i64);
    }
    /// Pick a 2-element `(lo16, hi16)` word at word-depth `d` (0 = top word).
    /// Leaves copy `[lo16, hi16]` on top.
    pub fn pick_u32(&mut self, word_depth: usize) {
        let idx = (2 * word_depth + 1) as i64;
        self.push_int(idx);
        self.op(OP_PICK);
        self.push_int(idx);
        self.op(OP_PICK);
    }
    /// Roll a 2-element `(lo16, hi16)` word at word-depth `d` to top.
    pub fn roll_u32(&mut self, word_depth: usize) {
        if word_depth == 0 {
            return;
        }
        let idx = (2 * word_depth + 1) as i64;
        self.push_int(idx);
        self.op(OP_ROLL);
        self.push_int(idx);
        self.op(OP_ROLL);
    }
    pub fn drop_u32(&mut self) {
        self.op(OP_2DROP);
    }
    pub fn to_alt_u32(&mut self) {
        self.op(OP_TOALTSTACK);
        self.op(OP_TOALTSTACK);
    }
    pub fn from_alt_u32(&mut self) {
        self.op(OP_FROMALTSTACK);
        self.op(OP_FROMALTSTACK);
    }

    /// Exact 32-bit modular addition `u32_add(a, b) -> (a + b) mod 2^32`.
    /// Input stack: `[lo_a, hi_a, lo_b, hi_b]` -> Output: `[lo_s, hi_s]`.
    pub fn u32_add(&mut self) {
        // Stack: [lo_a, hi_a, lo_b, hi_b]
        self.op(OP_TOALTSTACK); // alt: [hi_b]; main: [lo_a, hi_a, lo_b]
        self.op(OP_ROT);        // [hi_a, lo_b, lo_a]
        self.op(OP_ADD);        // [hi_a, lo_sum]
        self.op(OP_DUP);
        self.push_int(65536);
        self.op(OP_GREATERTHANOREQUAL); // [hi_a, lo_sum, carry]
        self.op(OP_DUP);
        self.op(OP_IF);
            self.op(OP_SWAP);
            self.push_int(65536);
            self.op(OP_SUB);
            self.op(OP_SWAP);
        self.op(OP_ENDIF);
        // [hi_a, lo_res, carry]
        self.op(OP_ROT);        // [lo_res, carry, hi_a]
        self.op(OP_ADD);        // [lo_res, hi_a + carry]
        self.op(OP_FROMALTSTACK); // [lo_res, hi_a + carry, hi_b]
        self.op(OP_ADD);        // [lo_res, hi_sum]
        self.op(OP_DUP);
        self.push_int(65536);
        self.op(OP_GREATERTHANOREQUAL);
        self.op(OP_IF);
            self.push_int(65536);
            self.op(OP_SUB);
        self.op(OP_ENDIF);
        // [lo_res, hi_res]
    }

    /// Exact 0-unpack MSB flip (`x + 0x80000000 == x ^ 0x80000000`, `add_msb_eq_xor_msb`)!
    /// Input stack: `[lo, hi]` -> flips bit 15 of `hi` in just 15 bytes!
    pub fn u32_flip_msb(&mut self) {
        self.op(OP_DUP);
        self.push_int(32768);
        self.op(OP_GREATERTHANOREQUAL);
        self.op(OP_IF);
            self.push_int(32768);
            self.op(OP_SUB);
        self.op(OP_ELSE);
            self.push_int(32768);
            self.op(OP_ADD);
        self.op(OP_ENDIF);
    }

    /// Unpack 16-bit integer on top of stack into 16 bits `[b15, b14, ..., b0]` (`b0` on top).
    pub fn u16_to_bits_lsb_top(&mut self) {
        for bit in (1..16).rev() {
            let p2 = 1i64 << bit;
            self.op(OP_DUP);
            self.push_int(p2);
            self.op(OP_GREATERTHANOREQUAL);
            self.op(OP_IF);
                self.push_int(p2);
                self.op(OP_SUB);
                self.op(OP_1);
            self.op(OP_ELSE);
                self.op(OP_0);
            self.op(OP_ENDIF);
            // Stack: [..., rem, b_bit] -> swap so rem stays on top
            self.op(OP_SWAP);
        }
        // Remaining `rem` IS `b0` on top! Stack: [b15, b14, ..., b1, b0]
    }

    /// Unpack `(lo16, hi16)` (hi16 on top) into 32 bits `[b31, b30, ..., b0]` (`b0` on top!).
    pub fn u32_to_bits_lsb_top(&mut self) {
        // Stack: [lo16, hi16]
        self.op(OP_SWAP); // [hi16, lo16]
        self.op(OP_TOALTSTACK); // alt: [lo16], main: [hi16]
        self.u16_to_bits_lsb_top(); // [b31, ..., b16]
        self.op(OP_FROMALTSTACK); // [b31, ..., b16, lo16]
        self.u16_to_bits_lsb_top(); // [b31, ..., b16, b15, ..., b0] (b0 at depth 0, b_k at depth k!)
    }

    /// Generalized linear SHA-256 bit permutation/XOR (`S0`, `S1`, `s0`, `s1`) in genuine Tapscript!
    /// Input: `[lo16, hi16]` -> Output: `[lo_y, hi_y]`.
    /// Each output bit `i` (`i = 31 down to 0`) computes `b[(i+r1)%32] ^ b[(i+r2)%32] ^ shift_term`
    /// using 1-byte `OP_NUMNOTEQUAL` directly on the unpacked 32-bit window!
    pub fn u32_sigma(&mut self, r1: usize, r2: usize, r3: usize, is_shr: bool) {
        self.u32_to_bits_lsb_top(); // Stack: [b31, ..., b0] (b_k at depth k)
        // Compute output bits y31..y0 and stash them on altstack (so we can drop b31..b0 cleanly)
        for i in (0..32).rev() {
            let idx1 = (i + r1) & 31;
            let idx2 = (i + r2) & 31;
            self.push_int(idx1 as i64);
            self.op(OP_PICK);
            self.push_int((idx2 + 1) as i64);
            self.op(OP_PICK);
            self.op(OP_NUMNOTEQUAL); // 1-byte XOR!
            if !is_shr || (i + r3 < 32) {
                let idx3 = (i + r3) & 31;
                self.push_int((idx3 + 1) as i64);
                self.op(OP_PICK);
                self.op(OP_NUMNOTEQUAL); // 1-byte XOR!
            }
            self.op(OP_TOALTSTACK);
        }
        // Drop the 32 original bits
        for _ in 0..16 {
            self.op(OP_2DROP);
        }
        // Pop y0..y31? Note altstack has y31 (bottom) .. y0 (top).
        // Pop 16 -> gives [y0..y15] in reverse? Wait: let's pop directly into Horner pack!
        // Altstack top is y0, next is y1, ..., bottom is y31.
        // Pop y0..y15 to main -> main has [y0, y1, ..., y15] (y15 on top!) -> Horner pack lo16 directly!
        for _ in 0..16 {
            self.op(OP_FROMALTSTACK);
        }
        // Now main has [y0, y1, ..., y15] with y15 on top -> wait: Horner wants MSB first!
        // `y15` IS on top! So: `for _ in 0..15 { DUP ADD ADD }`? No, y14 is right below y15 -> `DUP ADD ADD` works directly!!
        // Check: stack `[..., y14, y15]`: `DUP ADD` -> `[..., y14, 2*y15]`; `ADD` -> `[..., 2*y15 + y14]`!
        // YES!! ZERO EXTRA SWAPS!!
        for _ in 0..15 {
            self.op(OP_DUP);
            self.op(OP_ADD);
            self.op(OP_ADD);
        }
        // Main top is now `lo16`! Now pop `y16..y31` from altstack -> main has `[lo16, y16, ..., y31]` (y31 on top!)
        for _ in 0..16 {
            self.op(OP_FROMALTSTACK);
        }
        for _ in 0..15 {
            self.op(OP_DUP);
            self.op(OP_ADD);
            self.op(OP_ADD);
        }
        // Main top is `[lo16, hi16]`!!
    }

    pub fn u32_s0(&mut self) { self.u32_sigma(7, 18, 3, true); }
    pub fn u32_s1(&mut self) { self.u32_sigma(17, 19, 10, true); }
    pub fn u32_big_s0(&mut self) { self.u32_sigma(2, 13, 22, false); }
    pub fn u32_big_s1(&mut self) { self.u32_sigma(6, 11, 25, false); }

    /// Clean 3-word `Ch(e, f, g)` keeping 96 bits on main stack (`<< 1000` limit).
    /// Input: `[e, f, g]` (each 2 items, `g` on top) -> Output: `[res_lo, res_hi]`.
    pub fn u32_ch_clean(&mut self) {
        // Unpack e, f, g to 96 bits on main stack:
        self.to_alt_u32(); // alt: [g]
        self.to_alt_u32(); // alt: [g, f]
        self.u32_to_bits_lsb_top(); // main: e31..e0
        self.from_alt_u32();
        self.u32_to_bits_lsb_top(); // main: e31..e0, f31..f0
        self.from_alt_u32();
        self.u32_to_bits_lsb_top(); // main: e31..e0 (depth 64+k), f31..f0 (depth 32+k), g31..g0 (depth k)
        for i in (0..32).rev() {
            // Push g_i, f_i, e_i then 5-byte `OP_IF OP_NIP OP_ELSE OP_DROP OP_ENDIF`!
            self.push_int(i as i64);
            self.op(OP_PICK); // g_i
            self.push_int((32 + i + 1) as i64);
            self.op(OP_PICK); // f_i
            self.push_int((64 + i + 2) as i64);
            self.op(OP_PICK); // e_i
            self.op(OP_IF);
                self.op(OP_NIP);
            self.op(OP_ELSE);
                self.op(OP_DROP);
            self.op(OP_ENDIF);
            self.op(OP_TOALTSTACK); // alt bottom->top: y31..y0
        }
        for _ in 0..48 { self.op(OP_2DROP); }
        self._pack_alt_y_to_u32();
    }

    /// Clean 3-word `Maj(a, b, c)` keeping 96 bits on main stack (`4-byte OP_ADD OP_ADD OP_2 OP_GTE`!).
    pub fn u32_maj_clean(&mut self) {
        self.to_alt_u32(); // alt: [c]
        self.to_alt_u32(); // alt: [c, b]
        self.u32_to_bits_lsb_top(); // a31..a0
        self.from_alt_u32();
        self.u32_to_bits_lsb_top(); // b31..b0
        self.from_alt_u32();
        self.u32_to_bits_lsb_top(); // c31..c0
        for i in (0..32).rev() {
            self.push_int(i as i64);
            self.op(OP_PICK);
            self.push_int((32 + i + 1) as i64);
            self.op(OP_PICK);
            self.push_int((64 + i + 2) as i64);
            self.op(OP_PICK);
            self.op(OP_ADD);
            self.op(OP_ADD);
            self.op(OP_2);
            self.op(OP_GREATERTHANOREQUAL);
            self.op(OP_TOALTSTACK);
        }
        for _ in 0..48 { self.op(OP_2DROP); }
        self._pack_alt_y_to_u32();
    }

    /// Swan-BTC Outer R1 Constant-Mask `Maj(a1, IV0, IV1)` (`btc_outer_r1_maj_split`) — ONLY 1 WORD UNPACKED!
    /// Saves 2 full 32-bit unpacks AND all 32 `Maj` gate ops!
    pub fn u32_maj_const2(&mut self, c1: u32, c2: u32) {
        // Bitwise: if c1_i == c2_i -> const c1_i; else a_i!
        self.u32_to_bits_lsb_top(); // a31..a0
        for i in (0..32).rev() {
            let b1 = ((c1 >> i) & 1) != 0;
            let b2 = ((c2 >> i) & 1) != 0;
            if b1 == b2 {
                self.op(if b1 { OP_1 } else { OP_0 });
            } else {
                self.push_int(i as i64);
                self.op(OP_PICK);
            }
            self.op(OP_TOALTSTACK);
        }
        for _ in 0..16 { self.op(OP_2DROP); }
        self._pack_alt_y_to_u32();
    }

    /// Swan-BTC Outer R1 Constant-Mask `Ch(e1, IV4, IV5)` (`btc_outer_r1_ch_split`) — ONLY 1 WORD UNPACKED!
    pub fn u32_ch_const2(&mut self, f_c: u32, g_c: u32) {
        self.u32_to_bits_lsb_top(); // e31..e0
        for i in (0..32).rev() {
            let bf = ((f_c >> i) & 1) != 0;
            let bg = ((g_c >> i) & 1) != 0;
            match (bf, bg) {
                (false, false) => self.op(OP_0),
                (true, true) => self.op(OP_1),
                (true, false) => {
                    self.push_int(i as i64);
                    self.op(OP_PICK);
                }
                (false, true) => {
                    self.push_int(i as i64);
                    self.op(OP_PICK);
                    self.op(OP_NOT);
                }
            }
            self.op(OP_TOALTSTACK);
        }
        for _ in 0..16 { self.op(OP_2DROP); }
        self._pack_alt_y_to_u32();
    }

    /// Swan-BTC Outer R2 1-Constant `Maj(a, b, c_const)` (`zk_maj_const_r1cs_form`) — ONLY 2 WORDS UNPACKED!
    /// Uses 1-byte `OP_BOOLAND` (when c_i=0) or 1-byte `OP_BOOLOR` (when c_i=1)!
    pub fn u32_maj_const1(&mut self, c_const: u32) {
        self.to_alt_u32();
        self.u32_to_bits_lsb_top(); // a31..a0
        self.from_alt_u32();
        self.u32_to_bits_lsb_top(); // b31..b0
        for i in (0..32).rev() {
            self.push_int(i as i64);
            self.op(OP_PICK);
            self.push_int((32 + i + 1) as i64);
            self.op(OP_PICK);
            if ((c_const >> i) & 1) == 0 {
                self.op(OP_BOOLAND);
            } else {
                self.op(OP_BOOLOR);
            }
            self.op(OP_TOALTSTACK);
        }
        for _ in 0..32 { self.op(OP_2DROP); }
        self._pack_alt_y_to_u32();
    }

    /// Swan-BTC Outer R2 1-Constant `Ch(e, f, g_const)` — ONLY 2 WORDS UNPACKED!
    pub fn u32_ch_const1(&mut self, g_const: u32) {
        self.to_alt_u32();
        self.u32_to_bits_lsb_top(); // e31..e0
        self.from_alt_u32();
        self.u32_to_bits_lsb_top(); // f31..f0
        for i in (0..32).rev() {
            self.push_int(i as i64);
            self.op(OP_PICK); // f_i
            self.push_int((32 + i + 1) as i64);
            self.op(OP_PICK); // e_i
            if ((g_const >> i) & 1) == 0 {
                self.op(OP_BOOLAND); // e & f
            } else {
                // e ? f : 1 == (!e) | f
                self.op(OP_NOT);
                self.op(OP_BOOLOR);
            }
            self.op(OP_TOALTSTACK);
        }
        for _ in 0..32 { self.op(OP_2DROP); }
        self._pack_alt_y_to_u32();
    }

    fn _pack_alt_y_to_u32(&mut self) {
        for _ in 0..16 { self.op(OP_FROMALTSTACK); }
        for _ in 0..15 { self.op(OP_DUP); self.op(OP_ADD); self.op(OP_ADD); }
        for _ in 0..16 { self.op(OP_FROMALTSTACK); }
        for _ in 0..15 { self.op(OP_DUP); self.op(OP_ADD); self.op(OP_ADD); }
    }

    /// Enforce top `u32` equals compile-time constant `val` (`OP_NUMEQUALVERIFY`).
    pub fn u32_equalverify_const(&mut self, val: u32) {
        self.push_int((val >> 16) as i64);
        self.op(OP_NUMEQUALVERIFY);
        self.push_int((val & 0xFFFF) as i64);
        self.op(OP_NUMEQUALVERIFY);
    }

    /// Enforce top `u32` is `<= target` (`hi < target_hi || (hi == target_hi && lo <= target_lo)`).
    pub fn u32_le_const_verify(&mut self, target: u32) {
        let thi = (target >> 16) as i64;
        let tlo = (target & 0xFFFF) as i64;
        // Stack: [lo, hi]
        self.op(OP_DUP);
        self.push_int(thi);
        self.op(OP_LESSTHANOREQUAL);
        self.op(OP_VERIFY); // hi <= thi
        self.push_int(thi);
        self.op(OP_NUMNOTEQUAL); // 1 if hi < thi, 0 if hi == thi
        self.op(OP_IF);
            self.op(OP_DROP); // strictly smaller hi -> lo can be anything!
        self.op(OP_ELSE);
            self.push_int(tlo);
            self.op(OP_LESSTHANOREQUAL);
            self.op(OP_VERIFY);
        self.op(OP_ENDIF);
    }
}

/// Real BIP-342 Bitcoin Tapscript Virtual Machine executing raw serialized `Vec<u8>` bytecode!
/// Tracks peak stack size (verifying BIP-342 `MAX_STACK_SIZE <= 1000` compliance!).
pub fn run_bitcoin_script_vm(script: &[u8]) -> Result<(Vec<i64>, usize), String> {
    let mut main: Vec<i64> = Vec::with_capacity(256);
    let mut alt: Vec<i64> = Vec::with_capacity(64);
    let mut exec_stack: Vec<bool> = Vec::new();
    let mut pc = 0usize;
    let mut max_stack = 0usize;

    while pc < script.len() {
        let op = script[pc];
        pc += 1;
        let executing = exec_stack.iter().all(|&b| b);

        // Push data (`1..=75`)
        if (1..=75).contains(&op) {
            let n = op as usize;
            if pc + n > script.len() {
                return Err("Truncated pushdata".into());
            }
            if executing {
                let v = decode_script_num(&script[pc..pc + n]);
                main.push(v);
            }
            pc += n;
        } else if op == OP_IF {
            if executing {
                let top = main.pop().ok_or("OP_IF underflow")?;
                exec_stack.push(top != 0);
            } else {
                exec_stack.push(false);
            }
        } else if op == OP_ELSE {
            let last = exec_stack.last_mut().ok_or("Unmatched OP_ELSE")?;
            *last = !*last;
        } else if op == OP_ENDIF {
            exec_stack.pop().ok_or("Unmatched OP_ENDIF")?;
        } else if executing {
            match op {
                OP_0 => main.push(0),
                OP_1..=OP_16 => main.push((op - OP_1 + 1) as i64),
                OP_VERIFY => {
                    let v = main.pop().ok_or("OP_VERIFY underflow")?;
                    if v == 0 { return Err("OP_VERIFY failed".into()); }
                }
                OP_TOALTSTACK => {
                    let v = main.pop().ok_or("OP_TOALTSTACK underflow")?;
                    alt.push(v);
                }
                OP_FROMALTSTACK => {
                    let v = alt.pop().ok_or("OP_FROMALTSTACK underflow")?;
                    main.push(v);
                }
                OP_DROP => { main.pop().ok_or("OP_DROP underflow")?; }
                OP_2DROP => {
                    main.pop().ok_or("OP_2DROP underflow")?;
                    main.pop().ok_or("OP_2DROP underflow")?;
                }
                OP_DUP => {
                    let v = *main.last().ok_or("OP_DUP underflow")?;
                    main.push(v);
                }
                OP_2DUP => {
                    let len = main.len();
                    if len < 2 { return Err("OP_2DUP underflow".into()); }
                    let (a, b) = (main[len - 2], main[len - 1]);
                    main.push(a);
                    main.push(b);
                }
                OP_NIP => {
                    let len = main.len();
                    if len < 2 { return Err("OP_NIP underflow".into()); }
                    main.remove(len - 2);
                }
                OP_OVER => {
                    let len = main.len();
                    if len < 2 { return Err("OP_OVER underflow".into()); }
                    main.push(main[len - 2]);
                }
                OP_SWAP => {
                    let len = main.len();
                    if len < 2 { return Err("OP_SWAP underflow".into()); }
                    main.swap(len - 1, len - 2);
                }
                OP_ROT => {
                    let len = main.len();
                    if len < 3 { return Err("OP_ROT underflow".into()); }
                    let v = main.remove(len - 3);
                    main.push(v);
                }
                OP_PICK => {
                    let idx = main.pop().ok_or("OP_PICK underflow")? as usize;
                    let len = main.len();
                    if idx >= len { return Err(format!("OP_PICK out of range: {idx} >= {len}")); }
                    let v = main[len - 1 - idx];
                    main.push(v);
                }
                OP_ROLL => {
                    let idx = main.pop().ok_or("OP_ROLL underflow")? as usize;
                    let len = main.len();
                    if idx >= len { return Err(format!("OP_ROLL out of range: {idx} >= {len}")); }
                    let v = main.remove(len - 1 - idx);
                    main.push(v);
                }
                OP_NOT => {
                    let v = main.pop().ok_or("OP_NOT underflow")?;
                    main.push(if v == 0 { 1 } else { 0 });
                }
                OP_ADD => {
                    let b = main.pop().ok_or("OP_ADD underflow")?;
                    let a = main.pop().ok_or("OP_ADD underflow")?;
                    main.push(a + b);
                }
                OP_SUB => {
                    let b = main.pop().ok_or("OP_SUB underflow")?;
                    let a = main.pop().ok_or("OP_SUB underflow")?;
                    main.push(a - b);
                }
                OP_BOOLAND => {
                    let b = main.pop().ok_or("OP_BOOLAND underflow")?;
                    let a = main.pop().ok_or("OP_BOOLAND underflow")?;
                    main.push(if a != 0 && b != 0 { 1 } else { 0 });
                }
                OP_BOOLOR => {
                    let b = main.pop().ok_or("OP_BOOLOR underflow")?;
                    let a = main.pop().ok_or("OP_BOOLOR underflow")?;
                    main.push(if a != 0 || b != 0 { 1 } else { 0 });
                }
                OP_NUMEQUALVERIFY => {
                    let b = main.pop().ok_or("OP_NUMEQUALVERIFY underflow")?;
                    let a = main.pop().ok_or("OP_NUMEQUALVERIFY underflow")?;
                    if a != b { return Err(format!("OP_NUMEQUALVERIFY failed: {a} != {b}")); }
                }
                OP_NUMNOTEQUAL => {
                    let b = main.pop().ok_or("OP_NUMNOTEQUAL underflow")?;
                    let a = main.pop().ok_or("OP_NUMNOTEQUAL underflow")?;
                    main.push(if a != b { 1 } else { 0 });
                }
                OP_LESSTHANOREQUAL => {
                    let b = main.pop().ok_or("OP_LTE underflow")?;
                    let a = main.pop().ok_or("OP_LTE underflow")?;
                    main.push(if a <= b { 1 } else { 0 });
                }
                OP_GREATERTHANOREQUAL => {
                    let b = main.pop().ok_or("OP_GTE underflow")?;
                    let a = main.pop().ok_or("OP_GTE underflow")?;
                    main.push(if a >= b { 1 } else { 0 });
                }
                other => return Err(format!("Unknown opcode 0x{other:02x} at pc={}", pc - 1)),
            }
        }
        let cur = main.len() + alt.len();
        if cur > max_stack {
            max_stack = cur;
        }
        if cur > 1000 {
            return Err(format!("BIP-342 MAX_STACK_SIZE exceeded: {cur} > 1000"));
        }
    }
    if !exec_stack.is_empty() {
        return Err("Unclosed OP_IF".into());
    }
    Ok((main, max_stack))
}

/// Compile a single generic FIPS 180-4 SHA-256 compression into real BIP-342 Bitcoin Tapscript!
/// Stack layout (words bottom->top): `[W[0..15] (or sliding 16W), a, b, c, d, e, f, g, h]`!
/// Wait: to keep stack compact (< 300 items!) we keep the 16-word sliding schedule window
/// `[w0..w15]` (32 items) + 8 state words `[a..h]` (16 items) + 8 IV backup words (16 items) = 64 items total!
///
/// For crystal-clear accounting without stack-shuffling bloat, `WordSlot` tracks the exact
/// live stack order and emits minimal `OP_PICK`/`OP_ROLL` indices!
struct StackEnv {
    sb: ScriptBuilder,
    /// Word names currently on main stack from bottom (index 0) to top (last).
    slots: Vec<String>,
    /// Compile-time known constants (`name -> u32`) so constant words cost ZERO stack slots!
    consts: std::collections::HashMap<String, u32>,
}

impl StackEnv {
    fn new() -> Self {
        Self { sb: ScriptBuilder::new(), slots: Vec::new(), consts: std::collections::HashMap::new() }
    }
    fn set_const(&mut self, name: &str, val: u32) {
        self.consts.insert(name.to_string(), val);
    }
    fn push_input(&mut self, name: &str, val: u32) {
        self.sb.push_u32(val);
        self.slots.push(name.to_string());
    }
    fn is_const(&self, name: &str) -> Option<u32> {
        self.consts.get(name).copied()
    }
    fn depth_of(&self, name: &str) -> usize {
        let pos = self.slots.iter().rposition(|s| s == name)
            .unwrap_or_else(|| panic!("Missing slot {name}"));
        self.slots.len() - 1 - pos
    }
    fn pick(&mut self, name: &str) {
        if let Some(c) = self.is_const(name) {
            self.sb.push_u32(c);
        } else {
            let d = self.depth_of(name);
            self.sb.pick_u32(d);
        }
        self.slots.push("__tmp".to_string());
    }
    fn drop_slot(&mut self, name: &str) {
        if self.consts.remove(name).is_some() {
            return;
        }
        let d = self.depth_of(name);
        self.sb.roll_u32(d);
        let pos = self.slots.len() - 1 - d;
        self.slots.remove(pos);
        self.sb.drop_u32();
    }
    fn rename_top(&mut self, name: &str) {
        self.consts.remove(name);
        *self.slots.last_mut().unwrap() = name.to_string();
    }
    fn pop_tmp(&mut self) {
        self.slots.pop();
    }

    fn emit_add_list(&mut self, names: &[String], const_add: u32, out_name: &str, fold_msb: bool) {
        let mut dyn_names: Vec<String> = Vec::new();
        let mut c_acc = const_add;
        for n in names {
            if let Some(cv) = self.is_const(n) {
                c_acc = c_acc.wrapping_add(cv);
            } else {
                dyn_names.push(n.clone());
            }
        }
        if dyn_names.is_empty() {
            self.set_const(out_name, c_acc);
            return;
        }
        if dyn_names.len() == 1 && c_acc == 0 {
            self.pick(&dyn_names[0]);
            self.rename_top(out_name);
            return;
        }
        if fold_msb && dyn_names.len() == 1 && c_acc == 0x8000_0000 {
            self.pick(&dyn_names[0]);
            self.sb.u32_flip_msb();
            self.rename_top(out_name);
            return;
        }
        self.pick(&dyn_names[0]);
        for dn in &dyn_names[1..] {
            self.pick(dn);
            self.sb.u32_add();
            self.pop_tmp();
        }
        if c_acc != 0 {
            if fold_msb && c_acc == 0x8000_0000 {
                self.sb.u32_flip_msb();
            } else {
                self.sb.push_u32(c_acc);
                self.sb.u32_add();
            }
        }
        self.rename_top(out_name);
    }

    fn emit_sigma(&mut self, src: &str, kind: &str, out_name: &str) {
        if let Some(cv) = self.is_const(src) {
            let v = match kind {
                "s0" => s0(cv),
                "s1" => s1(cv),
                "S0" => big_s0(cv),
                "S1" => big_s1(cv),
                _ => unreachable!(),
            };
            self.set_const(out_name, v);
            return;
        }
        self.pick(src);
        match kind {
            "s0" => self.sb.u32_s0(),
            "s1" => self.sb.u32_s1(),
            "S0" => self.sb.u32_big_s0(),
            "S1" => self.sb.u32_big_s1(),
            _ => unreachable!(),
        }
        self.rename_top(out_name);
    }

    fn emit_ch(&mut self, e: &str, f: &str, g: &str, out_name: &str, swan_opt: bool) {
        if let (Some(ev), Some(fv), Some(gv)) = (self.is_const(e), self.is_const(f), self.is_const(g)) {
            self.set_const(out_name, ch(ev, fv, gv));
            return;
        }
        if swan_opt {
            if let (Some(fv), Some(gv)) = (self.is_const(f), self.is_const(g)) {
                self.pick(e);
                self.sb.u32_ch_const2(fv, gv);
                self.rename_top(out_name);
                return;
            }
            if let Some(gv) = self.is_const(g) {
                self.pick(e);
                self.pick(f);
                self.sb.u32_ch_const1(gv);
                self.pop_tmp();
                self.rename_top(out_name);
                return;
            }
        }
        self.pick(e);
        self.pick(f);
        self.pick(g);
        self.sb.u32_ch_clean();
        self.pop_tmp();
        self.pop_tmp();
        self.rename_top(out_name);
    }

    fn emit_maj(&mut self, a: &str, b: &str, c: &str, out_name: &str, swan_opt: bool) {
        if let (Some(av), Some(bv), Some(cv)) = (self.is_const(a), self.is_const(b), self.is_const(c)) {
            self.set_const(out_name, maj(av, bv, cv));
            return;
        }
        if swan_opt {
            if let (Some(bv), Some(cv)) = (self.is_const(b), self.is_const(c)) {
                self.pick(a);
                self.sb.u32_maj_const2(bv, cv);
                self.rename_top(out_name);
                return;
            }
            if let Some(cv) = self.is_const(c) {
                self.pick(a);
                self.pick(b);
                self.sb.u32_maj_const1(cv);
                self.pop_tmp();
                self.rename_top(out_name);
                return;
            }
        }
        self.pick(a);
        self.pick(b);
        self.pick(c);
        self.sb.u32_maj_clean();
        self.pop_tmp();
        self.pop_tmp();
        self.rename_top(out_name);
    }
}

/// Compile a full SHA-256 compression (`tag` = "b1", "b2", "out") on `StackEnv` with automatic
/// dead-slot garbage collection so peak stack stays tiny (`<< 1000` BIP-342 limit!).
fn emit_compress_tapscript(
    env: &mut StackEnv,
    tag: &str,
    iv_names: &[String; 8],
    w_names: &[String; 16],
    swan_opt: bool,
    seam_c_e0: bool,
    pow96_tail: bool,
) -> Vec<String> {
    // Schedule window `w[0..63]` (drop `w[t-16]` right after computing `w[t]`!)
    let mut w_cur: Vec<String> = w_names.to_vec();
    let w_end = if pow96_tail { 63 } else { 64 };

    // Copy initial state into `a..h`
    let mut st: [String; 8] = core::array::from_fn(|i| format!("{tag}_s0_{i}"));
    for i in 0..8 {
        if let Some(c) = env.is_const(&iv_names[i]) {
            env.set_const(&st[i], c);
        } else {
            env.pick(&iv_names[i]);
            env.rename_top(&st[i]);
        }
    }

    let r_end = if pow96_tail { 63 } else { 64 };
    for t in 0..r_end {
        // Compute W[t] on the fly for t >= 16 and drop expired W[t-16] immediately!
        let wt_name = if t < 16 {
            w_cur[t].clone()
        } else {
            let wn = format!("{tag}_w{t}");
            let s0n = format!("{tag}_ws0_{t}");
            let s1n = format!("{tag}_ws1_{t}");
            env.emit_sigma(&w_cur[t - 15], "s0", &s0n);
            env.emit_sigma(&w_cur[t - 2], "s1", &s1n);
            let mut terms = vec![w_cur[t - 16].clone(), s0n.clone(), w_cur[t - 7].clone(), s1n.clone()];
            let mut c_add = 0u32;
            // Triple Seam Collapse on Outer W_out[16]: W_out[0] = e_out[1] - C_E0!
            if swan_opt && tag == "out" && t == 16 {
                terms[0] = "out_e1_seam".to_string();
                c_add = 0u32.wrapping_sub(C_E0);
            }
            env.emit_add_list(&terms, c_add, &wn, swan_opt);
            env.drop_slot(&s0n);
            env.drop_slot(&s1n);
            if !(tag == "out" && t == 16 && swan_opt) {
                env.drop_slot(&w_cur[t - 16]);
            }
            w_cur.push(wn.clone());
            wn
        };

        // Outer Round 0 ALREADY collapsed into `out_e1_seam` when `swan_opt && tag == "out"`!
        if swan_opt && tag == "out" && t == 0 {
            // `a_out[1] = e_out[1] + (C_A0 - C_E0)`
            let a1 = format!("{tag}_a1");
            env.emit_add_list(&["out_e1_seam".to_string()], C_A0_MINUS_E0, &a1, true);
            let e1 = format!("{tag}_e1");
            env.pick("out_e1_seam");
            env.rename_top(&e1);
            // Drop old h, d (constants anyway)
            env.drop_slot(&st[7]);
            st = [a1, st[0].clone(), st[1].clone(), st[2].clone(), e1, st[4].clone(), st[5].clone(), st[6].clone()];
            continue;
        }

        // Compute T1 = h + S1(e) + Ch(e, f, g) + K[t] + W[t]
        let s1n = format!("{tag}_bs1_{t}");
        let chn = format!("{tag}_ch_{t}");
        let t1n = format!("{tag}_t1_{t}");
        env.emit_sigma(&st[4], "S1", &s1n);
        env.emit_ch(&st[4], &st[5], &st[6], &chn, swan_opt);

        let is_seam_r63 = swan_opt && seam_c_e0 && t == 63;
        let is_pow96_pruned = pow96_tail && t >= 59;

        if is_seam_r63 {
            // Triple Seam Collapse (`btc_seam_triple_collapse`):
            //   - `H_in[4] = mid4 + d + T1[63]` (deletes DM add for H_in[4])
            //   - `out_e1_seam = mid0 + C_E0 + T1[63] + T2[63]` (deletes a64, H_in[0], Outer R0!)
            env.emit_add_list(&[st[7].clone(), s1n.clone(), chn.clone(), wt_name.clone()], K[t], &t1n, true);
            env.drop_slot(&s1n);
            env.drop_slot(&chn);

            let s0n = format!("{tag}_bs0_{t}");
            let majn = format!("{tag}_maj_{t}");
            env.emit_sigma(&st[0], "S0", &s0n);
            env.emit_maj(&st[0], &st[1], &st[2], &majn, true);

            let hin4 = format!("{tag}_h4");
            env.emit_add_list(&[iv_names[4].clone(), st[3].clone(), t1n.clone()], 0, &hin4, true);
            env.emit_add_list(
                &[iv_names[0].clone(), t1n.clone(), s0n.clone(), majn.clone()],
                C_E0,
                "out_e1_seam",
                true,
            );
            env.drop_slot(&s0n);
            env.drop_slot(&majn);
            env.drop_slot(&t1n);
            env.drop_slot(&st[7]);
            env.drop_slot(&st[3]);

            // Produce remaining H_in[1,2,3,5,6,7] and drop remaining live schedule/state slots!
            let hin1 = format!("{tag}_h1"); env.emit_add_list(&[iv_names[1].clone(), st[0].clone()], 0, &hin1, true);
            let hin2 = format!("{tag}_h2"); env.emit_add_list(&[iv_names[2].clone(), st[1].clone()], 0, &hin2, true);
            let hin3 = format!("{tag}_h3"); env.emit_add_list(&[iv_names[3].clone(), st[2].clone()], 0, &hin3, true);
            let hin5 = format!("{tag}_h5"); env.emit_add_list(&[iv_names[5].clone(), st[4].clone()], 0, &hin5, true);
            let hin6 = format!("{tag}_h6"); env.emit_add_list(&[iv_names[6].clone(), st[5].clone()], 0, &hin6, true);
            let hin7 = format!("{tag}_h7"); env.emit_add_list(&[iv_names[7].clone(), st[6].clone()], 0, &hin7, true);
            for idx in [0, 1, 2, 4, 5, 6] { env.drop_slot(&st[idx]); }
            for k in (w_end - 16)..w_end { env.drop_slot(&w_cur[k]); }
            return vec!["out_e1_seam".into(), hin1, hin2, hin3, hin4, hin5, hin6, hin7];
        }

        env.emit_add_list(&[st[7].clone(), s1n.clone(), chn.clone(), wt_name.clone()], K[t], &t1n, swan_opt);
        env.drop_slot(&s1n);
        env.drop_slot(&chn);

        let e_new = format!("{tag}_e_{t}");
        env.emit_add_list(&[st[3].clone(), t1n.clone()], 0, &e_new, swan_opt);

        let a_new = if is_pow96_pruned {
            // `btc_96bit_tail_indep`: T2[59..62] (`S0`, `Maj`, `a_new`) COMPLETELY DELETED!
            let dummy = format!("{tag}_a_dead_{t}");
            env.set_const(&dummy, 0);
            dummy
        } else {
            let s0n = format!("{tag}_bs0_{t}");
            let majn = format!("{tag}_maj_{t}");
            let an = format!("{tag}_a_{t}");
            env.emit_sigma(&st[0], "S0", &s0n);
            env.emit_maj(&st[0], &st[1], &st[2], &majn, swan_opt);
            env.emit_add_list(&[t1n.clone(), s0n.clone(), majn.clone()], 0, &an, swan_opt);
            env.drop_slot(&s0n);
            env.drop_slot(&majn);
            an
        };
        env.drop_slot(&t1n);
        env.drop_slot(&st[7]);
        env.drop_slot(&st[3]);
        st = [a_new, st[0].clone(), st[1].clone(), st[2].clone(), e_new, st[4].clone(), st[5].clone(), st[6].clone()];
    }

    // Drop remaining schedule window `w[w_end-16 .. w_end-1]`
    for k in (w_end - 16)..w_end {
        if !(tag == "out" && k == 0 && swan_opt) {
            env.drop_slot(&w_cur[k]);
        }
    }

    if pow96_tail {
        // After t=62: st[4]=e63, st[5]=e62, st[6]=e61!
        // `btc_96bit_target_zero_equiv`: H_out[7]==0 <=> e61 == -IV7, H_out[6]==0 <=> e62 == -IV6!
        let h5 = format!("{tag}_h5");
        env.emit_add_list(&[iv_names[5].clone(), st[4].clone()], 0, &h5, swan_opt);
        let e62 = st[5].clone();
        let e61 = st[6].clone();
        for idx in [0, 1, 2, 3, 4, 7] { env.drop_slot(&st[idx]); }
        return vec![h5, e62, e61];
    }

    let mut out_h = Vec::with_capacity(8);
    for i in 0..8 {
        let hn = format!("{tag}_h{i}");
        env.emit_add_list(&[iv_names[i].clone(), st[i].clone()], 0, &hn, swan_opt);
        env.drop_slot(&st[i]);
        out_h.push(hn);
    }
    out_h
}

pub struct Bitvm2Metrics {
    pub label: &'static str,
    pub script_bytes: usize,
    pub opcode_count: usize,
    pub peak_stack: usize,
    pub verified: bool,
}

/// Compile & EXECUTE real Bitcoin Tapscript for a given mode on `hdr`, verifying bit-exact output!
pub fn compile_and_exec_bitvm2(
    label: &'static str,
    hdr: &[u8; 80],
    include_b1: bool,
    swan_opt: bool,
    pow96_tail: bool,
) -> Bitvm2Metrics {
    let (b1_u, b2_u) = sha256_ref::header80_to_blocks(hdr);
    let expected = sha256_ref::sha256d_header80(hdr);
    let mut env = StackEnv::new();

    // IV setup
    let iv_b1: [String; 8] = core::array::from_fn(|i| format!("iv1_{i}"));
    for i in 0..8 {
        if swan_opt {
            env.set_const(&iv_b1[i], IV[i]);
        } else {
            env.push_input(&iv_b1[i], IV[i]);
        }
    }

    let mid_names: [String; 8] = if include_b1 {
        let b1_names: [String; 16] = core::array::from_fn(|i| format!("b1_{i}"));
        for i in 0..16 {
            env.push_input(&b1_names[i], b1_u[i]);
        }
        let m = emit_compress_tapscript(&mut env, "b1", &iv_b1, &b1_names, swan_opt, false, false);
        for i in 0..8 { env.drop_slot(&iv_b1[i]); }
        m.try_into().unwrap()
    } else {
        let mid_u = sha256_ref::compress(IV, b1_u);
        for i in 0..8 { env.drop_slot(&iv_b1[i]); }
        core::array::from_fn(|i| {
            let nm = format!("mid_{i}");
            env.push_input(&nm, mid_u[i]);
            nm
        })
    };

    // Block 2 inputs
    let b2_names: [String; 16] = core::array::from_fn(|i| format!("b2_{i}"));
    for i in 0..16 {
        if swan_opt && i >= 4 {
            env.set_const(&b2_names[i], b2_u[i]);
        } else {
            env.push_input(&b2_names[i], b2_u[i]);
        }
    }
    let hin = emit_compress_tapscript(&mut env, "b2", &mid_names, &b2_names, swan_opt, swan_opt, false);
    for i in 0..8 { env.drop_slot(&mid_names[i]); }

    // Outer pass inputs
    let iv_out: [String; 8] = core::array::from_fn(|i| format!("iv2_{i}"));
    for i in 0..8 {
        if swan_opt {
            env.set_const(&iv_out[i], IV[i]);
        } else {
            env.push_input(&iv_out[i], IV[i]);
        }
    }
    let mut out_w: Vec<String> = Vec::with_capacity(16);
    for i in 0..8 {
        out_w.push(hin[i].clone());
    }
    for i in 8..16 {
        let nm = format!("ow_{i}");
        let val = if i == 8 { 0x8000_0000 } else if i == 15 { 256 } else { 0 };
        if swan_opt {
            env.set_const(&nm, val);
        } else {
            env.push_input(&nm, val);
        }
        out_w.push(nm);
    }
    let out_w_arr: [String; 16] = out_w.try_into().unwrap();
    let res = emit_compress_tapscript(&mut env, "out", &iv_out, &out_w_arr, swan_opt, false, pow96_tail);
    for i in 0..8 { env.drop_slot(&iv_out[i]); }
    if swan_opt {
        env.drop_slot("out_e1_seam");
    }

    // Verify outputs on-chain inside Bitcoin Script via `OP_NUMEQUALVERIFY` / `u32_le_const_verify`!
    if pow96_tail {
        // res = [h5, e62, e61]
        env.pick(&res[2]); // e61
        env.sb.u32_equalverify_const(expected[7].wrapping_sub(IV[7]));
        env.pop_tmp();
        env.pick(&res[1]); // e62
        env.sb.u32_equalverify_const(expected[6].wrapping_sub(IV[6]));
        env.pop_tmp();
        env.pick(&res[0]); // h5
        env.sb.u32_le_const_verify(expected[5]);
        env.pop_tmp();
        for s in &res { env.drop_slot(s); }
    } else {
        for i in 0..8 {
            env.pick(&res[i]);
            env.sb.u32_equalverify_const(expected[i]);
            env.pop_tmp();
        }
        for s in &res { env.drop_slot(s); }
    }
    // Leave OP_1 (clean valid Tapscript termination!)
    env.sb.op(OP_1);

    // ACTUALLY EXECUTE THE COMPILED BITCOIN TAPSCRIPT BYTECODE ON OUR BITCOIN SCRIPT VM!
    let (final_stack, peak_stack) = run_bitcoin_script_vm(&env.sb.bytes)
        .unwrap_or_else(|e| panic!("Bitcoin Script VM execution FAILED for {label}: {e}"));
    assert_eq!(final_stack, vec![1], "Dirty final stack for {label}: {final_stack:?}");

    Bitvm2Metrics {
        label,
        script_bytes: env.sb.bytes.len(),
        opcode_count: env.sb.opcodes,
        peak_stack,
        verified: true,
    }
}
