//! Exact FIPS 180-4 SHA-256 constants and reference implementation for cross-checking
//! R1CS witness generation and BitVM2 Bitcoin Script execution.

pub const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[inline]
pub const fn s0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}
#[inline]
pub const fn s1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}
#[inline]
pub const fn big_s0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}
#[inline]
pub const fn big_s1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}
#[inline]
pub const fn ch(e: u32, f: u32, g: u32) -> u32 {
    (e & f) ^ ((!e) & g)
}
#[inline]
pub const fn maj(a: u32, b: u32, c: u32) -> u32 {
    (a & b) ^ (a & c) ^ (b & c)
}

/// Compile-time Outer Pass Round 0/1 constants formally verified in `BitcoinPipeline.lean`.
pub const C_E0: u32 = IV[3]
    .wrapping_add(IV[7])
    .wrapping_add(big_s1(IV[4]))
    .wrapping_add(ch(IV[4], IV[5], IV[6]))
    .wrapping_add(K[0]);

pub const C_A0: u32 = big_s0(IV[0])
    .wrapping_add(maj(IV[0], IV[1], IV[2]))
    .wrapping_add(IV[7])
    .wrapping_add(big_s1(IV[4]))
    .wrapping_add(ch(IV[4], IV[5], IV[6]))
    .wrapping_add(K[0]);

pub const C_A0_MINUS_E0: u32 = C_A0.wrapping_sub(C_E0);
pub const C_OUT_R1_MAJ_C: u32 = IV[0] & IV[1];
pub const C_OUT_R1_CH_C: u32 = IV[4] & IV[5];

pub fn compress(iv: [u32; 8], block: [u32; 16]) -> [u32; 8] {
    let mut w = [0u32; 64];
    w[..16].copy_from_slice(&block);
    for t in 16..64 {
        w[t] = w[t - 16]
            .wrapping_add(s0(w[t - 15]))
            .wrapping_add(w[t - 7])
            .wrapping_add(s1(w[t - 2]));
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = iv;
    for t in 0..64 {
        let t1 = h
            .wrapping_add(big_s1(e))
            .wrapping_add(ch(e, f, g))
            .wrapping_add(K[t])
            .wrapping_add(w[t]);
        let t2 = big_s0(a).wrapping_add(maj(a, b, c));
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    [
        iv[0].wrapping_add(a),
        iv[1].wrapping_add(b),
        iv[2].wrapping_add(c),
        iv[3].wrapping_add(d),
        iv[4].wrapping_add(e),
        iv[5].wrapping_add(f),
        iv[6].wrapping_add(g),
        iv[7].wrapping_add(h),
    ]
}

pub fn header80_to_blocks(hdr: &[u8; 80]) -> ([u32; 16], [u32; 16]) {
    let mut b1 = [0u32; 16];
    for i in 0..16 {
        b1[i] = u32::from_be_bytes([hdr[4 * i], hdr[4 * i + 1], hdr[4 * i + 2], hdr[4 * i + 3]]);
    }
    let mut b2 = [0u32; 16];
    for i in 0..4 {
        b2[i] = u32::from_be_bytes([
            hdr[64 + 4 * i],
            hdr[64 + 4 * i + 1],
            hdr[64 + 4 * i + 2],
            hdr[64 + 4 * i + 3],
        ]);
    }
    b2[4] = 0x8000_0000;
    b2[15] = 640;
    (b1, b2)
}

pub fn sha256d_header80(hdr: &[u8; 80]) -> [u32; 8] {
    let (b1, b2) = header80_to_blocks(hdr);
    let mid = compress(IV, b1);
    let h_in = compress(mid, b2);
    let mut out_blk = [0u32; 16];
    out_blk[..8].copy_from_slice(&h_in);
    out_blk[8] = 0x8000_0000;
    out_blk[15] = 256;
    compress(IV, out_blk)
}

/// Real Bitcoin Genesis Block #0 80-byte header (2009-01-03, nonce = 0x1dac2b7c).
pub fn genesis_header80() -> [u8; 80] {
    let hex = concat!(
        "01000000",
        "0000000000000000000000000000000000000000000000000000000000000000",
        "3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a",
        "29ab5f49",
        "ffff001d",
        "1dac2b7c"
    );
    let mut out = [0u8; 80];
    for i in 0..80 {
        out[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

/// Real Bitcoin Block #170 80-byte header (first Bitcoin tx: Satoshi -> Hal Finney, 2009-01-12).
pub fn block170_header80() -> [u8; 80] {
    // Version 1, prev_hash (LE), merkle_root (LE), time=0x496b6d49, bits=0x1d00ffff, nonce=0x709e3e28
    let hex = concat!(
        "01000000",
        "55bd840a78798ad0da853f68974f3d183e2bd1db6a842c1feecf222a00000000",
        "ff104ccb05421ab93e63f8c3ce5c2c2e9dbb37de2764b3a3175c8166562cac7d",
        "51b96a49",
        "ffff001d",
        "283e9e70"
    );
    let mut out = [0u8; 80];
    for i in 0..80 {
        out[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}
