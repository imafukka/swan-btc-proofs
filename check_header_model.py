"""Check the paper's word recurrences on 80-byte Bitcoin headers with Python 3.9+."""
import hashlib
import random
import struct

K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]
IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
M = 0xFFFFFFFF


def rotate(word, count):
    return ((word >> count) | (word << (32 - count))) & M


def compress(state, block):
    words = list(struct.unpack(">16I", block))
    for t in range(16, 64):
        x, y = words[t - 15], words[t - 2]
        low = rotate(x, 7) ^ rotate(x, 18) ^ (x >> 3)
        high = rotate(y, 17) ^ rotate(y, 19) ^ (y >> 10)
        words.append((words[t - 16] + low + words[t - 7] + high) & M)

    # Keep the entire histories to make the indices in the paper explicit.
    a = {-i: state[i] for i in range(4)}
    e = {-i: state[4 + i] for i in range(4)}
    for t in range(66):
        if t < 64:
            x, y, z = e[t], e[t - 1], e[t - 2]
            sigma = rotate(x, 6) ^ rotate(x, 11) ^ rotate(x, 25)
            choice = (x & y) ^ (~x & z)
            q = a[t - 3] + e[t - 3] + words[t] + K[t]
            e[t + 1] = (q + sigma + choice) & M
        if t >= 2:
            x, y, z = a[t - 2], a[t - 3], a[t - 4]
            sigma = rotate(x, 2) ^ rotate(x, 13) ^ rotate(x, 22)
            majority = (x & y) ^ (x & z) ^ (y & z)
            r = e[t - 1] - a[t - 5]
            a[t - 1] = (r + sigma + majority) & M

    output = [bank[t] for bank in (a, e) for t in (64, 63, 62, 61)]
    return [(v + h) & M for v, h in zip(output, state)]


def model_hash(data):
    padded = data + b"\x80" + bytes((55 - len(data)) % 64)
    padded += struct.pack(">Q", 8 * len(data))
    state = IV
    for start in range(0, len(padded), 64):
        state = compress(state, padded[start:start + 64])
    return struct.pack(">8I", *state)


def check(header):
    expected = hashlib.sha256(hashlib.sha256(header).digest()).digest()
    if model_hash(model_hash(header)) != expected:
        raise AssertionError("digest mismatch for " + header.hex())


if __name__ == "__main__":
    genesis = bytes.fromhex(
        "01000000" + "00" * 32
        + "3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a"
        + "29ab5f49ffff001d1dac2b7c"
    )
    check(genesis)
    rng = random.Random(20261208)
    for _ in range(2000):
        check(rng.randbytes(80))
    print("All 256 digest bits matched hashlib on Genesis and 2,000 seeded headers.")
