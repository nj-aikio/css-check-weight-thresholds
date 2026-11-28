import random
def deg(a): return a.bit_length() - 1
def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def pmod(a, m):
    dm = deg(m)
    while a and deg(a) >= dm: a ^= m << (deg(a) - dm)
    return a
def pdivmod(a, m):
    q = 0; dm = deg(m)
    while a and deg(a) >= dm:
        s = deg(a) - dm; q |= 1 << s; a ^= m << s
    return q, a
def pgcd(a, b):
    while b: a, b = b, pmod(a, b)
    return a
def mulmod(a, b, m): return pmod(pmul(a, b), m)
def powx2k(k, m):  # x^(2^k) mod m
    r = 2
    for _ in range(k): r = mulmod(r, r, m)
    return r
def ddf(f):
    out = []; d = 1; h = f
    while deg(h) >= 2 * d:
        g = pgcd(h, powx2k(d, h) ^ 2)
        if g != 1:
            out.append((g, d)); h = pdivmod(h, g)[0]
        d += 1
    if deg(h) > 0: out.append((h, deg(h)))
    return out
def edf(f, d, rnd):
    if deg(f) == d: return [f]
    while True:
        a = rnd.getrandbits(deg(f)) | 1
        t = a; s = a
        for _ in range(d - 1):
            s = mulmod(s, s, f); t ^= s
        g = pgcd(f, t)
        if 0 < deg(g) < deg(f):
            return edf(g, d, rnd) + edf(pdivmod(f, g)[0], d, rnd)
def factor(f, seed=1):
    rnd = random.Random(seed); out = []
    # x^n - 1 for odd n is squarefree
    for g, d in ddf(f): out += edf(g, d, rnd)
    return sorted(out)
if __name__ == '__main__':
    for n in (7, 15, 23, 29, 31, 45, 63):
        fs = factor((1 << n) | 1)
        p = 1
        for q in fs: p = pmul(p, q)
        assert p == (1 << n) | 1
        print(n, len(fs), [deg(q) for q in fs])
