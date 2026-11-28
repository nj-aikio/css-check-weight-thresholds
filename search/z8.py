"""Exact linear algebra over Z/8 (Smith normal form)."""
MOD = 8
def val(a):
    a %= MOD
    if a == 0: return 3
    v = 0
    while a % 2 == 0: a //= 2; v += 1
    return v
def inv_unit(a):
    a %= MOD
    for b in (1, 3, 5, 7):
        if (a * b) % MOD == 1: return b
    raise ValueError
def solve(A, b, n):
    """A: list of rows (lists length n) over Z8, b list. Return a solution e (list) or None."""
    A = [[x % MOD for x in r] for r in A]
    b = [x % MOD for x in b]
    m = len(A)
    cols = list(range(n))            # column permutation tracking via explicit transform Q
    Q = [[1 if i == j else 0 for j in range(n)] for i in range(n)]   # e = Q y
    t = 0
    while t < min(m, n):
        best = None
        for i in range(t, m):
            row = A[i]
            for j in range(t, n):
                if row[j]:
                    v = val(row[j])
                    if best is None or v < best[0]:
                        best = (v, i, j)
                        if v == 0: break
            if best and best[0] == 0: break
        if best is None: break
        v, i, j = best
        A[t], A[i] = A[i], A[t]; b[t], b[i] = b[i], b[t]
        if j != t:
            for r in A: r[t], r[j] = r[j], r[t]
            for r in Q: r[t], r[j] = r[j], r[t]
        p = A[t][t]
        u = inv_unit(p >> v)
        A[t] = [(x * u) % MOD for x in A[t]]; b[t] = (b[t] * u) % MOD
        piv = 1 << v
        for i2 in range(m):
            if i2 != t and A[i2][t]:
                c = A[i2][t] // piv
                A[i2] = [(x - c * y) % MOD for x, y in zip(A[i2], A[t])]
                b[i2] = (b[i2] - c * b[t]) % MOD
        # column elimination: col_j -= c * col_t  (y-change of variables)
        for j2 in range(t + 1, n):
            if A[t][j2]:
                c = A[t][j2] // piv
                for r in A: r[j2] = (r[j2] - c * r[t]) % MOD
                for r in Q: r[j2] = (r[j2] - c * r[t]) % MOD   # wrong direction fixed below
        t += 1
    # NOTE: column op col_j -= c col_t on A corresponds to A' = A C, e = C y, C = I - c E_tj.
    # Q accumulates C products: Q <- Q C, i.e. col_j(Q) -= c col_t(Q): done above. OK.
    y = [0] * n
    for i in range(m):
        if i < t:
            d = A[i][i]
            if b[i] % d: return None
            y[i] = b[i] // d
        else:
            if b[i] % MOD: return None
    e = [sum(Q[i][j] * y[j] for j in range(n)) % MOD for i in range(n)]
    return e
def check(A, b, e):
    return all((sum(x * y for x, y in zip(r, e)) - bb) % MOD == 0 for r, bb in zip(A, b))
if __name__ == '__main__':
    import random
    random.seed(1)
    for trial in range(300):
        n = random.randint(1, 8); m = random.randint(1, 10)
        e0 = [random.randrange(8) for _ in range(n)]
        A = [[random.choice([0,0,1,2,4,3,6,5,7]) for _ in range(n)] for _ in range(m)]
        b = [sum(x*y for x, y in zip(r, e0)) % 8 for r in A]
        e = solve(A, b, n)
        assert e is not None and check(A, b, e), (A, b, e)
        # random inconsistent detection vs brute force
        b2 = [random.randrange(8) for _ in range(m)]
        e2 = solve(A, b2, n)
        if n <= 4:
            import itertools
            bf = any(check(A, b2, list(c)) for c in itertools.product(range(8), repeat=n))
            assert bf == (e2 is not None and check(A, b2, e2)), (A, b2)
        if e2 is not None: assert check(A, b2, e2)
    print('z8 solver self-test ok')
