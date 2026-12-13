"""Arithmetic regression checks. No Lean theorem reads this output."""
from math import isqrt


def constants(r):
    q = 100 * (r + 1)
    cut = 100 * 10**6 * (q + 1)**2
    need = 1000 * r * (q + 1) + q + 5

    def cost(ell):
        return 2 * q**2 * 10**10 * (q + 1) * ell

    c = cost(cut) + cost(4 * cut) + 2 * need + 10
    p = 2 * (r + 1) * (c + 1)
    s = 4 * r + 10
    m = 4 * s * p
    return c, p, s, m, p * (4 * m)**(2 * r + 1), 2 * p * (4 * m)**(r + 1)


def check(r, x, offset, endpoint):
    c, p, s, stretch, entry, loss = constants(r)
    k = entry * x**(2 * r + 1) + offset
    n = s * k * x * endpoint
    root = isqrt(stretch * x) + 1
    dilation = k // (p * root**(4 * r + 2))
    assert dilation >= 1

    def scale(i):
        return dilation * root**i

    base, nominal, cap = map(scale, (4*r + 2, 4*r + 4, 4*r + 6))
    b = [scale(2*r + 2 + 2*i) for i in range(r+1)]
    assert p * base <= k <= 2 * p * base
    assert 2 * k <= n <= nominal
    count = (c+1) * base
    rest = k - (r+1) * count
    edges = n*(n-1)//2
    small = count * sum(b)
    assert 2 * rest >= k and 0 <= small <= edges
    quota, extra = divmod(edges-small, rest)
    assert quota + (extra > 0) <= cap and b[-1] <= cap
    assert rest * quota + extra + small == edges

    def row(individual, degree, thin, aux):
        assert 1 <= individual <= degree and cap <= individual**2
        assert nominal * cap * thin <= (degree * individual)**2
        assert cap * degree <= thin * degree * individual
        assert individual <= aux and aux**2 <= degree * individual
        assert nominal**2 * individual <= aux**4

    for i in range(r):
        row(b[i+1], base, base, scale(3*r+3+i))
        assert b[i]*nominal == base*b[i+1]
        assert b[i]*b[i+1] >= cap
    row(b[1], scale(4*r), b[0], scale(3*r+2))
    for j in (0, 1):
        a = r + 1 - j
        h = a - 2
        lower = scale(2*r+2*j)
        assert lower * nominal == base * b[j]
        assert k <= loss*lower*x**a
        t = k//x**a + 1
        u, batch = t*x**(h+1), 4*k*x
        wide = n - t - u - h*batch
        assert wide >= batch and wide*u >= k*k
        assert k*t*x <= t*(n-t) + t*(t-1)//2
        assert t*x**a <= 2*k and lower < t
    return r + 1


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    total = 0
    for r in (2, 3, 4, 5, 7, 10, 16, 32):
        for x in (1, 2, 3, 50, 1234567):
            for offset in (0, 1, x**(2*r+1)-1):
                for endpoint in (1, 2):
                    total += check(r, x, offset, endpoint)
        print(f"r={r:2d}  lengths {2*r:2d}, {2*r+1:2d}  30 tests passed")
    print(f"PASS 240 input tuples, {total} applications of the row inequalities")
    print("The script checks arithmetic only. No search over colourings.")


if __name__ == "__main__":
    main()
