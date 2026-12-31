"""Exact testing LPs and an integer certificate for simultaneous coverage."""

# Standard Library
from collections import Counter
from fractions import Fraction as Rat
from functools import lru_cache
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError('Checks require assertions enabled')

Q = 10**24
GRID = 19200
HALF = GRID // 2
LOAD = 256
POLICY = (
    (16, 16, 16, 16),
    (8, 4, 16, 16),
    (8, 6, 0, 4),
    (0, 4, 0, 16),
    (10, 7, 14, 6),
    (16, 5, 8, 2),
    (14, 6, 10, 2),
    (12, 5, 16, 12),
    (4, 8, 0, 0),
)
# Preorder, '.' subdivides, digits select policies. Skip zero-area cells.
TREE = """
0.011111111111144444.01111111111111.12128881111.111111111.11118881111.11
111111188811117111.1112.1122881111.11.117.1144.1.1112.44424.1.1112.4442.
2222..1122442.2222.2222.2228.2881.111.1111.1.1111.17.113.3333.7.444444..
117.4444.7.4444.44444.4444.4444..11.117.4444.7.144444..117.1144.1444.444
4.4444...4444444.444444.4444...4444.444444.4442.44444..2222444.424.2222.
2222.222.2222..22228.222.1133..1133.3.3333333.3333...3433.444444.4444..3
333.34333.3333..4444.4446.6666.6666..4444.4444..4466.4462.6666.6222..222
2.2222.22222..4222.2222.2222.2222..2222.2226.2222.6666..2222.2222.6262.2
222.22.2222.2222..2222.222.2223.3.333333..3.333333..3.333335..5555855.35
33.5555.3333..3333888...8852.2222.5222.2222..2222222..2222.2222.22222.22
22..2222.2222.2222.2222..2.222225.6655.5555.5555..6655.2222.5555.2252..2
222.222.2223.3333..3333.38383.3838...2222222.2222.2222.2222..2222.2222.2
222.2222..5555.5555.55.22225.5555..5555.525.5553.3333.3.33333.3333..2222
.2222..22222.22222.2222..2222.2222.2222.2222...22225.2222.2222.555..2222
.222.22233.3.33333.3333..3.22223.2222.2222.3.22223.2222..22222.22222..22
22.222.22233.3333..3.222233..2222.222.222.33333.333333
"""


def cells():
    tokens = iter(''.join(TREE.split()))

    def visit(n, i, j):
        if i + j >= n:
            return
        assert n <= LOAD and LOAD % n == 0
        token = next(tokens)
        if token == '.':
            for dx, dy in product(range(2), repeat=2):
                yield from visit(2 * n, 2 * i + dx, 2 * j + dy)
        else:
            yield n, i, j, int(token)

    for i in range(16):
        for j in range(16 - i):
            yield from visit(16, i, j)
    assert next(tokens, None) is None


def up(p, q):
    return -((-p) // q)


def decay(p, q):
    """Enclose Q exp(-p/q) via a small argument and six squarings."""
    assert q > 0 and 0 <= p <= 6 * q
    lo, hi = 0, Q
    for j in range(16, 0, -1):
        d = 64 * q * j
        lo, hi = Q - up(p * hi, d), Q - p * lo // d
    for _ in range(6):
        lo, hi = lo * lo // Q, up(hi * hi, Q)
    assert 0 <= lo <= hi <= Q and hi - lo < 1000
    return lo, hi


@lru_cache(None)
def lower_log(r, a):
    """Lower bound for Q ln(r/a), by exact rational odd powers."""
    assert r >= a > 0
    if r >= 2 * a and (r, a) != (2, 1):
        return lower_log(2, 1) + lower_log(r, 2 * a)
    p, q = r - a, r + a
    return sum(2 * Q * p**k // (k * q**k) for k in range(1, 64, 2))


def integral(s, r, a):
    if r <= a:
        return 0
    z = min(lower_log(r, a), Q * s * GRID // (LOAD * r))
    assert z >= 0 and z * LOAD * r <= Q * s * GRID
    upper = decay(z, Q)[1]
    numerator = LOAD * r * (r * (Q - upper) - a * z)
    return max(0, numerator // (GRID * s * (r - a)))


@lru_cache(None)
def capacities(s, a):
    width, rem = divmod(HALF - a, 80)
    assert rem == 0 and width > 0
    pts = tuple((r, integral(s, r, a))
                for r in range(a, HALF + 1, width))
    assert len(pts) == 81 and pts[0] == (a, 0) and pts[-1][0] == HALF
    return integral(s, GRID, a), pts


def lower_k(p, q):
    return q * (Q - decay(p, q)[1]) // p


def block_bounds(s, m, policy):
    ell, v, y, w = POLICY[policy]
    assert 0 < s <= LOAD and 0 < m <= LOAD
    zlo, zhi = decay(3 * m, LOAD)
    dlow = 2 * Q - up((2 * LOAD + 3 * m) * zhi, LOAD)
    d = 2 * Q - (2 * LOAD + 3 * m) * zlo // LOAD
    assert 0 <= dlow <= d <= 2 * Q
    mu = dlow * LOAD // (3 * m)
    remain = max(0, (4 * decay(3 * s, 2 * LOAD)[0] - Q) // 3)
    phase = remain * lower_k(2 * m, LOAD) // Q
    full = ((16 - v) * phase + v * mu) // 16
    residual = ell * lower_k(3 * m, LOAD) // 16
    for index in range(1, 81):
        a = GRID // 3 + 40 * index
        worst = min(2 * residual, (GRID - 2 * a) * full // (GRID - a))
        yield 1, index, w, a, 40, full, residual, worst

    first = lower_k(3 * s, 2 * LOAD)
    factor = Q - up(ell * (Q - zlo), 16)
    for index in range(1, 81):
        a = index * 80
        g, pts = capacities(s, a)
        h = pts[-1][1]
        assert Q >= g >= h >= 0
        penalty = max(g - 2 * h, 0) * min(d, 2 * Q - d)
        envelope = (g * (2 * Q - d) - penalty) // (2 * Q)
        assert envelope >= 0
        full = ((16 - v) * first + v * envelope) // 16
        residual = factor * h // Q
        worst = (GRID - 2 * a) * full // (GRID - a)
        for (left, val), (right, _) in zip(pts, pts[1:]):
            # Floor the first term by subtracting a ceiling.
            part = full - up(right * full, GRID - right)
            part += GRID * (factor * val // Q) // (GRID - left)
            worst = min(worst, part)
        yield 0, index, y, a, 80, full, residual, worst


E_LO, E_HI = decay(2, 1)
RHO = 2 * Q * E_LO // (Q - E_LO)
RHO_UP = up(2 * Q * E_HI, Q - E_HI)
GAMMA = (Q - RHO_UP) // 2
GAMMA_UP = up(Q - RHO, 2)
DELTA_UP = up(Q - 2 * RHO, 4)


def certify(n, i, j, policy):
    _, _, y, w = POLICY[policy]
    vertices = [(i, j), (i + 1, j), (i, j + 1)]
    if i + j + 2 <= n:
        vertices.append((i + 1, j + 1))
    s, m = (i + 1) * (LOAD // n), (j + 1) * (LOAD // n)
    low_load = policy == 0
    assert low_load == (8 * (i + j + 2) <= n)
    best = (10 * Q,)
    count = 0
    for med, idx, coeff, a, width, A, B, W in block_bounds(s, m, policy):
        assert 0 <= min(A, B, W) and max(A, B, W) <= Q
        # H = 2(s+m)A + 2(sy+mw)(B-A) + (1-s-m)W.
        H = min((16 * (x + t) * A + (x * y + t * w) * (B - A)
                 + 8 * (n - x - t) * W) // (8 * n) for x, t in vertices)
        b0 = Q * coeff * (a - width) // (8 * GRID)
        b1 = up(Q * coeff * a, 8 * GRID)
        k = j if med else i
        u0 = min(b0, Q * coeff * k // (8 * n))
        u1 = min(b1, up(Q * coeff * (k + 1), 8 * n))
        assert 0 <= u0 <= u1 <= b1 <= Q
        for end in range(2):
            lo, hi = end * u0, end * u1
            left = max(0, H - up(B * hi, Q))
            f = Q + ((lo * GAMMA - b1 * GAMMA_UP) * Q
                     - lo * b1 * DELTA_UP) // (Q * Q)
            g = Q - b1 + lo * (2 * Q - b1) // (2 * Q)
            assert min(f, g) >= 0
            bound = b0 + (left * f * Q + RHO * A * g) // (Q * Q)
            count += 1
            if med and low_load:
                # The analytic inequality covers both ends, even a = 1/2.
                continue
            assert 10000 * bound >= 10001 * Q, (n, i, j, med, idx, end)
            best = min(best, (bound, med, idx, end))
    assert count == 320
    return best


def certificate():
    assert 1000 * RHO > 312 * Q and 1000 * GAMMA_UP < 344 * Q
    assert GAMMA > DELTA_UP > 0
    assert 100 * (16 * Q - 19 * decay(3, 8)[1]) > 97 * 3 * Q
    assert 97 * (656 * 21 + 624 * 8) > 2 * 100 * 1000 * 8
    boxes = list(cells())
    assert Counter(row[0] for row in boxes) == {
        16: 79, 32: 102, 64: 384, 128: 269, 256: 44
    }
    assert len(boxes) == 878
    assert sum((1 if i + j + 1 == n else 2) * (LOAD // n)**2
               for n, i, j, _ in boxes) == LOAD**2
    results = {cell: certify(*cell) for cell in boxes}
    best = min(value + cell for cell, value in results.items())
    print('Cells', len(results), 'minimum numerator and indices', best,
          'denominator', Q, flush=True)
    assert best[1:] == (0, 80, 0, 64, 25, 11, 1)
    assert best[0] == 1000129606140155770654534
    assert best[0] > Q
    return results


def first_vectors(items):
    """Enumerate both feasible continuations. Keep vectors grouped by root."""
    n = len(items)
    zero = (Rat(0),) * n

    @lru_cache(None)
    def by_root(mask, room):
        groups = {None: {zero}}
        for i, (a, p, _) in enumerate(items):
            if not mask & (1 << i) or room < a:
                continue
            rest = mask ^ (1 << i)
            on_zero = set().union(*by_root(rest, room).values())
            on_one = set().union(*by_root(rest, room - a).values())
            groups[i] = {
                tuple(Rat(1) if k == i else l + p * (r - l)
                      for k, (l, r) in enumerate(zip(left, right)))
                for left in on_zero for right in on_one
            }
        return groups

    result = by_root((1 << n) - 1, Rat(1))
    by_root.cache_clear()
    return result


def optimum(vectors, x):
    """Simplex for max x.y, y >= 0, T y <= 1. Check both LP witnesses."""
    # Removing dominated rows is exact for y >= 0.
    rows = [a for a in sorted(vectors)
            if not any(a != b and all(u <= v for u, v in zip(a, b))
                       for b in vectors)]
    n, m = len(x), len(rows)
    if any(max(a[k] for a in rows) == 0 for k in range(n)):
        return Rat(0)
    # Dictionary convention: basic = rhs - coeff * nonbasic.
    free = list(range(n))
    basic = list(range(n, n + m))
    tab = [list(a) + [Rat(1)] for a in rows]
    obj = [-t for t in x] + [Rat(0)]
    while any(t < 0 for t in obj[:-1]):
        _, j = min((free[j], j) for j in range(n) if obj[j] < 0)
        _, _, r = min((a[-1] / a[j], basic[i], i)
                      for i, a in enumerate(tab) if a[j] > 0)
        piv = tab[r][j]
        tab[r][j] = Rat(1)
        row = [t / piv for t in tab[r]]
        for line in tab + [obj]:
            if line is tab[r] or not line[j]:
                continue
            scale = line[j]
            line[j] = Rat(0)
            for k, v in enumerate(row):
                line[k] -= scale * v
        tab[r] = row
        basic[r], free[j] = free[j], basic[r]
    y = [Rat(0)] * n
    mass = [Rat(0)] * m
    for label, line in zip(basic, tab):
        if label < n:
            y[label] = line[-1]
    for label, value in zip(free, obj):
        if label >= n:
            mass[label - n] = value
    assert min(y + mass) >= 0
    assert sum(mass) == obj[-1] == sum(a * b for a, b in zip(x, y)) > 0
    assert all(sum(b * t for b, t in zip(y, a)) <= 1 for a in vectors)
    assert all(sum(t * a[i] for t, a in zip(mass, rows)) >= x[i]
               for i in range(n))
    return 1 / obj[-1]


def small_cases():
    quarter, half, one = Rat(1, 4), Rat(1, 2), Rat(1)
    triples = list(product((quarter, Rat(1, 3), half, Rat(3, 5), one),
                           (quarter, Rat(4, 5), one), (half, one)))
    stats = []
    for n in range(1, 4):
        count = 0
        least = Rat(3)
        for items in combinations_with_replacement(triples, n):
            if sum(a * p * x for a, p, x in items) > 1:
                continue
            vectors = set().union(*first_vectors(items).values())
            value = optimum(vectors, [x for _, _, x in items])
            assert value * (2 * Q) > Q - E_LO
            least = min(least, value)
            count += 1
        stats.append((count, least))
        print('n', n, 'feasible multisets', count, 'minimum', least,
              flush=True)

    assert stats == [(30, one), (417, Rat(5, 9)), (3557, Rat(5, 9))]

    items = [(one, quarter, one)] + [(quarter, one, x)
                                     for x in (one, one, half, half)]
    assert sum(a * p * x for a, p, x in items) == 1
    groups = first_vectors(items)
    x = [x for _, _, x in items]
    forced = [optimum(groups[i], x) for i in range(5)]
    mixed = optimum(set().union(*groups.values()), x)
    assert forced == [Rat(3, 4), 0, 0, 0, 0] and mixed == Rat(4, 5)
    print('Five-item forced roots', forced, 'unrestricted', mixed)


if __name__ == '__main__':
    small_cases()
    certificate()
