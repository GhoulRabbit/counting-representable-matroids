"""Small fields, actual cofactors, exact incidence tests and truncated arcs.
Run with Python 3.11+ from any directory.  No imports outside the standard
library and exact.py.  The tiny parameters deliberately violate the theorem's
sufficient asymptotic bounds. No asymptotic estimate relies on these checks."""
import json
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
from exact import extension, det, reduced, inside, solve, jetdet


def auxiliary(E, p, t, cores):
    # For small characteristic use the prime-field digits of the knots.
    # In characteristic 0 or 101 the sums are ordinary integers in [1,5].
    z, o = E[0:2]
    if p in (2, 3):
        coords = [(p**j, k) for j in range(2) for k in range((p-1).bit_length())]
        shifts = [E[b]*2**k for b, k in coords]

        def correction(A):
            code = sum((t[i] for i in A), z).c
            return [((code // b % p) >> k) & 1 for b, k in coords]
    else:
        shifts = [o, o+o, o*4]

        def correction(A):
            return [(sum(A) >> k) & 1 for k in range(3)]

    u = []
    for h in shifts:
        x = next(x for x in E if x not in u and x-h not in u)
        u.extend([x, x-h])
    l = len(shifts)
    x, y, w, v = next((x, y, w, x+y-w) for x, y, w in product(E, repeat=3)
                      if len(set(u + [x, y, w, x+y-w])) == len(u)+4)
    u.extend([x, y, w, v])
    c = sum(u[:2*l:2], z)+x+y
    completions = {}
    for A, label in product(cores, range(2)):
        T = tuple(2*j+b for j, b in enumerate(correction(A))) + (2*l+2*label, 2*l+2*label+1)
        assert sum((t[i] for i in A), z)+sum((u[i] for i in T), z) == c
        completions[A, label] = T
    return u, completions, c


def poly(X, S):
    y = [X[0]**0]
    for i in S:
        r = [0*X[0]]*(len(y)+1)
        for j, a in enumerate(y):
            r[j] -= X[i]*a
            r[j+1] += a
        y = r
    return y


def inv_weights(X, S):
    return [-1/prod((X[i]-X[j] for j in S if i != j), start=X[0]**0)
            if i in S else 0*X[0] for i in range(len(X))]


def flatten(A):
    return [t for row in A for t in row]


def actual(field_data, M, tests, kernels, families):
    """Realize the chosen patterns by a rank-one change if possible.
    The two lists for k are the normalized left and right kernels."""
    E = field_data
    z, o = E[:2]
    s, n = len(M), len(M[0])
    successes = determinant_tests = 0
    cover = {}
    full = set(tests)

    def certify(C, D, t):
        key = (C, t)
        if key not in cover:
            T = [kernels[i][t] for i in sorted(C)]
            rows, pivots = reduced(T) if T else ([], [])
            forced = {k for k in full if inside(kernels[k][t], rows, pivots)}
            cover[key] = rows, pivots, forced
        rows, pivots, forced = cover[key]
        if forced & D:
            return None
        # Add a vector from the kernel whenever a new test vanishes.
        # Each prior test forbids at most one scalar.
        ncol = n if t else s

        def dot(k, v):
            return sum((a*b for a, b in zip(kernels[k][t], v)), z)

        def basis():
            for j in range(ncol):
                if j in pivots:
                    continue
                w = [z]*ncol
                w[j] = o
                for i, row in zip(pivots, rows):
                    w[i] = -row[j]
                yield w

        v = [z]*ncol
        seen = []
        for k in sorted(D):
            seen.append(k)
            if not dot(k, v):
                w = next(w for w in basis() if dot(k, w))
                v = next(
                    q for q in ([v[i]+a*w[i] for i in range(ncol)] for a in E[1:])
                    if all(dot(j, q) for j in seen))
        assert all(not dot(k, v) for k in C)
        return v

    for sel in families:
        targets = set(sel)
        other = full - targets
        def choose():
            for i in [3, 2, 4, 1, 5, 0]:
                for part in combinations(sel, i):
                    L = frozenset(part)
                    x = certify(L, other, 0)
                    if x is None:
                        continue
                    y = certify(frozenset(targets - L), other, 1)
                    if y is not None:
                        return x, y
            return None
        witness = choose()
        if witness is None:
            raise AssertionError('No rank-one witness')
        successes += 1
        x, y = witness
        W = [[M[i][j]+x[i]*y[j] for j in range(n)] for i in range(s)]
        for key,J in tests.items():
            v = det([[row[j] for j in J] for row in W])
            assert bool(v) == (key in other)
            determinant_tests += 1
    return successes, determinant_tests


def run(name, E, p):
    rng = Random(117)
    z, o = E[0:2]
    t = E[:4]
    m, a = 4, 2
    cores = list(combinations(range(m), a))
    u, comp, c = auxiliary(E, p, t, cores)
    b = len(u)//2
    s, n = a+b+1, m+2*b+1
    M = [[x**i for x in t]+[z]*(2*b)+[o if i == a-1 else z] for i in range(a)]
    M += [[z]*m+[x**i for x in u]+[o if i == b-1 else z] for i in range(b)]
    M.append([x**a for x in t]+[x**b for x in u]+[c])
    assert len(reduced(M)[1]) == s
    tests, raw, full, small, tags, xvec = {}, {}, {}, {}, {}, {}
    kernels = {}
    for key, T in comp.items():
        A, l = key
        J = A+tuple(m+j for j in T)+(n-1,)
        tests[key] = J
        B = [[row[i] for i in J] for row in M]
        D = det([row[:-1] for row in B[:-1]])
        assert D and not det(B)
        left = poly(t, A)[:-1]+poly(u, T)
        right = inv_weights(t, A)+inv_weights(u, T)+[o]
        assert all(not sum(x*row[j] for x, row in zip(left, B)) for j in range(s))
        assert all(not sum(x*row[j] for x, j in zip(right, range(n)) if x) for row in M)
        G = [[z]*n for _ in range(s)]
        for i in range(s):
            for j in range(s):
                G[i][J[j]] = (-1)**(i+j)*det([r[:j]+r[j+1:] for k, r in enumerate(B) if k != i])
        kernels[key] = (left,right)
        raw[key] = flatten(G)
        full[key] = [e/D for e in raw[key]]
        assert full[key] == [x*y for x in left for y in right]
        g = [G[i][j]/D for i in [0,1,s-1] for j in [0,1,2,3,n-1]]
        assert g == small.setdefault(A, g)
        tags[key] = [G[i][j]/D for i in range(2,s-1) for j in [0,1,2,3,n-1]]
        xvec[A] = [G[-1][j]/D for j in [0,1,2,3,n-1]]
    assert len(set(tuple(y) for y in tags.values())) == 12
    w = inv_weights(t, range(m))
    relation = {(i,j): w[i]*w[j]*(t[i]-t[j])**2 for i,j in cores}
    assert all(relation.values())
    assert all(not sum(relation[A]*small[A][j] for A in cores) for j in range(15))
    assert len(reduced(list(small.values()))[1]) == 5
    good, goodtags = [], []
    for F in combinations(cores, 5):
        plain = reduced([small[A] for A in F])
        assert len(plain[1]) == 5 and all(inside(small[A], *plain) for A in cores)
        assert len(reduced([xvec[A] for A in F])[1]) >= 2
        for labels in product(range(2), repeat=5):
            chosen = tuple(zip(F, labels))

            def closed(V):
                rows, piv = reduced([V[e] for e in chosen])
                assert len(rows) == 5
                return all(not inside(v, rows, piv) for key, v in V.items() if key not in chosen)

            tag_ok = closed({k: small[k[0]]+tags[k] for k in tests})
            valid = closed(full)
            if tag_ok:
                goodtags.append(chosen)
                assert valid
            if valid:
                good.append(chosen)
    assert goodtags
    # At each step the old error coefficient is cancelled by the true
    # differential, obtained above by signed minors, with no scaling.
    chosen = goodtags[len(goodtags)//2]
    A0 = [raw[key] for key in chosen]
    for _ in range(200):
        h = solve(A0, [z]*5, [rng.choice(E) for _ in range(n*s)])
        if all(sum(x*y for x, y in zip(h, v)) for k, v in raw.items() if k not in chosen):
            break
    else:
        raise AssertionError("No tangent")
    coeff = [flatten(M), h]

    def series(k):
        T = [[list(v) for v in zip(*(g[i*n:(i+1)*n] for g in coeff))] for i in range(s)]
        return jetdet([[r[j] for j in tests[k]] for r in T], z, o)

    for degree in range(2, 5):
        coeff.append([z]*(n*s))
        coeff[-1] = solve(A0, [-series(k)[degree] for k in chosen], coeff[-1])
    for k in tests:
        jet = series(k)
        assert not jet[0]
        assert jet[1] == sum(x*y for x, y in zip(h, raw[k]))
        assert (not any(jet) if k in chosen else bool(jet[1]))
    w, y = actual(E, M, tests, kernels, goodtags)
    return dict(field=name, exact_representations=w, determinant_tests=y, rank=s, columns=n, tests=len(tests), signed_cofactors=12*s*s,
                independent_families=6, assignments=192, isolated_by_tags=len(goodtags),
                isolated_in_full=len(good), jet_order=4, jet_vanishing=5, jet_simple=7)


def intersect3():
    """Four blocks of four points in P^2(Q). Two projectively distinct
    types, with and without a collinear triple, are assigned in alternation."""
    rng = Random(263141)

    def wedge(x, y):
        return tuple(x[j]*y[k]-x[k]*y[j] for j, k in ((1,2),(2,0),(0,1)))

    def normal(v):
        a = next(c for c in v if c)
        return tuple(Fraction(c, a) for c in v)

    def zero(L, x):
        return not sum(a*b for a, b in zip(L, x))

    def code(B):
        return [not any(wedge(wedge(x,y), wedge(y,z))) for x, y, z in combinations(B,3)]

    def point(x, y):
        return tuple(a+b for a,b in zip(x,y))

    blocks = []
    for j in range(4):
        x, y, z = [tuple(rng.randrange(-100000,100000) for _ in range(3)) for _ in range(3)]
        B = [x, y, z, point(x,y) if j%2 else point(point(x,y),z)]
        assert sum(code(B)) == j%2
        blocks.append(B)
    old = set(normal(x) for B in blocks for x in B)
    assert len(old) == 16
    groups = [[wedge(x,y) for x,y in product(*blocks[i:i+2])] for i in (0,2)]
    new = set()
    for i,j in product(range(16), repeat=2):
        P = normal(wedge(groups[0][i],groups[1][j]))
        assert P not in old and P not in new
        new.add(P)
        reads = [[e for e,L in enumerate(G) if zero(L,P)] for G in groups]
        assert reads == [[i],[j]]
    return dict(field='Q', original=16, distinct=len(new), incidences_tested=len(new)*32)


def main():
    if not __debug__:
        raise RuntimeError("Please run without -O")
    runs = [run("Q", list(map(Fraction, range(23))), 0)]
    for p, f in [(101,[0]),(2,[1,0,1,0,0]),(3,[1,-1,0])]:
        runs.append(run('GF(%s)'%(p**len(f)), extension(p, f), p))
    data = dict(gradient_tests=runs, projective=intersect3())
    print(json.dumps(data, indent=2))
    expected = Path(__file__).with_name("expected.json")
    if expected.is_file():
        assert data == json.loads(expected.read_text(encoding='utf8'))


if __name__ == "__main__":
    main()