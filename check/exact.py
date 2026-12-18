"""Exact arithmetic for the small experiments. Finite elements have integer
codes in the polynomial basis (least significant digit is the constant)."""
from fractions import Fraction
from itertools import product
from math import prod


def extension(p, modulus):
    # The monic top coefficient of the modulus is implicit.
    d = len(modulus)
    q = p**d
    digits = [[i // p**j % p for j in range(d)] for i in range(q)]

    def code(v):
        return sum((c % p) * p**i for i, c in enumerate(v[:d]))

    def multiply(x, y):
        t = [0]*(2*d-1)
        for i in range(d):
            for j in range(d):
                t[i+j] += x[i]*y[j]
        for j in reversed(range(d, 2*d-1)):
            for k, c in enumerate(modulus):
                t[j-d+k] -= c*t[j]
        return code(t)

    add = [[code([i+j for i, j in zip(a, b)]) for b in digits] for a in digits]
    mul = [[multiply(a, b) for b in digits] for a in digits]
    neg = [code([-c for c in v]) for v in digits]
    inv = [None] + [line.index(1) for line in mul[1:]]
    # Every nonzero element has a multiplicative inverse (in particular
    # the chosen polynomial really is irreducible).
    assert len(inv) == q

    def val(v):
        return v.c if isinstance(v, E) else int(v) % p

    class E:
        __slots__ = ('c',)

        def __init__(self, c):
            self.c = c

        def __bool__(self):
            return self.c != 0

        def __repr__(self):
            return str(self.c)

        def __eq__(self, other):
            return self.c == val(other)

        def __hash__(self):
            return hash(self.c)

        def __neg__(self):
            return el[neg[self.c]]

        def __add__(self, b):
            return el[add[self.c][val(b)]]

        __radd__ = __add__

        def __sub__(self, b):
            return el[add[self.c][neg[val(b)]]]

        def __rsub__(self, b):
            return (-self) + b

        def __mul__(self, b):
            return el[mul[self.c][val(b)]]

        __rmul__ = __mul__

        def __truediv__(self, b):
            if not val(b):
                raise ZeroDivisionError
            return el[mul[self.c][inv[val(b)]]]

        def __rtruediv__(self, b):
            if not self.c:
                raise ZeroDivisionError
            return el[mul[val(b)][inv[self.c]]]

        def __pow__(self, e):
            return prod([self]*e, start=el[1])

    el = [E(i) for i in range(q)]
    return el


def pivot(M, i, j):
    r = next((k for k in range(i, len(M)) if M[k][j]), None)
    if r is None:
        return 0
    M[i], M[r] = M[r], M[i]
    return 1 if r == i else -1


def det(A):
    if not A:
        return Fraction(1)
    M = [list(r) for r in A]
    d = M[0][0]**0
    for i in range(len(M)):
        sign = pivot(M, i, i)
        if not sign:
            return 0*d
        d *= sign * M[i][i]
        for j in range(i+1, len(M)):
            if M[j][i]:
                c = M[j][i]/M[i][i]
                for k in range(i, len(M)):
                    M[j][k] -= c*M[i][k]
    return d


def reduced(A):
    M = [list(r) for r in A]
    pivots = []
    for j in range(len(M[0])):
        i = len(pivots)
        if i == len(M):
            break
        if not pivot(M, i, j):
            continue
        pivots.append(j)
        M[i] = [a/M[i][j] for a in M[i]]
        for k in range(len(M)):
            if k != i and M[k][j]:
                M[k] = [a-M[k][j]*b for a, b in zip(M[k], M[i])]
    return M[:len(pivots)], pivots


def coords(v, rows, pivots):
    return [v[i] for i in pivots]


def inside(v, rows, pivots):
    c = coords(v, rows, pivots)
    return all(sum(a*x for a, x in zip(c, col)) == y for col, y in zip(zip(*rows), v))


def solve(A, rhs, initial):
    M, pivots = reduced([row + [v] for row, v in zip(A, rhs)])
    assert len(pivots) == len(A) and max(pivots) < len(initial)
    x = initial.copy()
    for i, line in zip(pivots, M):
        x[i] = line[-1] - sum(a*t for j, (a, t) in enumerate(zip(line, x)) if j != i and a)
    assert all(sum(a*t for a, t in zip(row, x)) == y for row, y in zip(A, rhs))
    return x


def jetdet(A, zero, one):
    """Gaussian determinant over K[u]/u^(k+1), for matrices whose leading
    principal submatrix of codimension one is a unit at u=0."""
    size = len(A[0][0])

    def times(a, b):
        return [sum((a[j]*b[i-j] for j in range(i+1)), zero) for i in range(size)]

    def divide(a, b):
        c = []
        for i in range(size):
            c.append((a[i]-sum((c[j]*b[i-j] for j in range(i)), zero))/b[0])
        return c

    d = [one] + [zero]*(size-1)
    M = [list(r) for r in A]
    for i in range(len(M)):
        if i+1 < len(M):
            r = next(k for k in range(i, len(M)) if M[k][i][0])
            if i != r:
                M[i], M[r] = M[r], M[i]
                d = [-x for x in d]
            for j in range(i+1, len(M)):
                c = divide(M[j][i], M[i][i])
                for k in range(i+1, len(M)):
                    M[j][k] = [a-b for a, b in zip(M[j][k], times(c, M[i][k]))]
        d = times(d, M[i][i])
    return d
