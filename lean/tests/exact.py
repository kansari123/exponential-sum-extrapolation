"""Test contraction on whole free-polynomial coefficient spaces.

Run with Python and SymPy. Assertions must be enabled.
For each node list alpha with |alpha_j| <= 1 and degree d, check
  ||prod(1-alpha_j*z) E[g(z sum t_j alpha_j)]||_2 <= ||(1-z)^q g(z)||_2
simultaneously for all complex polynomials g of degree <= d. The norm is
the circle L2 norm using normalized arc length, i.e. coefficient norm.
All arithmetic on the test matrices is exact in Q(i).
"""
import random, math
from sympy.polys.domains import QQ_I as C
from sympy import Rational as R

if not __debug__:
    raise RuntimeError("Use Python without -O. Assertions are required.")

random.seed(3342)
Z, O = C.zero, C.one


def cc(x):
    return C(x.x, -x.y)


def Q(a, b=0, c=1):
    return C(R(a, c), R(b, c))


def run(alp, d):
    q = len(alp)
    conv = [O] + [Z]*q
    h = [O] + [Z]*d
    for i, a in enumerate(alp):
        assert (cc(a)*a).x <= 1
        # Coefficients of prod(1-alpha_j*z) and its reciprocal, respectively.
        for k in reversed(range(i+1)):
            conv[k+1] -= a*conv[k]
        for k in range(1, d+1):
            h[k] += a*h[k-1]
    # Simplex expectation of the kth power of sum(t_j * alpha_j).
    v = [x / math.comb(k+q-1, k) for k, x in enumerate(h)]
    # Gram matrix of (1-z)^q g minus that of the averaged polynomial.
    # Each entry is an exact autocorrelation of the multiplier coefficients.
    corr = [sum((cc(conv[k])*conv[k+j] for k in range(q+1-j)), Z)
            for j in range(q+1)] + [Z]*(d+1)
    mat = []
    for i in range(d+1):
        mat.append([Q((-1)**abs(i-j)*math.comb(2*q,q+abs(i-j)))
                    - cc(v[i])*v[j]*(corr[i-j] if i >= j else cc(corr[j-i]))
                    for j in range(d+1)])
    assert all(mat[i][j] == cc(mat[j][i]) for i in range(d+1) for j in range(d+1))
    if len(set(alp)) == 1 and cc(alp[0])*alp[0] == O:
        assert all(x == Z for row in mat for x in row)
        return 'zero'
    # Successive Schur complements certify strict positive definiteness.
    for k in range(d+1):
        c = mat[k][k]
        assert c.y == 0 and c.x > 0
        for i in range(k+1, d+1):
            b = mat[i][k] / c
            for j in range(k+1, d+1):
                mat[i][j] -= b*mat[k][j]
    return 'pd'


def circ(t):
    return Q(1-t*t, 2*t, 1+t*t)


counts = {}
for q in [1, 2, 3, 4, 5, 7, 9, 12, 15]:
    for d in [0, 1, 3, 6, 10]:
        for roots in [[O]*q,
                      [circ(211)]*q,
                      [circ(10**5+j) for j in range(q)],
                      [Q((-1)**j) for j in range(q)],
                      [circ(random.randint(-9,9)) for j in range(q)],
                      [Q(j,j,2*q) for j in range(q)],
                      [Q(random.randint(-6,6),random.randint(-6,6),9) for j in range(q)]]:
            t = run(roots, d)
            counts[t] = counts.get(t, 0)+1
print(counts)
assert counts == {'zero': 105, 'pd': 210}
