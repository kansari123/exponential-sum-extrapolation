"""Check the small-spread formula against independent exponential Gram integrals.
Run with Python 3 and mpmath 1.3.0. No part of any proof uses this computation.
For each shape we use real parts h^2*r and imaginary parts h*b.
The predicted first correction is O(h^2), with remainder O(h^4).
"""
from mpmath import mp
from itertools import product
mp.dps = 200

def check(q,u,shape,h):
    Q=mp.mpf
    x = 1+2*u
    r = [Q((3*j+1)**2+1)/(3*q)**2 for j in range(q)]
    b = [(Q(j)/(q-1))**2 for j in range(q)]
    if shape=='nested':
        b = [Q(0) if j==0 else Q(1) + j*h**2 for j in range(q)]
    if shape in ('nested','imaginary'):
        r = [Q(0)]*q
    if shape=='real':
        b = [Q(0)]*q
    w = [h**2*t+mp.j*h*y for t,y in zip(r,b)]
    A = sum(v.real for v in w)
    m = sum(v.imag for v in w)/q
    S = sum((v.imag-m)**2 for v in w)
    def integ(z):
        return mp.expm1(z)/z if z else Q(1)
    G=mp.matrix([[integ(mp.conj(v)+z) for z in w] for v in w])
    y=mp.matrix([mp.exp(-u*mp.conj(v)) for v in w])
    C=(y.H*mp.lu_solve(G,y))[0]
    assert abs(C.imag)<mp.mpf('1e-60')*abs(C.real)
    P=[mp.legendre(j,x) for j in range(q+2)]
    K=sum((2*j+1)*P[j]**2 for j in range(q))
    lead=A*P[q-1]*P[q]+S/4*(P[q-2]*P[q]/(2*q-1)+P[q-1]*P[q+1]/(2*q+1))
    if u==0:
        assert mp.almosteq(lead,A+S*q/(4*q*q-1))
    gap=K-C.real
    assert gap>0 and lead>0
    return gap/lead,abs(gap-lead)
print('q,u,shape,gap_over_prediction_at_smaller_h,absolute_remainder_ratio')
for q,u,shape in product([2,3,4,6,8],[mp.mpf(t) for t in ['0','0.125','1']],['imaginary','real','mixed','nested']):
    h=mp.mpf('0.001')
    # G becomes ill-conditioned more quickly in the nested examples.
    with mp.workdps(320 if shape=='nested' else 200):
        _,e1=check(q,u,shape,h)
        ratio,e2=check(q,u,shape,h/2)
        assert abs(1-ratio)<mp.mpf('0.0001')
        assert abs(e1/e2-16)<mp.mpf('0.02')
        print(q,u,shape,mp.nstr(ratio,15),mp.nstr(e1/e2,12),sep=',')
