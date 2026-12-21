"""Stress tests for the two continuous inequalities; no Lean dependencies.

In both families the test ratio is the square of the exact fixed-spectrum
evaluation norm divided by the proposed sharp squared bound. Coefficients are
optimized (least squares); frequencies and exponents vary. E is [0,1] at
the left endpoint. Z is [-1,1] at x>=1. Arithmetic is numerical, not interval.
Run python adversarial.py; do not disable assertions.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import mpmath
from mpmath import mp
import scipy
from scipy.optimize import differential_evolution
from scipy.special import roots_legendre,eval_legendre

def exactish(kind,params,x,prec):
    # Exponential columns exp(lambda*t-Re lambda) for E, exp(i*w*t) for Z.
    # The real scaling leaves the span and the evaluation norm invariant.
    with mp.workdps(prec):
        lam=[mp.mpc(a,b) for a,b in params]
        x=mp.mpf(x)
        q=len(lam)
        if kind=='E':
            def gram(a,b):
                s=mp.conj(a)+b
                return mp.exp(-s.real)*mp.expm1(s)/s if s else mp.mpf(1)
            v=mp.matrix([mp.exp(-a.real) for a in lam])
            bound=mp.mpf(q*q)
        else:
            def gram(a,b):
                return 2*mp.sinc(a.imag-b.imag)
            v=mp.matrix([mp.exp(-a*x) for a in lam])
            bound=sum((2*k+1)*mp.legendre(k,x)**2 for k in range(q))/2
        G=mp.matrix([[gram(a,b) for b in lam] for a in lam])
        # Independent direct closed forms for the two domains.
        c=mp.lu_solve(G,v)
        val=(v.H*c)[0]/bound
        assert abs(val.imag)<mp.mpf('1e-40') and val.real>=0
        return +val.real

checked=0
def check(kind,params,x,P=85):
    global checked
    a=exactish(kind,params,x,P)
    b=exactish(kind,params,x,P+45)
    with mp.workdps(P+45):
        assert abs(a-b)<mp.mpf('1e-37')*max(abs(b),1), (kind,params,x,a,b)
        assert b<=1+mp.mpf('1e-37'), (kind,params,x,b)
    checked+=1
    return b

def de(kind,q,x,seed):
    # Direct Gauss-Legendre sampling and thin QR, without forming normal
    # equations. Resolve each maximizing candidate by analytic Gram integrals.
    if kind=='E':
        bounds=[(.5,5.5)]*(q-1)+[(.1,20.)]+[(0.,20.)]*(q-1)
    else:
        bounds=[(.5,5.5)]*(q-1)
    def decode(u):
        w=np.r_[0.,np.cumsum(u[:q-1])]
        a=u[q-1:] if kind=='E' else np.zeros(q)
        return a,w
    def factory(order):
        t,wt=roots_legendre(order)
        if kind=='E':
            t=(t+1)/2; wt=wt/2
            norm=q
        else:
            norm=np.sqrt(sum((2*k+1)*eval_legendre(k,x)**2 for k in range(q))/2.)
        def score(u):
            a,w=decode(u)
            z=a+1j*w
            A=np.sqrt(wt[:,None])*np.exp(t[:,None]*z-a)
            R=np.linalg.qr(A,mode='r')
            v=np.exp(x*z-a).conj()
            d=np.linalg.solve(R.T.conj(),v)
            return -np.vdot(d,d).real/norm**2
        return score
    res=differential_evolution(factory(96),bounds,seed=seed,maxiter=45,popsize=7,
                              polish=True,tol=1e-8)
    a,w=decode(res.x)
    best=float(check(kind,list(zip(a,w)),x))
    return res.nfev,-res.fun,-factory(160)(res.x),best

def false_hits():
    print('Ill-conditioned double precision examples (machine-dependent)')
    for kind,q,h in [('E',4,.017782794100389337),('Z',5,.035481338923357676)]:
        w=h*np.arange(q)
        if kind=='E':
            x=0.
            s=1j*(w[None,:]-w[:,None])
            G=np.expm1(s)/np.where(s==0,1,s)+np.eye(q)
            v=np.ones(q)
            bound=q*q
        else:
            x=1.
            G=2*np.sinc((w[None,:]-w[:,None])/np.pi)
            v=np.exp(-1j*w)
            bound=q*q/2
        try:
            raw=np.vdot(v,np.linalg.solve(G,v)).real/bound
        except np.linalg.LinAlgError:
            raw=float('nan')
        corrected=check(kind,[(0.,f) for f in w],x,100)
        print('%s q=%d spacing=%.17g cond=%.4g double=%.8f resolved=%s'%
              (kind,q,h,np.linalg.cond(G),raw,mp.nstr(corrected,25)))

def stress():
    print('Clustered, split-cluster, large, and random fixed spectra')
    rng=np.random.default_rng(39124)
    counter={'E':0,'Z':0}
    for q in [2,3,5,8,11]:
        samples=[]
        for lg in [1,5,12]:
            h=10.**(-lg)
            samples.append(([(0,j*h) for j in range(q)],95+(lg+3)*(q-1)*2))
            samples.append(([(j*h*h,j*h if j<q//2 else 37+j*h)
                             for j in range(q)],95+(lg+3)*(q-1)*2))
        samples.append(([(100000.*j,(-1)**j*1.e12*(1+j)) for j in range(q)],110))
        samples.append(([(100000.+j*0.0001,1e8+j*0.0001) for j in range(q)],
                        120+24*(q-1)))
        for _ in range(16):
            samples.append((list(zip(10**rng.uniform(-14,4,q),rng.uniform(-90,90,q))),120))
        for i,(l,P) in enumerate(samples):
            e=check('E',l,0,P)
            counter['E']+=1
            for x in ['1','1.000000000000000001','1.2','3','1000000']:
                z=check('Z',[(0,b) for a,b in l],x,P)
                counter['Z']+=1
                if q==11 and i==4 and x=='1.2':
                    with mp.workdps(P):
                        print('q=11 h=1e-12 deficits from 1 E=%s Z(x=1.2)=%s'%(
                            mp.nstr(1-e,14),mp.nstr(1-z,14)))
    print('Fixed-spectrum checks',counter)
def main():
    print('NumPy',np.__version__,'SciPy',scipy.__version__,'mpmath',mpmath.__version__)
    print('All valid ratios should be <=1. Independent numerical tests only.')
    false_hits()
    print('Differential evolution at gap >=0.5 (one E real part >=0.1)')
    print('family q x evaluations QR96 QR160 higher_precision')
    count=0
    for q in [2,4,7,9]:
        for j,(kind,x) in enumerate([('E',0.),('Z',1.),('Z',1.0001),('Z',1.2),('Z',3.)]):
            n,a,b,c=de(kind,q,x,2900+10*q+j)
            count+=n
            print('%s %d %g %d %.10g %.10g %.10g'%(kind,q,x,n,a,b,c))
    print('Search evaluations',count)
    stress()
    print('High-precision finalists and fixed spectra checked at P and P+45 digits:',checked)
    # Intentional assumption failures. Both controls must exceed the bound.
    a=exactish('E',[(-1,0)],0,80)
    # Nonimaginary exponent exp(t) at x=1 over [-1,1], q=1
    b=2*mp.exp(2)/mp.sinh(2)
    assert a>1 and b>1
    print('Invalid controls E negative real part: %.9g; Z nonreal frequency: %.9g'%(a,b))
if __name__=='__main__': main()
