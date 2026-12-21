# How the Lean proof works

[The extrapolation theorem](Main.lean#L70) controls evaluation at $-u$ for $u\ge 0$ from the ordinary squared integral on $[0,1]$. Its coefficient is

$$
K_q(u)=\sum_{j=0}^{q-1}(2j+1)P_j(1+2u)^2.
$$

The analytic proof in the article uses radial integration on the positive orthant, comparison of power series coefficients and Littlewood's subordination principle. The Lean proof carries out the transfer at finite degree using a coefficient recurrence. Both arguments use the same substitution and grid.

## 1. Transfer polynomial reproduction weights

Take $m,n\ge 1$, $1\le q\le n+1$, $N=m+n$. Suppose real $b_j$ satisfy

$$
\sum_{j=0}^n b_j j^k=(-m)^k \quad (0\le k<q).
$$

Then $p(z)=1-\sum_{j=0}^n b_j z^{m+j}$ vanishes to order at least $q$ at $1$. Indeed the moment equations reproduce the polynomials $j\mapsto\binom{m+j}{r}$ for $r<q$. Expanding at 1 gives

$$
p(z)=\sum_{k=0}^{N-q} c_k(1-z)^{q+k}.
$$

See [Division.lean](Division.lean).

For arbitrary $|\xi_i|\ge1$ put $\alpha_i=1/\xi_i$ and $D(z)=\prod_i(1-\alpha_i z)$. We will find complex $d_j$ satisfying

$$
\sum_{j=0}^n d_j\xi_i^{m+j}=1 \quad\text{for each }i,
\qquad \sum_{j=0}^n |d_j|^2\le\sum_{j=0}^n b_j^2.
$$

[`Sharp.transfer`](Bridge.lean#L15) allows repeated nodes.

## 2. Finite averaging forces the factors

Work modulo $z^{N+1}$. Put $A_i=(1-\alpha_i z)^{-1}$. For a probability vector $T$ write $V=(\sum_i T_i A_i)^{-1}$ and $\phi=1-V$. We need one probability distribution with finite support on such $T$ for which

$$
\mathbb E V^{q+k}=D(z)R_k(z),\qquad \deg R_k\le k,\qquad 0\le k\le N.
$$

The single-pole case is immediate. For the induction, let $A$ denote a mixture of the old $q$ poles and add $B=(1-\alpha z)^{-1}$. Set $U(t)=[B+t(A-B)]^{-1}$. In the truncated algebra this is a polynomial in $t$ of degree at most $N$ because the difference of the denominator from 1 is a multiple of $z$.

Mix the old vector with weight $t$ and the new pole with weight $1-t$. Use weight $q t^{q-1}\,dt$ on $[0,1]$. A finite nonnegative quadrature rule is exact for every polynomial required in this step. This follows by expressing the vector of monomial integrals as a convex combination of points on the moment curve. [Quadrature.lean](Quadrature.lean) proves existence including normalization. The same rule works simultaneously for the finite list of exponents.

Let $G_k$ be the old average of $A^{-(q+k)}$ and $H_k$ the new average of $U^{q+1+k}$. Differentiating $t^q U(t)^{q+k}$ gives

$$
t^{q-1}\big[(q+k)B U^{q+k+1}-k U^{q+k}\big].
$$

The endpoint difference implies

$$
(q+k) B H_k=q G_k+k H_{k-1},
$$

with the last term absent for $k=0$. Divide by $(q+k)B$. The old product gains the factor $1-\alpha z$, and the quotient has degree at most $k$ by induction on $k$. [Beta.lean](Beta.lean), [RecStep.lean](RecStep.lean) and [Simplex.lean](Simplex.lean) prove this recurrence and the finite rule.

Consequently the average of $p(\phi)$ is divisible by $D$ with quotient of degree at most $N-q$. Since $\phi(0)=0$, its average has the form $1-\sum_{j=0}^n d_j z^{m+j}$ modulo $z^{N+1}$. Both sides have representatives of degree at most $N$. Therefore the identity is exact in the ordinary polynomial ring. This degree check is essential before evaluating at $\xi_i$. See [Assemble.lean](Assemble.lean) and [Lifting.lean](Lifting.lean).

## 3. The transfer cannot increase squared coefficient norm

For fixed $T$ initialize $r_{0,i}=0$. Given input coefficients $u_s$, let

$$
v_s=\sum_i T_i r_{s,i},\qquad r_{s+1,i}=\alpha_i(r_{s,i}+u_s-v_s).
$$

Writing $S_s=\sum_i T_i|r_{s,i}|^2$ and expanding gives

$$
S_{s+1}+|v_s|^2\le S_s+|u_s|^2.
$$

This uses $|\alpha_i|\le 1$ and the vanishing weighted mean of $r_{s,i}-v_s$. Summing proves contraction on each finite prefix. The output series is the input multiplied by $\phi$. This follows by summing the recursion as a formal series and eliminating the weighted mean. Its constant coefficient vanishes.

Apply this operation recursively by Horner’s rule to substitute $\phi$ into a polynomial. Adding the next constant coefficient is orthogonal to the output, so the squared norm of every prefix is bounded by the input coefficient norm squared. Apply this to $1-p(z)$, which starts at degree $m$. Averaging preserves the bound by convexity. [Filter.lean](Filter.lean) and [Formal.lean](Formal.lean) verify these claims without convergence assumptions on infinite boundary series.

## 4. Return to exponential sums

For $f(t)=\sum_i a_i e^{w_i t}$ with $\operatorname{Re} w_i\ge0$, put $\xi_i=e^{w_i/n}$. Transfer gives

$$
f(-m/n)=\sum_{j=0}^n d_j f(j/n).
$$

Cauchy–Schwarz bounds the square by $\sum b_j^2$ times $\sum |f(j/n)|^2$. Use the minimum-energy polynomial weights on the grid. Equivalently, finite-dimensional duality compares this ratio with the largest squared evaluation ratio for polynomials of degree below $q$. The formal duality lemma also handles a singular sampled Gram matrix.

The shifted basis $B_j(t)=\sqrt{2j+1}\,P_j(1-2t)$ is orthonormal on $[0,1]$. Its sampled Gram matrix divided by $n$ tends entrywise to the identity. The dimension is fixed, so this convergence controls every Euclidean unit vector uniformly. With $m=\lfloor un\rfloor+1$, we have $-m/n\to -u$, including $u=0$. Divide the sampled quadratic forms by $n$ and pass to the limit. This proves the upper bound with coefficient $K_q(u)$. See [Span.lean](Span.lean), [Dual.lean](Dual.lean), [Riemann.lean](Riemann.lean) and [Bridge.lean](Bridge.lean).

## 5. Establish the least constant and match the questions

At $x=-u$, the polynomial $\sum_j B_j(x) B_j(t)$ has value and squared integral both equal to $K_q(u)>0$. Replace the variable $t$ in that polynomial by

$$
\frac{e^{i\varepsilon t}-1}{i\varepsilon}.
$$

Binomial expansion gives at most $q$ frequencies. The expression extends continuously to $t$ at $\varepsilon=0$. Joint continuity gives convergence of both the value and the integral of the squared modulus. Thus no smaller constant can hold. Perturbing any coincident frequencies and vanishing amplitudes proves sharpness for exactly $q$ distinct frequencies with nonzero coefficients. See [Normalized.lean](Normalized.lean), [Collision.lean](Collision.lean) and [Distinct.lean](Distinct.lean).

At zero, $P_j(1)=1$ gives $K_q(0)=q^2$. Taking the square root gives Erdélyi’s optimal endpoint constant $q$. For Zhang, put $t=(1-x)/2$. Reversal preserves purely imaginary exponents after the affine rescaling, and the integral on $[0,1]$ is half that on $[-1,1]$. The resulting squared coefficient is $\frac12\sum_{j=0}^{q-1}(2j+1)P_j(x)^2$ for $x\ge1$. For the normalization, ordinary integral and nonzero denominator, see [Rescale.lean](Rescale.lean), [Main.lean](Main.lean) and [Audit.lean](Audit.lean).
