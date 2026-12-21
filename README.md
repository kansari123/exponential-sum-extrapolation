# Sharp extrapolation of exponential sums

Kamran Ansari · December 2026  
[Paper (PDF)](paper/sharp-extrapolation.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean#L70) · [Two-wave example](examples/README.md)

Suppose two waves add up to a signal whose root mean square is one over the first second. How large can the signal get half a second later?

The sharp bound is **$\sqrt{13}$, about 3.606**. With suitable amplitudes, two waves with nearly equal frequencies can come arbitrarily close to that bound. If their frequencies are exactly equal, they merge into one wave and the magnitude stays at one.

I proved the exact bound for any number of waves and any distance beyond the observation interval. It is the same bound you get for polynomials of degree less than the number of waves.

## The questions Erdélyi and Zhang asked

[Tamás Erdélyi (2016)](https://arxiv.org/pdf/1602.02315#page=4) asked about the endpoint. For a sum of $q$ waves with root mean square one, his examples approached $q$ but his upper bound was $\pi q/2$. He conjectured that $q$ would suffice, possibly with a small relative error for large $q$. The sharp bound is exactly $q$ for every positive integer $q$.

[Ruizhe Zhang (2026)](https://arxiv.org/pdf/2607.10501v2#page=10) asked about points beyond the interval. He had already determined the growth rate. He also showed that bringing the frequencies together lets the sum approach the polynomial bound below. Could any other choice do better? I proved the matching upper bound on a finite interval.

## The formula

Write $f(t)=\sum_{j=1}^q c_j e^{i\lambda_j t}$ with complex coefficients and arbitrary real frequencies. Normalize it so that $\int_0^1 |f(t)|^2\,dt=1$. At distance $u\ge 0$ beyond the interval, the supremum of $|f(1+u)|$ is

$$
\sqrt{K_q(u)},\qquad
K_q(u)=\sum_{j=0}^{q-1}(2j+1)P_j(1+2u)^2,
$$

where $P_j$ is the Legendre polynomial with $P_j(1)=1$. Reflecting time gives the same answer at $-u$. On that side the bound also holds for sums of complex exponentials whose exponents have nonnegative real parts.

The proof first compares the weights needed to predict one value from samples on a grid. I show that prediction weights for polynomials of degree below $q$ can be replaced by weights for the given frequencies without increasing their Euclidean norm. [The proof outline](paper/main.tex#L246) explains how the comparison passes to an interval.

## What this tells us about prediction

Two candidate signals can agree closely over the first second and diverge afterward. If each uses at most $q$ frequencies, their difference can contain up to $2q$. If their difference has root mean square $\varepsilon$, the two predictions can be as far apart as $\varepsilon\sqrt{K_{2q}(u)}$ in the limit. If both signals use the same $q$ frequencies, replace $2q$ by $q$.

## Verification

The [Lean formalization](lean/README.md) covers Theorem 1.1, the sharp endpoint constant and Zhang’s formula. [Theorem 1.4](paper/main.tex#L208) describes how close the frequencies must be to approach equality. Its proof is analytic. The [numerical checks](examples/README.md#stability-checks) illustrate the predicted loss.

I used ChatGPT and Codex extensively in the mathematical development, formalization, literature review and writing. The paper describes their role and the scope of the formal proof.
