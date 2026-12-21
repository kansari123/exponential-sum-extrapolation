# The extrapolation theorem in Lean 4

[Main.lean](Main.lean#L70) gives the sharp bound at every point $-u$ with $u\ge 0$. The sum has $q$ complex exponential terms with exponents of nonnegative real part. Even if we restrict the sum to $q$ distinct real frequencies with nonzero coefficients, the best constant stays the same. Lean expresses sharpness as a least upper bound (`IsLUB`), so the result allows a sequence of frequency lists approaching the optimum.

| Result | Where to read it |
| --- | --- |
| General bound and sharpness | [`Sharp.extrapolation`](Main.lean#L70) |
| Erdélyi’s endpoint constant on $[0,1]$ | [`Sharp.erdelyi` and `Sharp.erdelyi_sharp`](Main.lean#L10) |
| Zhang’s formula on $[-1,1]$ | [`Sharp.zhang`](Main.lean#L41) and [`Sharp.zhang_exactly_q`](Main.lean#L64) |

[Audit.lean](Audit.lean#L9) spells out the two questions using exponentials, ordinary integrals and binomial coefficients. [The proof guide](PROOF.md) explains how the formal proof transfers polynomial prediction weights to exponential sums using finite quadrature and a coefficient recurrence. The paper’s uniform interval corollary, variance estimate and stability analysis are outside this formalization.

## Reproduce the kernel check

With [elan](https://github.com/leanprover/elan), Git and Bash installed, run these commands from this directory. The first two download dependencies for Lean and Mathlib 4.19.0.

```sh
lake update
lake exe cache get
LEAN_NUM_THREADS=1 lake env bash check.sh
```

[The script](check.sh) builds the 24 proof modules in a fresh temporary directory. It checks the axiom reports for 11 named statements, then [replays the project theorems](ReplayProject.lean) with the Lean kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean and the imported Mathlib declarations remain trusted.

The [recorded run of 17 December 2026](lean-check.txt) reports 239 theorem declarations and 277 project declarations including dependencies. It used preinstalled Lean and Mathlib on Linux. A successful run ends with

```text
All project theorems and their project dependencies replayed.
```

To check file integrity on Linux, run `sha256sum -c SHA256SUMS`. On macOS use `shasum -a 256 -c SHA256SUMS`.

## Optional numerical checks

In a Python 3.12 environment, run the following with assertions enabled.

```sh
python3 -m pip install -r tests/requirements.txt
python3 tests/exact.py
python3 tests/adversarial.py
```

[Exact arithmetic](tests/exact.py) tests the transfer inequality on 315 finite examples. [The numerical search](tests/adversarial.py) optimizes the coefficients for each frequency list. Two apparent counterexamples in double precision fall below the bound when recomputed at higher precision. The [recorded scores](tests/adversarial_results.txt) can vary across machines. Neither test enters the proof.
