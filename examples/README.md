# Two waves, half a second later

Each curve is a sum of two complex waves with angular frequencies $-h/2$ and $h/2$. All three signals have root mean square one over the shaded second. The vertical axis shows the signed value of the sum.

![Three signals with the same observed RMS. At 1.5 seconds the signals reach 1.552, 3.029 and 3.604 as the frequency gap decreases.](two-waves.svg)

The blue curve gets within 0.002 of the sharp bound. To see where the bound comes from, start with a straight line.

## Why the number is √13

Write $x=t-1/2$. On the first second, the average of $x$ is zero and the average of $x^2$ is $1/12$. A line $L(t)=a+bx$ therefore has root mean square one when

$$
|a|^2+|b|^2/12=1.
$$

At $t=1.5$, we have $x=1$. Cauchy–Schwarz gives

$$
|L(1.5)|=|a+b|\le \sqrt{|a|^2+|b|^2/12}\,\sqrt{1+12}=\sqrt{13}.
$$

The line $(1+12x)/\sqrt{13}$ reaches the bound. [Theorem 1.1](../paper/main.tex#L89) proves that two waves at any frequencies obey the same bound.

## How two waves approach the line

For $h>0$, form

$$
g_h(t)=\cos(hx/2)+\frac{24}{h}\sin(hx/2).
$$

Euler’s formula writes this as two exponentials. Divide by its root mean square on the first second. As $h$ tends to zero the cosine tends to one, the second term tends to $12x$, and the normalized signal tends to the optimal line.

At exactly zero separation, two identical frequencies give only one exponential. Its magnitude is constant. The large coefficients in the approximating family explain why taking the limit is different from setting the frequencies equal.

## Reproduce the example

Run from the repository root with Python 3.10 or newer. The example uses only the standard library. The optional arguments are the number of waves and the distance beyond the interval.

```sh
python3 examples/extrapolation.py 2 1/2
python3 examples/test_extrapolation.py
python3 examples/plot.py
```

The [calculator](extrapolation.py) uses the Legendre recurrence in exact rational arithmetic for the squared bound. The [tests](test_extrapolation.py) check it independently by solving the polynomial problem in the monomial basis. They also check the observed energy of the curves by numerical integration.

## Stability checks

[Theorem 1.4](../paper/main.tex#L208) gives the first correction to the optimal squared ratio as the exponents approach each other. The script below evaluates Gram matrices at high precision for 60 families of exponents at two separations each. The real parts scale like the square of the separation parameter, while the imaginary parts scale linearly.

```sh
python3 -m pip install mpmath==1.3.0
python3 examples/stability/stability_check.py
```

In the [recorded results](stability/stability_check.csv), the fourth column compares the measured loss with its leading term. It should be close to one. The last column compares the absolute remainders before and after halving the separation parameter. A fourth-order remainder gives a ratio close to 16.
