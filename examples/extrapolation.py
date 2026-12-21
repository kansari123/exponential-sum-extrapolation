"""Extrapolation from a unit interval. Python 3.10+, standard library only."""
import argparse
from fractions import Fraction
from math import cos, sin, sqrt


def kernel(q, u):
    """Exact squared multiplier for a rational distance u >= 0."""
    u = Fraction(u)
    if type(q) is not int or q < 1 or u < 0:
        raise ValueError("Use a positive integer q and a nonnegative distance u.")
    x = 1 + 2 * u
    previous, current = Fraction(0), Fraction(1)
    total = Fraction()
    for j in range(q):
        total += (2*j + 1) * current**2
        previous, current = current, ((2*j + 1)*x*current - j*previous)/(j+1)
    return total


def sinc(x):
    return sin(x)/x if x else 1.0


def two_waves(t, gap, u):
    """Unit-RMS example with angular frequencies ±gap/2, targeting 1+u."""
    if gap <= 0 or u < 0:
        raise ValueError("This family requires a positive gap and u >= 0.")
    a = 1 + 2*float(u)
    x = t - 0.5
    b = gap/2
    # sin(b*x) / b is x*sinc(b*x), even when b is very small.
    value = cos(b*x) + 6*a*x*sinc(b*x)
    # Compute (1 - sinc(b)) / b^2 without subtracting nearly equal numbers.
    if abs(b) < 0.05:
        d = 1/6 + b*b*(-1/120 + b*b*(1/5040 - b*b/362880))
    else:
        d = (1-sinc(b))/(b*b)
    rms_squared = (1 + sinc(b))/2 + 18*a*a*d
    return value / sqrt(rms_squared)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="?", type=int, default=2, help="number of waves")
    parser.add_argument("u", nargs="?", type=Fraction, default=Fraction(1, 2),
                        help="distance beyond the interval, e.g. 1/2")
    args = parser.parse_args()
    if args.q < 1 or args.u < 0:
        parser.error("q must be positive and u must be nonnegative")
    q, u = args.q, args.u
    k = kernel(q, u)
    print(f"{q} waves, unit RMS on [0,1], evaluation at t = {1+u}")
    print(f"Squared bound: {k}")
    print(f"Magnitude bound: {sqrt(k):.9f}")
    if q == 2:
        print("\nFrequency gap     Magnitude")
        for gap in [4, 2, 1, 0.5, 0.1, 0.01, 0.001]:
            print(f"{gap:13g}     {abs(two_waves(1+float(u), gap, u)):.9f}")
        print("At gap zero the two terms merge. The only possible magnitude is 1.")
