"""Check the theorem's formula and the example using independent calculations."""
import unittest
from fractions import Fraction as F
from math import sqrt
from extrapolation import kernel, two_waves


def polynomial_bound(q, u):
    # The Gram matrix of 1, t, ..., t^(q-1) on [0,1] is the Hilbert matrix.
    # Solve G c = v by exact elimination, then evaluate v^T c at t=1+u.
    v = [(1+u)**j for j in range(q)]
    rows = [[F(1, i+j+1) for j in range(q)] + [v[i]] for i in range(q)]
    for i in range(q):
        rows[i] = [r / rows[i][i] for r in rows[i]]
        for j in range(q):
            if j != i:
                rows[j] = [s - rows[j][i]*r for s, r in zip(rows[j], rows[i])]
    return sum(a*r[-1] for a, r in zip(v, rows))


class ExtrapolationTest(unittest.TestCase):
    def test_endpoint(self):
        for q in range(1, 25):
            self.assertEqual(kernel(q, 0), q*q)

    def test_exact_polynomial_match(self):
        for q in range(1, 9):
            for u in (F(0), F(1, 10), F(1, 2), F(1), F(7, 3)):
                self.assertEqual(kernel(q, u), polynomial_bound(q, u))

    def test_readme(self):
        self.assertEqual(kernel(2, F(1, 2)), 13)
        self.assertEqual(kernel(2, 1), 28)

    def test_distinct_waves(self):
        # Check RMS by midpoint integration with no symbolic antiderivative.
        for u in (0, 0.5, 1):
            for gap in (4, 1, 0.5, 0.01, 1e-6):
                n = 12000
                energy = sum(two_waves((i+0.5)/n, gap, u)**2 for i in range(n))/n
                self.assertAlmostEqual(energy, 1, places=7)
                self.assertLessEqual(abs(two_waves(1+u, gap, u)), sqrt(kernel(2, u))+1e-12)
            self.assertAlmostEqual(two_waves(1+u, 1e-6, u), sqrt(kernel(2, u)), places=10)

    def test_domain(self):
        for q,u in ((0, 0), (2, -1), (1.5, 0)):
            with self.assertRaises(ValueError):
                kernel(q, u)
        with self.assertRaises(ValueError):
            two_waves(1, 0, 0)


if __name__ == "__main__":
    unittest.main()
