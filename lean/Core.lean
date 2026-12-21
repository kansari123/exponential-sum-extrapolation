import Base
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Support

namespace Sharp
open Polynomial Finset
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
def av {q : ℕ} (w : Fin q → ℝ) (A : Fin q → R) : R :=
  ∑ i, algebraMap ℂ R (w i : ℂ) * A i
def nice (z D : R) (k : ℕ) (x : R) : Prop :=
  ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ x = D * Polynomial.aeval z p

def cert {q r : ℕ} (N : ℕ) (z : R) (a : Fin q → ℂ) (A : Fin q → R)
    (T : Fin r → Fin q → ℝ) (w : Fin r → ℝ) (V : Fin r → R) : Prop :=
  (∀ l i, 0 ≤ T l i) ∧ (∀ l, ∑ i, T l i = 1) ∧
  (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
  (∀ l, av (T l) A * V l = 1) ∧
  ∀ k ≤ N, nice z (∏ i, (1-algebraMap ℂ R (a i)*z)) k (av w (fun l => V l ^ (q+k)))

def simplexRule : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra ℂ R] {N q : ℕ}, 0 < q → ∀ (z : R), z^(N+1)=0 →
    ∀ (a : Fin q → ℂ) (A : Fin q → R), (∀ i, (1-algebraMap ℂ R (a i)*z)*A i=1) →
    ∃ (r : ℕ) (T : Fin r → Fin q → ℝ) (w : Fin r → ℝ) (V : Fin r → R),
      cert N z a A T w V
end
end Sharp
