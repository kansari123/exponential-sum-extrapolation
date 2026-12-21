import Base
import Mathlib.Algebra.Polynomial.Derivative

/-! Exact quadrature and a polynomial form of the beta recurrence.
No topological structure on the coefficient ring is needed. -/

namespace Sharp
open Polynomial
noncomputable section

variable {R : Type} [CommRing R]

private theorem quad_derivative {r d : ℕ} (f : ℝ →+* R) (x w : Fin r → ℝ)
    (hquad : ∀ i : ℕ, i ≤ d → (∑ l, w l * x l ^ i) * ((i:ℝ)+1) = 1)
    (p : R[X]) (hdeg : p.natDegree ≤ d) :
    (∑ l, f (w l) * (derivative p).eval (f (x l))) = p.eval 1 - p.eval 0 := by
  rw [derivative_apply, eval_eq_sum (p := p) (x := 1), eval_eq_sum (p := p) (x := 0)]
  simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Polynomial.sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  cases i with
  | zero => simp
  | succ j =>
    have hj : j ≤ d := Nat.le_of_succ_le ((le_natDegree_of_mem_supp _ hi).trans hdeg)
    have hs := congrArg f (hquad j hj)
    simp only [map_mul, map_sum, map_add, map_one, map_natCast, map_pow] at hs
    simp only [Nat.succ_sub_one, Nat.cast_succ, one_pow, zero_pow (Nat.succ_ne_zero _),
      mul_zero, sub_zero, mul_one]
    calc
      _ = p.coeff (j+1) * ((∑ l, f (w l) * f (x l) ^ j) * ((j:R)+1)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by rw [hs,mul_one]

private theorem beta_inverse (a b : R) (V : R[X])
    (hV : (C b + X * C (a-b))*V=1) :
    X * derivative V = C b * V^2 - V := by
  have hd := congrArg derivative hV
  rw [derivative_mul, map_add, derivative_C, derivative_mul, derivative_X,
    derivative_C, derivative_one, mul_zero, add_zero, one_mul, zero_add] at hd
  calc
    X * derivative V = X * derivative V * ((C b + X * C (a-b))*V) -
      X * V * (C (a-b) * V + (C b + X * C (a-b)) * derivative V) := by
        rw [hV, hd]; ring
    _ = C b * V^2 - ((C b + X * C (a-b))*V)*V := by ring
    _ = _ := by rw [hV, one_mul]

private theorem beta_derivative {q k : ℕ} (hq : 0 < q) (a b : R) (V : R[X])
    (hV : (C b + X * C (a-b))*V=1) :
    derivative (X^q * V^(q+k)) =
      X^(q-1) * (C (((q:R)+k)*b) * V^(q+k+1) - C (k:R) * V^(q+k)) := by
  cases q with
  | zero => omega
  | succ j =>
    rw [derivative_mul, derivative_X_pow_succ, Nat.succ_add, derivative_pow_succ,
       Nat.succ_sub_one, Nat.succ_eq_add_one]
    calc
      _ = X^j * (C ((j:R)+1) * V^(j+k+1) +
        C (((j+k:ℕ):R)+1) * V^(j+k) * (X * derivative V)) := by ring
      _ = _ := by
        rw [beta_inverse a b V hV]
        simp only [Nat.cast_add, Nat.cast_succ, map_add, map_mul, map_one]
        ring

/-- The exact weighted finite sum satisfies the integration-by-parts
recurrence for any polynomial inverse of the affine denominator. -/
theorem beta_rec {R : Type} [CommRing R] [Algebra ℂ R] {r q k N : ℕ}
    (hq : 0 < q) (a b : R) (V : Polynomial R)
    (hV : (Polynomial.C b + Polynomial.X * Polynomial.C (a-b))*V=1)
    (hdeg : V.natDegree ≤ N) (x w : Fin r → ℝ)
    (hquad : ∀ i : ℕ, i ≤ (q+k+2)*(N+2) → (∑ l, w l * x l ^ i) * ((i:ℝ)+1) = 1) :
    ((q:R)+k) * b * (∑ l, algebraMap ℂ R ((w l * x l ^ (q-1) : ℝ) : ℂ) *
      (V.eval (algebraMap ℂ R (x l : ℂ)))^(q+k+1)) =
    (V.eval 1)^(q+k) + (k:R) * (∑ l, algebraMap ℂ R ((w l * x l ^ (q-1) : ℝ) : ℂ) *
      (V.eval (algebraMap ℂ R (x l : ℂ)))^(q+k)) := by
  let f := (algebraMap ℂ R).comp Complex.ofRealHom
  have hdegree : ((X:R[X])^q * V^(q+k)).natDegree ≤ (q+k+2)*(N+2) := by
    refine natDegree_mul_le.trans ?_
    have hm : (V^(q+k)).natDegree ≤ (q+k)*N :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdeg)
    exact (Nat.add_le_add (natDegree_X_pow_le q) hm).trans (by nlinarith)
  have h := quad_derivative f x w hquad _ hdegree
  rw [beta_derivative hq a b V hV] at h
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X, one_pow, one_mul,
    zero_pow hq.ne', zero_mul, sub_zero] at h
  change ((q:R)+k) * b * (∑ l, f (w l * x l ^ (q-1)) * (V.eval (f (x l)))^(q+k+1)) =
    (V.eval 1)^(q+k) + (k:R) * (∑ l, f (w l * x l ^ (q-1)) * (V.eval (f (x l)))^(q+k))
  rw [← h]
  simp only [map_mul, map_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

end
end Sharp
#print axioms Sharp.beta_rec
