import Legendre

/-! Identification with the classical shifted Legendre polynomial (binomial formula). -/
namespace Sharp
open Finset

theorem moment_factorials (n k : ℕ) (h : n ≤ k) :
    legMoment n k * (k-n).factorial * (k+n+1).factorial =
      (-1:ℝ)^n * (k.factorial:ℝ)^2 := by
  induction n with
  | zero =>
    simp only [legMoment, legCoeff, sum_range_one, Nat.cast_zero, Nat.sub_zero,
      Nat.add_zero, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_zero]
    field_simp
    ring
  | succ n ih =>
    specialize ih (by omega)
    have e := legMoment_step n k (Or.inl (by positivity))
    have f : ((k-n).factorial:ℝ) =
        ((k:ℝ)-n) * (k-(n+1)).factorial := by
      rw [show (k-n).factorial = (k-n)* (k-(n+1)).factorial by
        simpa only [show k-(n+1)+1 = k-n by omega] using Nat.factorial_succ (k-(n+1))]
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    have g : ((k+n.succ+1).factorial:ℝ) =
        ((k:ℝ)+n+2) * (k+n+1).factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      congr 1
      push_cast
      ring
    rw [g, pow_succ]
    rw [f] at ih
    linear_combination
      (((k-(n+1)).factorial:ℝ) * (k+n+1).factorial) * e - ih

theorem legCoeff_top (n : ℕ) :
    legCoeff n n * (n.factorial:ℝ)^2 =
      (-1:ℝ)^n * (n+n).factorial := by
  have hn := legMoment_norm n
  have h := moment_factorials n n (le_refl _)
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at h
  have h1 : (2*(n:ℝ)+1) ≠ 0 := by positivity
  calc
    _ = (-1:ℝ)^n * (legCoeff n n * ((-1:ℝ)^n * (n.factorial:ℝ)^2)) := by
      rw [mul_left_comm, ←mul_assoc ((-1:ℝ)^n), ←mul_pow, neg_mul_neg, one_mul, one_pow,
        one_mul]
    _ = _ := by
      rw [←h, ←mul_assoc (legCoeff n n), hn, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      field_simp
      ring

theorem legCoeff_factorials (n j : ℕ) (hj : j ≤ n) :
    legCoeff n j * (j.factorial:ℝ)^2 * (n-j).factorial =
      (-1:ℝ)^j * (n+j).factorial := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [legCoeff]
  | succ n ih =>
    rcases eq_or_ne j (n+1) with he|he
    · rw [he]
      simpa using legCoeff_top (n+1)
    have h1 : j ≤ n := by omega
    specialize ih h1
    have h2 : (n:ℝ)-j+1 ≠ 0 := by
      have : (j:ℝ) ≤ n := by exact_mod_cast h1
      linarith
    rw [legCoeff, if_neg he, show n.succ-j = n-j+1 by omega,
      show n.succ+j=n+j+1 by omega, Nat.factorial_succ, Nat.factorial_succ (n+j),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_sub h1]
    push_cast
    field_simp
    linear_combination (((n:ℝ)+j+1)*(n-j+1 : ℝ))*ih

theorem legCoeff_binomial (n j : ℕ) (hj : j ≤ n) :
    legCoeff n j = (-1:ℝ)^j * n.choose j * (n+j).choose j := by
  have h : ((n.choose j:ℝ) * j.factorial * (n-j).factorial) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h' : (((n+j).choose j:ℝ) * j.factorial * n.factorial) = (n+j).factorial := by
    exact_mod_cast (show (n+j).choose j * j.factorial * n.factorial = (n+j).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (show j ≤ n+j by omega))
  have hp : (0:ℝ) < (j.factorial:ℝ)^2 * (n-j).factorial := by
    have : 0 < j.factorial := Nat.factorial_pos _
    have : 0 < (n-j).factorial := Nat.factorial_pos _
    positivity
  apply mul_right_cancel₀ hp.ne'
  rw [← mul_assoc, legCoeff_factorials n j hj, ← h', ← h]
  ring

theorem L_binomial (n : ℕ) (x : ℝ) :
    L n x = ∑ j ∈ range (n+1), (-1:ℝ)^j * n.choose j * (n+j).choose j * x^j := by
  refine sum_congr rfl ?_
  intro j hj
  rw [legCoeff_binomial n j (by exact Nat.lt_succ_iff.mp (mem_range.mp hj))]

end Sharp
#print axioms Sharp.L_binomial
