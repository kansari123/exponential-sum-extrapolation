import Base

/-!
A sampling identity for the first q monomials forces exact cancellation
through power q−1 in the expansion about one. The resulting identity is
valid in every commutative complex algebra, including truncated series.
-/

open Finset
namespace Sharp
noncomputable section

private theorem dd_succ (s k : ℕ) :
    (s.descFactorial (k+1) : ℝ) = (s - (k:ℝ)) * (s.descFactorial k:ℝ) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  by_cases h : k ≤ s
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : s < k)]
    simp

private theorem dd_shift {q n m : ℕ} (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, k < q → (∑ j ∈ range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k)
    (k r : ℕ) (hkr : k+r < q) :
    (∑ j ∈ range (n+1), b j * (j:ℝ)^r * ((m+j).descFactorial k:ℝ)) =
    (-(m:ℝ))^r * (Nat.descFactorial 0 k : ℝ) := by
  induction k generalizing r with
  | zero => simpa using hb r (by omega)
  | succ k ih =>
    calc
      _ = (∑ j ∈ range (n+1), b j * (j:ℝ)^(r+1) * ((m+j).descFactorial k:ℝ)) +
           (m - (k:ℝ)) * (∑ j ∈ range (n+1), b j * (j:ℝ)^r * ((m+j).descFactorial k:ℝ)) := by
          rw [mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro j _
          rw [dd_succ, Nat.cast_add]
          ring
      _ = _ := by
          rw [ih (r+1) (by omega), ih r (by omega), dd_succ, Nat.cast_zero]
          ring

theorem choose_shift {q n m : ℕ} (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, k < q → (∑ j ∈ range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k)
    (k : ℕ) (hk : k < q) :
    (∑ j ∈ range (n+1), (b j:ℂ) * ((m+j).choose k:ℂ)) = (Nat.choose 0 k:ℂ) := by
  have h := dd_shift b hb k 0 (by omega)
  simp only [pow_zero, one_mul, mul_one, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  have hf : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hc : (∑ j ∈ range (n+1), b j * ((m+j).choose k:ℝ)) = (Nat.choose 0 k:ℝ) := by
    apply mul_left_cancel₀ hf
    rw [mul_sum]
    exact Eq.trans (sum_congr rfl fun j _ => mul_left_comm _ _ _) h
  exact_mod_cast hc

private theorem bin_expand (R : Type) [CommRing R] [Algebra ℂ R] (x : R)
    (J N : ℕ) (h : J ≤ N) :
    x ^ J = ∑ k ∈ range (N+1),
      algebraMap ℂ R (((-1:ℂ)^k) * (J.choose k : ℂ)) * (1-x)^k := by
  rw [← sum_subset (range_mono (show J+1 ≤ N+1 by omega)) (by
        intro k _ hk
        rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega : J < k)]
        simp)]
  calc
    x ^ J = ((-1)*(1-x)+1) ^ J := by congr 1; ring
    _ = _ := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_pow, one_pow]
      ring

theorem shifted_expansion {q n m : ℕ} (hm : 0 < m) (hqn : q ≤ n+1) (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, k < q → (∑ j ∈ Finset.range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k) :
    ∃ c : ℕ → ℂ, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : R),
      1 - (∑ j ∈ Finset.range (n+1), algebraMap ℂ R (b j : ℂ) * x^(m+j)) =
        ∑ k ∈ Finset.range (m+n-q+1), algebraMap ℂ R (c k) * (1-x)^(q+k) := by
  let C (k : ℕ) : ℂ := (-1)^k * ((Nat.choose 0 k:ℂ) -
    ∑ j ∈ range (n+1), (b j:ℂ) * ((m+j).choose k:ℂ))
  refine ⟨fun k => C (q+k), ?_⟩
  intro R _ _ x
  let A := algebraMap ℂ R
  have hx (j : ℕ) (hj : j ∈ range (n+1)) := bin_expand R x (m+j) (m+n) (by simp at hj; omega)
  have h0 := bin_expand R x 0 (m+n) (Nat.zero_le _)
  rw [pow_zero] at h0
  calc
    _ = ∑ k ∈ range (m+n+1), A (C k) * (1-x)^k := by
      conv_lhs => lhs; rw [h0]
      rw [sum_congr (s₂ := range (n+1)) (g := fun j => A (b j:ℂ) *
          (∑ k ∈ range (m+n+1), A (((-1:ℂ)^k) * ((m+j).choose k:ℂ)) * (1-x)^k))
          rfl (fun j hj => congrArg (fun y => A (b j:ℂ) * y) (hx j hj))]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := range (n+1)), ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      simp only [C, map_mul, map_sub, map_sum, mul_sub, sub_mul, mul_sum, sum_mul, A]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      have hc (k : ℕ) (hk : k ∈ range q) : A (C k) * (1-x)^k = 0 := by
        simp [C, choose_shift b hb k (mem_range.mp hk)]
      have hq := sum_eq_zero hc
      have he : m+n+1 = q + (m+n-q+1) := by omega
      rw [he, sum_range_add, hq, zero_add]
end
end Sharp
#print axioms Sharp.shifted_expansion
