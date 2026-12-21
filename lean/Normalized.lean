import Legendre

/-! A normalized shifted Legendre basis and the polynomial extremizer. -/
namespace Sharp
open Finset
noncomputable section

def basis (q : ℕ) (i : Fin q) (x : ℝ) : ℝ :=
  Real.sqrt (2*((i:ℕ):ℝ)+1) * L i x

theorem basis_cont (q : ℕ) (i : Fin q) : Continuous (basis q i) :=
  continuous_const.mul (L_cont i)

theorem basis_orth (q : ℕ) (i j : Fin q) :
    (∫ x in (0:ℝ)..1, basis q i x * basis q j x) = if i = j then 1 else 0 := by
  unfold basis
  simp_rw [mul_mul_mul_comm (Real.sqrt _) (L _ _) (Real.sqrt _) (L _ _)]
  rw [intervalIntegral.integral_const_mul, L_orth]
  by_cases h : i = j
  · subst j
    simp only [if_pos rfl, if_true, ←sq]
    rw [Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  · simp [h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

theorem basis_ex (q : ℕ) (i : Fin q) :
    ∃ a : Fin q → ℝ, ∀ x, basis q i x = ∑ j : Fin q, a j * x ^ (j:ℕ) := by
  let c := Real.sqrt (2*((i:ℕ):ℝ)+1)
  let b (k : ℕ) := if k < i.val+1 then c * legCoeff i k else 0
  refine ⟨fun j => b j, ?_⟩
  intro x
  rw [Fin.sum_univ_eq_sum_range (fun k => b k * x^k)]
  have hsub : range (i.val+1) ⊆ range q :=
    range_mono (show i.val+1 ≤ q from i.isLt)
  rw [← sum_subset hsub (by
    intro k _ hk
    simp [b, show ¬ k < i.val+1 by simpa using hk])]
  unfold basis L
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  simp [b, c, mem_range.mp hk, mul_assoc]

theorem kernel_zero (q : ℕ) :
    (∑ i : Fin q, (basis q i 0)^2) = (q:ℝ)^2 := by
  have h (i : ℕ) : Real.sqrt (2*(i:ℝ)+1) ^ 2 = 2*(i:ℝ)+1 := Real.sq_sqrt (by positivity)
  simp only [basis, L_zero, mul_one, h]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*(i:ℝ)+1)]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem basis_energy (q : ℕ) (c : Fin q → ℝ) :
    (∫ t in (0:ℝ)..1, (∑ i, c i * basis q i t)^2) = ∑ i, c i ^ 2 := by
  have h (t : ℝ) :
      (∑ i, c i * basis q i t)^2 =
      ∑ i, ∑ j, (c i * c j) * (basis q i t * basis q j t) := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [h]
  rw [intervalIntegral.integral_finset_sum (by
    intros
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intros
    exact continuous_const.mul ((basis_cont q _).mul (basis_cont q _)))]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finset_sum (by
    intros
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((basis_cont q _).mul (basis_cont q _)))]
  simp [intervalIntegral.integral_const_mul, basis_orth, mul_ite, sq]

theorem kernel_sharp {q : ℕ} (x C : ℝ)
    (h : ∀ b : Fin q → ℝ, (∑ i, b i * x ^ (i:ℕ))^2 ≤
      C * (∫ t in (0:ℝ)..1, (∑ i, b i * t ^ (i:ℕ))^2))
    (hq : 0 < q) : (∑ i : Fin q, (basis q i x)^2) ≤ C := by
  choose a ha using basis_ex q
  let b (j : Fin q) := ∑ i, basis q i x * a i j
  have hb (t : ℝ) :
      (∑ j, b j * t ^ (j:ℕ)) = ∑ i, basis q i x * basis q i t := by
    unfold b
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [ha i t, mul_sum]
    simp only [mul_assoc]
  specialize h b
  simp_rw [hb] at h
  rw [basis_energy] at h
  simp_rw [←sq] at h
  have hp : 0 < ∑ i : Fin q, (basis q i x)^2 := by
    apply sum_pos' (fun i _ => sq_nonneg _)
    exact ⟨⟨0,hq⟩,mem_univ _,by simp [basis,L,legCoeff]⟩
  rw [sq] at h
  exact le_of_mul_le_mul_right h hp

end
end Sharp
#print axioms Sharp.kernel_sharp
