import Base

/-! Finite-sample duality with no nonsingularity assumption. -/

namespace Sharp

noncomputable section

private def sampleGram {q : ℕ} (n : ℕ) (B : Fin q → ℕ → ℝ) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun a i := ∑ j ∈ Finset.range (n+1), (∑ k, a k * B k j) * B i j
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]

private theorem sampleGram_sq {q : ℕ} (n : ℕ) (B : Fin q → ℕ → ℝ)
    (a : Fin q → ℝ) :
    (∑ i, a i * sampleGram n B a i) =
    (∑ j ∈ Finset.range (n+1), (∑ i, a i * B i j)^2) := by
  change (∑ i, a i * (∑ j ∈ Finset.range (n+1), (∑ k, a k * B k j) * B i j)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sampleGram_normalize {q n : ℕ} (B : Fin q → ℕ → ℝ)
    (z : Fin q → ℝ) (F G : ℝ) (a : Fin q → ℝ) (ha : a ≠ 0)
    (h : F * (∑ j ∈ Finset.range (n+1), (∑ i, a i * B i j)^2)
      ≤ (∑ i, a i * z i)^2 * G) :
    ∃ a : Fin q → ℝ, (∑ i, a i ^ 2) = 1 ∧
      F * (∑ j ∈ Finset.range (n+1), (∑ i, a i * B i j)^2)
      ≤ (∑ i, a i * z i)^2 * G := by
  have hs : 0 < ∑ i, a i ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  let c := (Real.sqrt (∑ i, a i ^ 2))⁻¹
  refine ⟨fun i => c * a i, ?_, ?_⟩
  · simp only [mul_pow, ← Finset.mul_sum]
    unfold c
    rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  · have hm (y : Fin q → ℝ) : (∑ i, c * a i * y i)^2 = c ^ 2 * (∑ i, a i * y i)^2 := by
      simp only [mul_assoc, ← Finset.mul_sum, mul_pow]
    have hv (j : ℕ) : (∑ i, c * a i * B i j)^2 = c ^ 2 * (∑ i, a i * B i j)^2 :=
      hm (fun i => B i j)
    simp only [hv, hm z, ← Finset.mul_sum]
    rw [mul_left_comm F, mul_assoc (c ^ 2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- A uniform estimate over sampling formulas yields a normalized witness.
The kernel case handles singular empirical Gram matrices. -/
theorem discrete_dual {q n : ℕ} (hq : 0 < q) (B : Fin q → ℕ → ℝ) (z : Fin q → ℝ)
    (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ b : ℕ → ℝ, (∀ i, ∑ j ∈ Finset.range (n+1), b j * B i j = z i) →
      F ≤ (∑ j ∈ Finset.range (n+1), b j ^ 2) * G) :
    ∃ a : Fin q → ℝ, (∑ i, a i ^ 2) = 1 ∧
      F * (∑ j ∈ Finset.range (n+1), (∑ i, a i * B i j)^2) ≤ (∑ i, a i * z i)^2 * G := by
  by_cases hz : z = 0
  · have hzero := h (fun _ => 0) (by simp [hz])
    have heq : F = 0 := le_antisymm (by simpa using hzero) hF
    have hn : (fun _ : Fin q => (1 : ℝ)) ≠ 0 :=
      Function.ne_iff.mpr ⟨⟨0,hq⟩,one_ne_zero⟩
    apply sampleGram_normalize B z F G _ hn
    simp [heq,hz]
  by_cases hinj : Function.Injective (sampleGram n B)
  · obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective hinj z
    have hn : a ≠ 0 := by
      intro heq
      exact hz (by rw [← ha, heq, map_zero])
    apply sampleGram_normalize B z F G a hn
    have hk := h (fun j => ∑ i, a i * B i j) (fun i => congrFun ha i)
    have hs := sampleGram_sq n B a
    rw [ha] at hs
    rw [hs]
    exact (mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq
      (by ring)
  · unfold Function.Injective at hinj
    push_neg at hinj
    obtain ⟨a,b,hab,hneq⟩ := hinj
    have hker : sampleGram n B (a-b) = 0 := by rw [map_sub,hab,sub_self]
    apply sampleGram_normalize B z F G (a-b) (sub_ne_zero.mpr hneq)
    rw [← sampleGram_sq, hker]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) hG

end

end Sharp

#print axioms Sharp.discrete_dual
