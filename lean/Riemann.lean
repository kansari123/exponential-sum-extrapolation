import Base

open Filter Topology MeasureTheory Set
namespace Sharp

/-- Uniform continuity on the unit interval controls the integrated error on each
  grid segment. We include the final grid point in the samples. -/
theorem grid_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n+1), f (j / (n : ℝ))) / (n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  have h : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (j / (n : ℝ))) / (n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc 0 1)))
      (ε / 2) (by positivity)
    filter_upwards [eventually_gt_atTop 0, tendsto_one_div_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)] with n hn hnδ
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let a (i : ℕ) : ℝ := i / (n:ℝ)
    have a0 : a 0 = 0 := by simp [a]
    have an : a n = 1 := div_self hn'.ne'
    have hs : (∑ i ∈ Finset.range n, ∫ x in a i..a (i+1), f x) =
        ∫ x in (0:ℝ)..1, f x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)
        (fun i _ => hf.intervalIntegrable (a i) (a (i+1))), a0, an]
    rw [Real.dist_eq, ← hs, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt (b := ∑ _i ∈ Finset.range n, ε / 2 * (1 / (n:ℝ)))
    · apply Finset.sum_le_sum
      intro i hi
      have hstep : a (i+1) - a i = 1 / (n:ℝ) := by simp [a, add_div]
      have hstep' : a i ≤ a (i+1) := by linarith [show 0 < 1 / (n:ℝ) by positivity]
      have hi0 : 0 ≤ a i := by unfold a; positivity
      have hi1 : a (i+1) ≤ 1 := by
        rw [← an]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (show i+1 ≤ n from Finset.mem_range.mp hi)) hn'.le
      have hbound : ∀ x ∈ uIoc (a i) (a (i+1)), ‖f (a i) - f x‖ ≤ ε / 2 := by
        rw [uIoc_of_le hstep']
        intro x hx
        have hx1 : a i < x := hx.1
        have hx2 : x ≤ a (i+1) := hx.2
        rw [← dist_eq_norm]
        apply le_of_lt (hu (a i) ⟨hi0, hstep'.trans hi1⟩ x
          ⟨hi0.trans hx1.le, hx2.trans hi1⟩ ?_)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1.le)]
        change 1 / (n:ℝ) < δ at hnδ
        linarith
      have H := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [intervalIntegral.integral_sub (intervalIntegrable_const)
            (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
          hstep, abs_of_pos (by positivity : (0:ℝ) < 1 / n), Real.norm_eq_abs] at H
      rw [show 1 / (n:ℝ) * f (a i) = f (a i) / n by ring] at H
      exact H
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show (n:ℝ) * (ε / 2 * (1 / n)) = ε / 2 by field_simp; ring]
      exact half_lt_self hε
  have h' : Tendsto (fun n : ℕ => f 1 / (n:ℝ)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := h.add h'
  rw [add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Finset.sum_range_succ, add_div, div_self hn'.ne']

private noncomputable def gram {q : ℕ} (B : Fin q → ℝ → ℝ) (n : ℕ) (i j : Fin q) : ℝ :=
   (∑ k ∈ Finset.range (n+1), B i (k / (n:ℝ)) * B j (k / (n:ℝ))) / (n:ℝ)

private noncomputable def err {q : ℕ} (B : Fin q → ℝ → ℝ) (n : ℕ) : ℝ :=
   ∑ i, ∑ j, |gram B n i j - (if i = j then 1 else 0)|

private theorem err_limit {q : ℕ} (B : Fin q → ℝ → ℝ) (hB : ∀ i, Continuous (B i))
    (ho : ∀ i j, (∫ x in (0:ℝ)..1, B i x * B j x) = if i = j then 1 else 0) :
    Tendsto (err B) atTop (𝓝 0) := by
  have ht (i j : Fin q) : Tendsto (fun n : ℕ => |gram B n i j - (if i = j then 1 else 0)|)
      atTop (𝓝 0) := by
    have h := grid_limit (fun x => B i x * B j x) ((hB i).mul (hB j))
    rw [ho i j] at h
    simpa [gram] using (h.sub_const (if i = j then (1:ℝ) else 0)).abs
  have h := tendsto_finset_sum Finset.univ (fun i _ =>
    tendsto_finset_sum Finset.univ (fun j _ => ht i j))
  simpa [err] using h

private theorem gram_expand {q : ℕ} (a : Fin q → ℝ) (B : Fin q → ℝ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (∑ i, a i * B i (k / (n:ℝ)))^2) / (n:ℝ) =
     ∑ i, ∑ j, (a i * a j) * gram B n i j := by
  have aux (x : ℝ) :
      (∑ i, a i * B i x)^2 = ∑ i, ∑ j, (a i * a j) * (B i x * B j x) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [aux]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, mul_div_assoc]
  rfl

private theorem uniform_gram {q : ℕ} (a : Fin q → ℝ) (B : Fin q → ℝ → ℝ) (n : ℕ)
    (ha : (∑ i, a i ^ 2) = 1) :
    1 - err B n ≤ (∑ k ∈ Finset.range (n+1), (∑ i, a i * B i (k / (n:ℝ)))^2) / (n:ℝ) := by
  have hab (i : Fin q) : |a i| ≤ 1 := by
    have hi : (a i)^2 ≤ 1 := by
      rw [← ha]
      exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have diag : (∑ i, ∑ j, (a i * a j) * (if i = j then (1 : ℝ) else 0)) = 1 := by
    simpa [sq, mul_ite] using ha
  rw [gram_expand]
  apply sub_le_iff_le_add'.mpr
  rw [← diag]
  apply sub_le_iff_le_add.mp
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_mul, abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hab i) (abs_nonneg _) (hab j))


/-- The discrete comparison suffices on an eventual grid. The coefficient
    vector may vary with the grid. A uniform Gram bound avoids assuming
    convergence of these vectors. -/
theorem pass_bound {q : ℕ} (f : ℝ → ℂ) (hf : Continuous f) (B : Fin q → ℝ → ℝ)
    (hB : ∀ i, Continuous (B i))
    (ho : ∀ i j, (∫ x in (0:ℝ)..1, B i x * B j x) = if i = j then 1 else 0)
    (u : ℝ) (m : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => -(m n : ℝ)/(n:ℝ)) atTop (𝓝 u))
    (h : ∀ᶠ n : ℕ in atTop, ∃ a : Fin q → ℝ, (∑ i, a i ^ 2) = 1 ∧
      ‖f (-(m n : ℝ)/(n:ℝ))‖ ^ 2 *
        (∑ j ∈ Finset.range (n+1), (∑ i, a i * B i (j / (n:ℝ)))^2) ≤
      (∑ i, a i * B i (-(m n : ℝ)/(n:ℝ)))^2 *
        (∑ j ∈ Finset.range (n+1), ‖f (j / (n:ℝ))‖^2)) :
    ‖f u‖^2 ≤ (∑ i, B i u ^ 2) * (∫ x in (0:ℝ)..1, ‖f x‖^2) := by
  have hE := err_limit B hB ho
  have hL : Tendsto (fun n : ℕ => ‖f (-(m n : ℝ)/(n:ℝ))‖ ^ 2 * (1 - err B n))
      atTop (𝓝 (‖f u‖^2)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - err B n) atTop (𝓝 1) := by
      simpa using hE.const_sub 1
    simpa using (((hf.tendsto u).comp hm).norm.pow 2).mul h1
  have hR₁ : Tendsto (fun n : ℕ => ∑ i, B i (-(m n : ℝ)/(n:ℝ)) ^ 2)
      atTop (𝓝 (∑ i, B i u ^ 2)) := by
    apply tendsto_finset_sum
    intro i _
    exact (((hB i).tendsto u).comp hm).pow 2
  have hR₂ := grid_limit (fun x => ‖f x‖ ^ 2) (hf.norm.pow 2)
  apply le_of_tendsto_of_tendsto hL (hR₁.mul hR₂)
  filter_upwards [h] with n hn
  obtain ⟨a, ha, hp⟩ := hn
  apply (mul_le_mul_of_nonneg_left (uniform_gram a B n ha) (sq_nonneg _)).trans
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    (fun i => B i (-(m n : ℝ)/(n:ℝ)))
  rwa [ha, one_mul] at hc

#print axioms grid_limit
#print axioms pass_bound
end Sharp
