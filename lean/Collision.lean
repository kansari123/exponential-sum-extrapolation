import Base

/-!
The exact Fourier lower bound from finite differences. The functions used
in the limit are genuine discrete sums, with purely imaginary exponents.
-/
namespace Sharp

noncomputable section
open Filter Topology

private def exprel := Function.update (slope Complex.exp 0) 0 (1 : ℂ)

private theorem exprel_cont : Continuous exprel := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [exprel, continuousAt_update_same]
    simpa only [Complex.exp_zero] using
      (hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp 0))
  · rw [exprel, continuousAt_update_of_ne hz]
    change ContinuousAt (fun y : ℂ => slope Complex.exp 0 y) z
    simp only [slope_def_field, sub_zero, Complex.exp_zero]
    exact (Complex.continuous_exp.continuousAt.sub continuousAt_const).div
      continuousAt_id hz

private def phase (ε : ℝ) := Complex.I * (ε : ℂ)

private def approxId (ε t : ℝ) := (t : ℂ) * exprel (phase ε * (t : ℂ))

private theorem approxId_cont : Continuous (Function.uncurry approxId) := by
  change Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * exprel (phase p.1 * (p.2 : ℂ)))
  unfold phase
  exact Continuous.mul (by fun_prop) (exprel_cont.comp (by fun_prop))

private theorem approxId_zero (t : ℝ) : approxId 0 t = t := by
  rw [approxId, phase, Complex.ofReal_zero, mul_zero, zero_mul, exprel, Function.update_self, mul_one]

private theorem approxId_eq (ε t : ℝ) (hε : ε ≠ 0) :
    approxId ε t = (Complex.exp (phase ε * t) - 1) / phase ε := by
  have hp : phase ε ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε)
  by_cases ht : t = 0
  · simp [ht, approxId]
  have ht' := Complex.ofReal_ne_zero.mpr ht
  rw [approxId, exprel, Function.update_of_ne (mul_ne_zero hp ht'), slope_def_field,
    Complex.exp_zero, sub_zero]
  field_simp
  ring

private def bCoeff (ε : ℝ) (j k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + j) * (j.choose k : ℂ) / phase ε ^ j

private theorem approxId_pow (ε t : ℝ) (hε : ε ≠ 0) {q : ℕ} (j : Fin q) :
    approxId ε t ^ (j : ℕ) =
    ∑ k : Fin q, bCoeff ε (j : ℕ) k * Complex.exp (((k : ℕ) : ℂ) * phase ε * t) := by
  let g := fun k : ℕ => bCoeff ε j k * Complex.exp ((k : ℂ) * phase ε * t)
  rw [approxId_eq ε t hε, div_pow, sub_pow, Finset.sum_div]
  change _ = ∑ k : Fin q, g k.val
  rw [Fin.sum_univ_eq_sum_range]
  have hsub : Finset.range ((j : ℕ) + 1) ⊆ Finset.range q :=
    Finset.range_mono j.isLt
  rw [← Finset.sum_subset (f:=g) hsub (by
    intro k _ hk
    have hkj : (j : ℕ) < k := by
      simpa [Finset.mem_range] using hk
    simp [g, bCoeff, Nat.choose_eq_zero_of_lt hkj])]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold g bCoeff
  rw [mul_assoc (k:ℂ), Complex.exp_nat_mul, one_pow]
  ring

private def collision {q : ℕ} (b : Fin q → ℝ) (ε t : ℝ) : ℂ :=
  ∑ j : Fin q, (b j : ℂ) * approxId ε t ^ (j : ℕ)

private theorem collision_cont {q : ℕ} (b : Fin q → ℝ) :
    Continuous (Function.uncurry (collision b)) := by
  change Continuous (fun p : ℝ × ℝ => ∑ i : Fin q, (b i : ℂ) * approxId p.1 p.2 ^ (i:ℕ))
  refine continuous_finset_sum _ (fun i _ => ?_)
  exact continuous_const.mul (approxId_cont.pow _)

private theorem collision_expand {q : ℕ} (b : Fin q → ℝ) (ε : ℝ) (hε : ε ≠ 0) :
    ∃ a w : Fin q → ℂ, (∀ i, (w i).re = 0) ∧
    ∀ t : ℝ, collision b ε t = ∑ i, a i * Complex.exp (w i * (t : ℂ)) := by
  refine ⟨fun k => ∑ j : Fin q, (b j:ℂ) * bCoeff ε j k,
    fun k => ((k:ℕ):ℂ) * phase ε, ?_, ?_⟩
  · intro k
    simp [phase]
  · intro t
    simp only [collision, approxId_pow ε t hε, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

theorem sharp_transfer {q : ℕ} (x C : ℝ)
    (h : ∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
      ‖∑ i, a i * Complex.exp (w i * (x:ℂ))‖^2 ≤
      C * (∫ t in (0:ℝ)..1, ‖∑ i, a i * Complex.exp (w i * (t:ℂ))‖^2))
    (b : Fin q → ℝ) :
    (∑ i, b i * x ^ (i:ℕ))^2 ≤ C * (∫ t in (0:ℝ)..1, (∑ i, b i * t ^ (i:ℕ))^2) := by
  have h₁ : Continuous (fun ε : ℝ => ‖collision b ε x‖^2) :=
    ((collision_cont b).comp (continuous_id.prodMk continuous_const)).norm.pow _
  have h₂ : Continuous (fun ε : ℝ => C * (∫ t in (0:ℝ)..1, ‖collision b ε t‖^2)) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun ε t => ‖collision b ε t‖^2) ((collision_cont b).norm.pow _) 0 1)
  have hlim : ‖collision b 0 x‖^2 ≤ C * (∫ t in (0:ℝ)..1, ‖collision b 0 t‖^2) := by
    apply le_of_tendsto_of_tendsto (b:=𝓝[≠] (0:ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds (h₁.tendsto 0))
      (tendsto_nhdsWithin_of_tendsto_nhds (h₂.tendsto 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨a,w,hw,he⟩ := collision_expand b ε hε
    simpa only [he] using h a w hw
  have hc (t : ℝ) : ‖collision b 0 t‖^2 = (∑ i, b i * t ^ (i:ℕ))^2 := by
    simp only [collision, approxId_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hc] using hlim

end
end Sharp
