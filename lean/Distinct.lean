import Rescale

/-! Perturb both frequencies and coefficients.
A bound restricted to exactly q distinct frequencies and nonzero amplitudes
holds for all q-term sums by continuity on the fixed compact integration interval.
-/
namespace Sharp
noncomputable section
open Filter Topology

private def splitFreq {q : ℕ} (w : Fin q → ℂ) (ε : ℝ) (i : Fin q) : ℂ :=
  w i + ((i:ℕ):ℂ) * Complex.I * ε

private def splitAmp {q : ℕ} (a : Fin q → ℂ) (ε : ℝ) (i : Fin q) : ℂ := a i + ε

private theorem splitFreq_inj {q : ℕ} (w : Fin q → ℂ) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), Function.Injective (splitFreq w ε) := by
  suffices ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∀ i j, splitFreq w ε i = splitFreq w ε j → i = j by
    exact this.mono (fun _ he _ _ => he _ _)
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : w i = w j
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hn : (ε:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    intro he
    unfold splitFreq at he
    rw [h] at he
    have hi := mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hn (add_left_cancel he))
    exact Fin.ext (by exact_mod_cast hi)
  · have hi : ContinuousAt (fun ε => splitFreq w ε i) 0 := by unfold splitFreq; fun_prop
    have hj : ContinuousAt (fun ε => splitFreq w ε j) 0 := by unfold splitFreq; fun_prop
    have h' : splitFreq w 0 i ≠ splitFreq w 0 j := by simpa [splitFreq] using h
    exact ((hi.ne_iff_eventually_ne hj).mp h').filter_mono nhdsWithin_le_nhds |>.mono
      (fun _ he hh => (he hh).elim)

private theorem splitAmp_ne {q : ℕ} (a : Fin q → ℂ) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∀ i, splitAmp a ε i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  by_cases h : a i = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [splitAmp, h] using (show ε ≠ 0 from hε)
  · have hi : ContinuousAt (fun ε => splitAmp a ε i) 0 := by unfold splitAmp; fun_prop
    exact (hi.eventually_ne (show splitAmp a 0 i ≠ 0 by simpa [splitAmp] using h)).filter_mono
      nhdsWithin_le_nhds

theorem dense_fourier {q : ℕ} (l r x C : ℝ)
    (h : ∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
      Function.Injective w → (∀ i, a i ≠ 0) →
      ‖wave a w x‖^2 ≤ C * (∫ t in l..r, ‖wave a w t‖^2))
    (a w : Fin q → ℂ) (hw : ∀ i, (w i).re = 0) :
    ‖wave a w x‖^2 ≤ C * (∫ t in l..r, ‖wave a w t‖^2) := by
  let f (ε t : ℝ) := ‖wave (splitAmp a ε) (splitFreq w ε) t‖^2
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f wave splitAmp splitFreq
    fun_prop
  have h₁ : Continuous (fun ε : ℝ => f ε x) :=
    by unfold f wave splitAmp splitFreq; fun_prop
  have h₂ : Continuous (fun ε : ℝ => C * (∫ t in l..r, f ε t)) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=f) hf l r)
  have hlim : f 0 x ≤ C * (∫ t in l..r, f 0 t) := by
    apply le_of_tendsto_of_tendsto (b:=𝓝[≠] (0:ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds (h₁.tendsto 0))
      (tendsto_nhdsWithin_of_tendsto_nhds (h₂.tendsto 0))
    filter_upwards [splitFreq_inj w, splitAmp_ne a] with ε hε he
    exact h _ _ (fun i => by simp [splitFreq, hw]) hε he
  simpa [f, wave, splitFreq, splitAmp] using hlim

theorem zhang_distinct {q : ℕ} (hz : Zhang q) (x C : ℝ) (hx : 1 ≤ x)
    (h : ∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
      Function.Injective w → (∀ i, a i ≠ 0) →
      ‖wave a w x‖^2 ≤ C * (∫ t in (-1:ℝ)..1, ‖wave a w t‖^2)) :
    (∑ j ∈ Finset.range q, (2*(j:ℝ)+1) * (P j x)^2) / 2 ≤ C :=
  (hz x hx).2 C (dense_fourier _ _ _ _ h)

theorem endpoint_distinct {q : ℕ} (hk : Best q) (C : ℝ)
    (h : ∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
      Function.Injective w → (∀ i, a i ≠ 0) →
      ‖wave a w 0‖^2 ≤ C * (∫ t in (0:ℝ)..1, ‖wave a w t‖^2)) :
    (q:ℝ)^2 ≤ C := by
  rw [← kernel_zero]
  exact hk 0 C (dense_fourier _ _ _ _ h)


/-- Ratios over exactly q distinct frequencies, all amplitudes nonzero.
The denominator is strictly positive. -/
def distinctRatios (q : ℕ) (l r x : ℝ) : Set ℝ :=
  {y | ∃ a w : Fin q → ℂ, (∀ i, (w i).re = 0) ∧ Function.Injective w ∧
    (∀ i, a i ≠ 0) ∧ 0 < (∫ t in l..r, ‖wave a w t‖^2) ∧
    y = ‖wave a w x‖^2 / (∫ t in l..r, ‖wave a w t‖^2)}

private theorem ratio_lub {q : ℕ} (l r x K : ℝ) (hlr : l ≤ r)
    (h : ∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
      ‖wave a w x‖^2 ≤ K * (∫ t in l..r, ‖wave a w t‖^2))
    (k : ∀ C : ℝ, (∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
      Function.Injective w → (∀ i, a i ≠ 0) →
      ‖wave a w x‖^2 ≤ C * (∫ t in l..r, ‖wave a w t‖^2)) → K ≤ C) :
    IsLUB (distinctRatios q l r x) K := by
  constructor
  · rintro y ⟨a,w,hw,_,_,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (h a w hw)
  · intro C hC
    apply k
    intro a w hw hi ha
    have hn : 0 ≤ (∫ t in l..r, ‖wave a w t‖^2) :=
      intervalIntegral.integral_nonneg_of_forall hlr (fun _ => sq_nonneg _)
    rcases hn.eq_or_lt with he|hp
    · simpa only [←he, mul_zero] using h a w hw
    · exact (div_le_iff₀ hp).mp (hC ⟨a,w,hw,hi,ha,hp,rfl⟩)

theorem zhang_lub {q : ℕ} (hz : Zhang q) (x : ℝ) (hx : 1 ≤ x) :
    IsLUB (distinctRatios q (-1) 1 x)
      ((∑ j ∈ Finset.range q, (2*(j:ℝ)+1) * (P j x)^2) / 2) :=
  ratio_lub _ _ _ _ (by norm_num) (hz x hx).1 (fun C => zhang_distinct hz x C hx)

theorem endpoint_lub {q : ℕ} (h : Upper q) (k : Best q) :
    IsLUB (distinctRatios q 0 1 0) ((q:ℝ)^2) := by
  refine ratio_lub _ _ _ _ (by norm_num) ?_ (endpoint_distinct k)
  intro a w hw
  simpa only [kernel, kernel_zero] using h a w (fun i => (hw i).ge) 0 (le_refl _)

end
end Sharp
#print axioms Sharp.zhang_lub
#print axioms Sharp.endpoint_lub

