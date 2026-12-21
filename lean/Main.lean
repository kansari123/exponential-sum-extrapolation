import Bridge
import Distinct

/-! All integrals are unnormalized. IsLUB includes arbitrary
approximation from below without assuming attainment. -/
namespace Sharp
noncomputable section

/-- Erdélyi's endpoint bound on the full complex half-plane class. -/
theorem erdelyi {q : ℕ} (hq : 0 < q) (a w : Fin q → ℂ) (hw : ∀ i, 0 ≤ (w i).re) :
    ‖wave a w 0‖ ≤ (q:ℝ) * Real.sqrt (∫ t in (0:ℝ)..1, ‖wave a w t‖^2) := by
  have h := upper hq a w hw 0 le_rfl
  rw [kernel, kernel_zero] at h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg (q:ℝ)),
    Real.sqrt_sq (Nat.cast_nonneg q)] using Real.sqrt_le_sqrt h

/-- Optimality in the original, unsquared norm. -/
theorem erdelyi_sharp {q : ℕ} (hq : 0 < q) :
    IsLUB {y : ℝ | ∃ a w : Fin q → ℂ, (∀ i, 0 ≤ (w i).re) ∧
      0 < (∫ t in (0:ℝ)..1, ‖wave a w t‖^2) ∧
      y = ‖wave a w 0‖ / Real.sqrt (∫ t in (0:ℝ)..1, ‖wave a w t‖^2)} (q:ℝ) := by
  constructor
  · rintro y ⟨a,w,hw,hp,rfl⟩
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr (erdelyi hq a w hw)
  · intro C hC
    have hh := endpoint_lub (upper hq) (best hq)
    have H : ∀ y ∈ distinctRatios q 0 1 0, 0 ≤ C ∧ y ≤ C^2 := by
      rintro y ⟨a,w,hw,_,_,hp,rfl⟩
      apply Real.sqrt_le_iff.mp
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact hC ⟨a,w,fun i => (hw i).ge,hp,rfl⟩
    obtain ⟨y,hy⟩ := hh.nonempty
    exact (sq_le_sq₀ (Nat.cast_nonneg q) (H y hy).1).mp (hh.2 (fun _ hz => (H _ hz).2))

/-- The literal real-frequency parameterization of a sparse Fourier sum. -/
def fourier {q : ℕ} (a : Fin q → ℂ) (v : Fin q → ℝ) (t : ℝ) : ℂ :=
  ∑ i, a i * Complex.exp (Complex.I * (v i : ℂ) * (t : ℂ))

/-- Zhang's pointwise finite-interval question with real frequencies,
arbitrary complex coefficients and Lebesgue measure on [-1,1]. -/
theorem zhang {q : ℕ} (hq : 0 < q) (x : ℝ) (hx : 1 ≤ x) :
    IsLUB {y : ℝ | ∃ (a : Fin q → ℂ) (v : Fin q → ℝ),
      0 < (∫ t in (-1:ℝ)..1, ‖fourier a v t‖^2) ∧
      y = ‖fourier a v x‖^2 / (∫ t in (-1:ℝ)..1, ‖fourier a v t‖^2)}
      ((∑ j ∈ Finset.range q, (2*(j:ℝ)+1) * (P j x)^2) / 2) := by
  have hz := rescale (upper hq) (best hq)
  constructor
  · rintro y ⟨a,v,hp,rfl⟩
    apply (div_le_iff₀ hp).mpr
    exact (hz x hx).1 a (fun i => Complex.I * (v i:ℂ)) (by simp)
  · intro C hC
    apply (zhang_lub hz x hx).2
    rintro y ⟨a,w,hw,_,_,hp,rfl⟩
    have e (t : ℝ) : wave a w t = fourier a (fun i => (w i).im) t := by
      unfold wave fourier
      apply Finset.sum_congr rfl
      intro i _
      have hi : Complex.I * ((w i).im:ℂ) = w i := by
        simpa [hw, mul_comm] using Complex.re_add_im (w i)
      rw [hi]
    simp_rw [e] at hp ⊢
    exact hC ⟨a,fun i => (w i).im,hp,rfl⟩

theorem zhang_exactly_q {q : ℕ} (hq : 0 < q) (x : ℝ) (hx : 1 ≤ x) :
    IsLUB (distinctRatios q (-1) 1 x)
      ((∑ j ∈ Finset.range q, (2*(j:ℝ)+1) * (P j x)^2) / 2) :=
  zhang_lub (rescale (upper hq) (best hq)) x hx

/-- General extrapolation, sharp even for q distinct purely imaginary exponents. -/
theorem extrapolation {q : ℕ} (hq : 0 < q) (u : ℝ) (hu : 0 ≤ u) :
    let K := ∑ j ∈ Finset.range q, (2*(j:ℝ)+1) * (P j (1+2*u))^2
    (∀ a w : Fin q → ℂ, (∀ i, 0 ≤ (w i).re) →
      ‖wave a w (-u)‖^2 ≤ K * (∫ t in (0:ℝ)..1, ‖wave a w t‖^2)) ∧
    IsLUB (distinctRatios q 0 1 (-u)) K := by
  dsimp only
  rw [← kernel_classical, show (1-(1+2*u))/2 = -u by ring, ← kernel]
  have h := fun a w hw => upper hq a w hw (-u) (neg_nonpos.mpr hu)
  refine ⟨h, ?_, ?_⟩
  · rintro y ⟨a,w,hw,_,_,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (h a w (fun i => (hw i).ge))
  · intro C hC
    apply best hq (-u) C
    apply dense_fourier
    intro a w hw hi ha
    have hn : 0 ≤ (∫ t in (0:ℝ)..1, ‖wave a w t‖^2) :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
    rcases hn.eq_or_lt with he|hp
    · simpa only [← he, mul_zero] using h a w (fun i => (hw i).ge)
    · exact (div_le_iff₀ hp).mp (hC ⟨a,w,hw,hi,ha,hp,rfl⟩)
end
end Sharp
#check Sharp.extrapolation
#check Sharp.erdelyi
#check Sharp.erdelyi_sharp
#check Sharp.zhang
#check Sharp.zhang_exactly_q
#print axioms Sharp.extrapolation
#print axioms Sharp.erdelyi
#print axioms Sharp.erdelyi_sharp
#print axioms Sharp.zhang
#print axioms Sharp.zhang_exactly_q
