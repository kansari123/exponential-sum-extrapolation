import Main

/-! Restate both claims directly using complex exponentials, binomial
coefficients, and interval integrals. No custom definitions occur in
either statement. -/
namespace StatementAudit
open Sharp

theorem endpoint {q : ℕ} (hq : 0 < q) (a w : Fin q → ℂ) (hw : ∀ i, 0 ≤ (w i).re) :
    ‖∑ i, a i‖ ≤ (q:ℝ) * Real.sqrt (∫ t in (0:ℝ)..1,
      ‖∑ i, a i * Complex.exp (w i * (t:ℂ))‖^2) := by
  simpa [wave] using erdelyi hq a w hw

theorem finite_interval {q : ℕ} (hq : 0 < q) (x : ℝ) (hx : 1 ≤ x) :
    IsLUB {y : ℝ | ∃ (a : Fin q → ℂ) (v : Fin q → ℝ),
      0 < (∫ t in (-1:ℝ)..1, ‖∑ i, a i * Complex.exp (Complex.I * v i * t)‖^2) ∧
      y = ‖∑ i, a i * Complex.exp (Complex.I * v i * x)‖^2 /
        (∫ t in (-1:ℝ)..1, ‖∑ i, a i * Complex.exp (Complex.I * v i * t)‖^2)}
    ((∑ j ∈ Finset.range q, (2*(j:ℝ)+1) *
      (∑ k ∈ Finset.range (j+1), (j.choose k:ℝ) * (j+k).choose k * ((x-1)/2)^k)^2) / 2) := by
  simpa only [fourier, P_binomial] using zhang hq x hx

end StatementAudit

#check StatementAudit.endpoint
#check StatementAudit.finite_interval
#print axioms StatementAudit.endpoint
#print axioms StatementAudit.finite_interval

namespace StatementAudit
open Sharp

/-- Excludes a zero denominator even when nonzero is interpreted as a
function on the whole real line, rather than only on the observation interval. -/
theorem fourier_positive_iff {q : ℕ} (hq : 0 < q) (a : Fin q → ℂ) (v : Fin q → ℝ) :
    (0 < ∫ t in (-1:ℝ)..1, ‖fourier a v t‖^2) ↔ fourier a v ≠ 0 := by
  constructor
  · intro h e
    simp [e] at h
  · intro h
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    change fourier a v x ≠ 0 at hx
    have outside (b : Fin q → ℝ) (y : ℝ) (hy : 1 ≤ y) (hne : fourier a b y ≠ 0) :
        0 < ∫ t in (-1:ℝ)..1, ‖fourier a b t‖^2 := by
      have h₁ := (rescale (upper hq) (best hq) y hy).1 a
        (fun i => Complex.I * (b i : ℂ)) (by simp)
      have h₂ : 0 ≤ ∫ t in (-1:ℝ)..1, ‖fourier a b t‖^2 :=
        intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)
      apply lt_of_le_of_ne h₂
      intro hzero
      have hp : 0 < ‖fourier a b y‖^2 := pow_pos (norm_pos_iff.mpr hne) _
      unfold wave at h₁
      unfold fourier at hzero hp
      rw [← hzero, mul_zero] at h₁
      exact (not_le.mpr hp) h₁
    by_cases h1 : 1 ≤ x
    · exact outside v x h1 hx
    by_cases h2 : x ≤ -1
    · have rev (t : ℝ) : fourier a (-v) t = fourier a v (-t) := by
        simp [fourier]
      have e := outside (-v) (-x) (by linarith) (by simpa only [rev, neg_neg] using hx)
      simp_rw [rev] at e
      rw [intervalIntegral.integral_comp_neg (fun t => ‖fourier a v t‖^2), neg_neg] at e
      exact e
    have hc : Continuous (fun t => ‖fourier a v t‖^2) := by unfold fourier; fun_prop
    have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _ => (0:ℝ)) (by norm_num : (-1:ℝ) < 1) continuousOn_const hc.continuousOn
      (fun _ _ => sq_nonneg _)
      ⟨x,⟨by linarith,by linarith⟩,pow_pos (norm_pos_iff.mpr hx) _⟩
    simpa only [intervalIntegral.integral_zero] using e

theorem zhang_supremum {q : ℕ} (hq : 0 < q) (x : ℝ) (hx : 1 ≤ x) :
    sSup {y : ℝ | ∃ (a : Fin q → ℂ) (v : Fin q → ℝ), fourier a v ≠ 0 ∧
      y = ‖fourier a v x‖^2 / (∫ t in (-1:ℝ)..1, ‖fourier a v t‖^2)} =
      (∑ j ∈ Finset.range q, (2*(j:ℝ)+1) * (P j x)^2) / 2 := by
  have h := zhang hq x hx
  simpa only [fourier_positive_iff hq] using h.csSup_eq h.nonempty
end StatementAudit
#print axioms StatementAudit.fourier_positive_iff
#print axioms StatementAudit.zhang_supremum
namespace StatementAudit

/-- Dropping the sign condition at q = 1 fails for t ↦ exp(-t). -/
theorem endpoint_control :
    (∫ t in (0:ℝ)..1, Real.exp (-t)^2) < Real.exp (-(0:ℝ))^2 := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun t => Real.exp (-t)^2) (g:=fun _ => (1:ℝ))
    (by norm_num : (0:ℝ) < 1) (by fun_prop) continuousOn_const
    (fun t ht => by
      have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      exact pow_le_one₀ (Real.exp_pos _).le he)
    ⟨1, by norm_num, by
      have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact pow_lt_one₀ (Real.exp_pos _).le he (by norm_num : (2:ℕ) ≠ 0)⟩
  simpa using h

/-- Allowing a nonreal frequency at q = 1 fails for t ↦ exp(t) at x = 1. -/
theorem fourier_control :
    (1/2:ℝ) * (∫ t in (-1:ℝ)..1, Real.exp t ^ 2) < Real.exp 1 ^ 2 := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun t => Real.exp t ^ 2) (g:=fun _ => Real.exp 1 ^ 2)
    (by norm_num : (-1:ℝ) < 1) (by fun_prop) continuousOn_const
    (fun t ht => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2)
    ⟨0, by norm_num, by
      have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      simp only [Real.exp_zero]
      nlinarith⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith
end StatementAudit
#check StatementAudit.zhang_supremum
#print axioms StatementAudit.endpoint_control
#print axioms StatementAudit.fourier_control
