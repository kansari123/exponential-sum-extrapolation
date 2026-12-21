import Normalized
namespace Sharp
noncomputable section
def wave {q : ℕ} (a w : Fin q → ℂ) (t : ℝ) : ℂ :=
  ∑ i, a i * Complex.exp (w i * (t:ℂ))
def kernel (q : ℕ) (x : ℝ) : ℝ := ∑ i : Fin q, (basis q i x)^2
def Upper (q : ℕ) : Prop :=
  ∀ (a w : Fin q → ℂ), (∀ i, 0 ≤ (w i).re) → ∀ x : ℝ, x ≤ 0 →
    ‖wave a w x‖^2 ≤ kernel q x * (∫ t in (0:ℝ)..1, ‖wave a w t‖^2)
def Best (q : ℕ) : Prop :=
  ∀ x C : ℝ, (∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
    ‖wave a w x‖^2 ≤ C * (∫ t in (0:ℝ)..1, ‖wave a w t‖^2)) → kernel q x ≤ C
end
end Sharp
