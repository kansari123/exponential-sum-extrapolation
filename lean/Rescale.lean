import Top
import LegendreFormula

/-! Ordinary normalized Legendre polynomials and the rescaled kernel. -/
namespace Sharp
noncomputable section
open Finset

def P (n : ℕ) (x : ℝ) := L n ((1-x)/2)

theorem P_binomial (n : ℕ) (x : ℝ) :
    P n x =
      ∑ j ∈ range (n+1), (n.choose j:ℝ) * (n+j).choose j * ((x-1)/2)^j := by
  rw [P, L_binomial]
  apply sum_congr rfl
  intro j _
  rw [show (x-1)/2 = (-1) * ((1-x)/2) by ring, mul_pow]
  ring

theorem P_one (n : ℕ) : P n 1 = 1 := by simp [P, L_zero]

theorem P_orth (i j : ℕ) :
    (∫ x in (-1:ℝ)..1, P i x * P j x) =
      if i = j then 2 / (2 * (i:ℝ) + 1) else 0 := by
  have h (x : ℝ) : P i x * P j x =
      L i (1/2 - x/2) * L j (1/2 - x/2) := by simp only [P, sub_div]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_div (fun y => L i y * L j y)
      (by norm_num : (2:ℝ) ≠ 0) (1/2), smul_eq_mul]
  rw [show (1:ℝ)/2-1/2=0 by ring, show (1:ℝ)/2- -1/2=1 by ring,L_orth]
  split <;> simp [div_eq_mul_inv]

theorem kernel_classical (q : ℕ) (x : ℝ) :
    (∑ i : Fin q, (basis q i ((1-x)/2))^2) =
      ∑ j ∈ range q, (2*(j:ℝ)+1) * (P j x)^2 := by
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [basis, mul_pow, Real.sq_sqrt (by positivity), P]

/-- The exact optimal constant for evaluation on the right of [-1,1].
The integral is unnormalized. Purely imaginary exponents have arbitrary real frequencies. -/
def Zhang (q : ℕ) : Prop :=
  ∀ x : ℝ, 1 ≤ x →
  let K := (∑ j ∈ range q, (2*(j:ℝ)+1) * (P j x)^2) / 2
  (∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
    ‖wave a w x‖^2 ≤ K * (∫ t in (-1:ℝ)..1, ‖wave a w t‖^2)) ∧
  (∀ C : ℝ, (∀ a w : Fin q → ℂ, (∀ i, (w i).re = 0) →
    ‖wave a w x‖^2 ≤ C * (∫ t in (-1:ℝ)..1, ‖wave a w t‖^2)) → K ≤ C)

private theorem affine_phase {q : ℕ} (a w : Fin q → ℂ) (hw : ∀ i, (w i).re = 0)
    (d c : ℝ) : ∃ a' w' : Fin q → ℂ, (∀ i, (w' i).re = 0) ∧
    ∀ t : ℝ, wave a' w' t = wave a w (d - c*t) := by
  refine ⟨fun i => a i * Complex.exp (w i * d), fun i => w i * (-c:ℝ), ?_, ?_⟩
  · intro i
    simp [hw]
  · intro t
    unfold wave
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring

theorem rescale {q : ℕ} (h : Upper q) (k : Best q) : Zhang q := by
  intro x hx
  dsimp only
  rw [←kernel_classical, ←kernel]
  constructor
  · intro a w hw
    obtain ⟨a',w',hw',e⟩ := affine_phase a w hw 1 2
    have hu := h a' w' (fun i => (hw' i).ge) ((1-x)/2) (by linarith)
    simp_rw [e] at hu
    rw [show 1-(2:ℝ)*((1-x)/2)=x by ring,
      intervalIntegral.integral_comp_sub_mul (fun y => ‖wave a w y‖^2)
       (by norm_num : (2:ℝ) ≠ 0) 1, smul_eq_mul,
      show 1-(2:ℝ)*1 = -1 by ring, show 1-(2:ℝ)*0 = 1 by ring] at hu
    exact hu.trans_eq (by ring)
  · intro C hC
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply k
    intro a w hw
    obtain ⟨a',w',hw',e⟩ := affine_phase a w hw (1/2) (1/2)
    have hl := hC a' w' hw'
    simp_rw [e] at hl
    rw [show 1/2-(1/2:ℝ)*x=(1-x)/2 by ring,
      intervalIntegral.integral_comp_sub_mul (fun y => ‖wave a w y‖^2)
       (by norm_num : (1/2:ℝ) ≠ 0) (1/2), smul_eq_mul,
      show 1/2-(1/2:ℝ)*1 = 0 by ring, show 1/2-(1/2:ℝ)* -1 = 1 by ring] at hl
    exact hl.trans_eq (by ring)

end
end Sharp
#print axioms Sharp.P_orth
#print axioms Sharp.rescale
