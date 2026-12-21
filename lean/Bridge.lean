import Top
import Span
import Riemann
import Dual
import Lifting
import Collision
import Assemble
import Simplex

/-! From the exact polynomial transfer to continuous sharp extrapolation. -/
namespace Sharp
open Filter Topology
noncomputable section

theorem transfer {q n m : ℕ} (hq : 0<q) (hm : 0<m) (hqn : q ≤ n+1)
    (ξ : Fin q → ℂ) (hξ : ∀ i, 1 ≤ ‖ξ i‖)
    (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, k < q → (∑ j ∈ Finset.range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k) :
    ∃ d : ℕ → ℂ, (∑ j ∈ Finset.range (n+1), ‖d j‖^2) ≤ (∑ j ∈ Finset.range (n+1), b j ^ 2) ∧
      ∀ i, ∑ j ∈ Finset.range (n+1), d j * (ξ i)^(m+j) = 1 := by
  let a := fun i => (ξ i)⁻¹
  have ha : ∀ i, ‖a i‖ ≤ 1 := by
    intro i
    dsimp [a]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hξ i)
  apply lifting hm hqn a _ (assemble simplex hq hm hqn a ha b hb) ξ
  intro i
  exact inv_mul_cancel₀ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hξ i)))

private theorem exterior_grid_limit {x : ℝ} (hx : x ≤ 0) :
    Tendsto (fun n : ℕ => -((⌊(-x)*(n:ℝ)⌋₊+1 : ℕ):ℝ)/(n:ℝ)) atTop (𝓝 x) := by
  have hl : Tendsto (fun n : ℕ => x - 1 / (n:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := Nat.floor_le (show 0 ≤ -x * (n:ℝ) from mul_nonneg (neg_nonneg.mpr hx) (by positivity))
    have hn' : 0 < (n:ℝ) := by positivity
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    push_cast
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := Nat.lt_floor_add_one (-x * (n:ℝ))
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    push_cast
    linarith

private theorem reproduce {q n m : ℕ}
    (a w : Fin q → ℂ) (d : ℕ → ℂ)
    (he : ∀ i, ∑ j ∈ Finset.range (n+1), d j * Complex.exp (w i / (n:ℂ)) ^ (m+j) = 1) :
    wave a w (-(m:ℝ)/(n:ℝ)) =
      ∑ j ∈ Finset.range (n+1), d j * wave a w (j / (n:ℝ)) := by
  simp only [wave, Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range (n+1))]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← mul_one (a i * _), ← he i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.exp_nat_mul]
  have e : Complex.exp (w i * ((-(m:ℝ)/(n:ℝ):ℝ):ℂ)) *
        Complex.exp (((m+j:ℕ):ℂ) * (w i / (n:ℂ))) =
        Complex.exp (w i * ((j/(n:ℝ):ℝ):ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← e]
  ring

private theorem samples {q n m : ℕ} (hq : 0 < q) (hm : 0 < m) (hqn : q ≤ n+1)
    (a w : Fin q → ℂ) (hw : ∀ i, 0 ≤ (w i).re)
    (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, k < q → (∑ j ∈ Finset.range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k) :
    ‖wave a w (-(m:ℝ)/(n:ℝ))‖^2 ≤ (∑ j ∈ Finset.range (n+1), b j ^ 2) *
      (∑ j ∈ Finset.range (n+1), ‖wave a w (j / (n:ℝ))‖^2) := by
  let ξ : Fin q → ℂ := fun i => Complex.exp (w i / (n:ℂ))
  have hξ : ∀ i, 1 ≤ ‖ξ i‖ := by
    intro i
    dsimp [ξ]
    rw [Complex.norm_exp, Real.one_le_exp_iff, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact div_nonneg (hw i) (by positivity)
  obtain ⟨d,hd,he⟩ := transfer hq hm hqn ξ hξ b hb
  rw [reproduce (n:=n) (m:=m) a w d he]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖d j‖)
     (fun j => ‖wave a w (j / (n:ℝ))‖)) ?_
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem upper {q : ℕ} (hq : 0 < q) : Upper q := by
  intro a w hw x hx
  let m := fun n : ℕ => ⌊(-x)*(n:ℝ)⌋₊+1
  refine pass_bound (wave a w) (by unfold wave; fun_prop) (basis q)
    (basis_cont q) (basis_orth q) x m (exterior_grid_limit hx) ?_
  filter_upwards [eventually_gt_atTop q] with n hn
  refine discrete_dual (n:=n) hq (fun i j => basis q i ((j:ℝ)/n))
    (fun i => basis q i (-(m n:ℝ)/n)) _ _ (by positivity) (by positivity) ?_
  intro b hb
  have bm := span_moments (basis q) (basis_cont q) (basis_orth q) (basis_ex q) n (m n)
    (by omega) b hb
  exact samples (n:=n) (m:=m n) hq (Nat.succ_pos _) (by omega) a w hw b bm

theorem best {q : ℕ} (hq : 0 < q) : Best q := by
  intro x C h
  exact kernel_sharp x C (sharp_transfer x C h) hq

end
end Sharp
#print axioms Sharp.upper
#print axioms Sharp.best
