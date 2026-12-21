import Base

/-!
A coefficient-space alternative to Littlewood's subordination bound.
The transfer map is causal, and its storage identity is a weighted sum
of the energy in its delay lines. No boundary series or convergence
theorems are needed to obtain the bound for any finite coefficient prefix.
-/

open Finset Complex
namespace Sharp
noncomputable section

variable {q : ℕ}

/-- Weighted average over the delay lines. -/
def mix (t : Fin q → ℝ) (x : Fin q → ℂ) : ℂ :=
  ∑ j, (t j : ℂ) * x j

/-- Stored amplitudes, prior to the n-th sample. -/
def lines (t : Fin q → ℝ) (a : Fin q → ℂ) (u : ℕ → ℂ) : ℕ → Fin q → ℂ
  | 0, _ => 0
  | n+1, j => a j * (lines t a u n j + (u n - mix t (lines t a u n)))

/-- Causal transfer operator on the coefficient sequence u. -/
def phi (t : Fin q → ℝ) (a : Fin q → ℂ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  mix t (lines t a u n)

@[simp] theorem phi_zero (t : Fin q → ℝ) (a : Fin q → ℂ) (u : ℕ → ℂ) :
    phi t a u 0 = 0 := by simp [phi, mix, lines]

theorem phi_gap (t : Fin q → ℝ) (a : Fin q → ℂ) (u : ℕ → ℂ) (m : ℕ)
    (h : ∀ j : ℕ, j < m → u j = 0) : ∀ j : ℕ, j < m + 1 → phi t a u j = 0 := by
  have hzero (j : ℕ) (hj : j ≤ m) : ∀ k, lines t a u j k = 0 := by
    induction j with
    | zero => simp [lines]
    | succ j ih =>
      have hprev := ih (by omega)
      simp [lines, mix, hprev, h j (by omega)]
  intro j hj
  simp [phi, mix, hzero j (by omega)]

def storage (t : Fin q → ℝ) (x : Fin q → ℂ) : ℝ :=
  ∑ i, t i * normSq (x i)

theorem mix_balance (t : Fin q → ℝ) (hs : ∑ i, t i = 1) (x : Fin q → ℂ) (d : ℂ) :
    storage t (fun i => x i + d) + normSq (mix t x) =
      storage t x + normSq (mix t x + d) := by
  have hh : ∑ i, t i * (x i * (starRingEnd ℂ) d).re =
      (mix t x * (starRingEnd ℂ) d).re := by
    rw [mix, sum_mul, re_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc]; simp [mul_re]
  unfold storage
  simp only [normSq_add, mul_add, sum_add_distrib]
  simp_rw [show ∀ z : ℝ, ∀ v : ℝ, z * (2 * v) = 2 * (z * v) by intros; ring]
  rw [← mul_sum, hh, ← sum_mul, hs]
  ring

theorem phi_step (t : Fin q → ℝ) (a : Fin q → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (ha : ∀ i, ‖a i‖ ≤ 1) (u : ℕ → ℂ) (n : ℕ) :
    storage t (lines t a u (n+1)) + normSq (phi t a u n) ≤
      storage t (lines t a u n) + normSq (u n) := by
  let x := lines t a u n
  let d := u n - mix t x
  have he : mix t x + d = u n := by dsimp [d]; ring
  have hb := mix_balance t hs x d
  rw [he] at hb
  apply le_trans _ hb.le
  apply add_le_add_right
  unfold storage
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (ht i)
  change normSq (a i * (x i + d)) ≤ normSq (x i + d)
  rw [normSq_mul]
  apply mul_le_of_le_one_left (normSq_nonneg _)
  rw [normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem phi_balance (t : Fin q → ℝ) (a : Fin q → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (ha : ∀ i, ‖a i‖ ≤ 1) (u : ℕ → ℂ) (N : ℕ) :
    storage t (lines t a u N) + ∑ j ∈ range N, normSq (phi t a u j) ≤
      ∑ j ∈ range N, normSq (u j) := by
  induction N with
  | zero => simp [storage, lines]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih, phi_step t a ht hs ha u n]

theorem phi_sq (t : Fin q → ℝ) (a : Fin q → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (ha : ∀ i, ‖a i‖ ≤ 1) (u : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ range N, normSq (phi t a u j)) ≤ ∑ j ∈ range N, normSq (u j) := by
  have h : 0 ≤ storage t (lines t a u N) :=
    sum_nonneg (fun i _ => mul_nonneg (ht i) (normSq_nonneg _))
  exact le_trans (le_add_of_nonneg_left h) (phi_balance t a ht hs ha u N)

/-- Polynomial substitution in order of increasing coefficients via Horner's formula. -/
def composePhi (t : Fin q → ℝ) (a : Fin q → ℂ) : List ℂ → ℕ → ℂ
  | [], _ => 0
  | c :: p, n => (if n = 0 then c else 0) + phi t a (composePhi t a p) n

@[simp] theorem composePhi_zero (t : Fin q → ℝ) (a : Fin q → ℂ) (p : List ℂ) :
    composePhi t a p 0 = p.getD 0 0 := by
  cases p <;> simp [composePhi, List.getD_eq_getElem?_getD]

theorem composePhi_sq (t : Fin q → ℝ) (a : Fin q → ℂ) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (ha : ∀ i, ‖a i‖ ≤ 1) (p : List ℂ) (N : ℕ) :
    (∑ j ∈ range N, normSq (composePhi t a p j)) ≤ (p.map normSq).sum := by
  induction p with
  | nil => simp [composePhi]
  | cons c p ih =>
    rw [List.map_cons, List.sum_cons]
    have hsum := (phi_sq t a ht hs ha (composePhi t a p) N).trans ih
    cases N with
    | zero =>
      simp only [sum_range_zero] at *
      exact add_nonneg (normSq_nonneg _) hsum
    | succ n =>
      rw [sum_range_succ'] at hsum ⊢
      simpa [composePhi,add_comm] using (add_le_add_left hsum (normSq c))

theorem composePhi_gap (t : Fin q → ℝ) (a : Fin q → ℂ) (p : List ℂ) (m : ℕ)
    (h : ∀ j : ℕ, j < m → p.getD j 0 = 0) : ∀ j : ℕ, j < m → composePhi t a p j = 0 := by
  induction p generalizing m with
  | nil => simp [composePhi]
  | cons c p ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hc : c = 0 := by simpa [List.getD_eq_getElem?_getD] using h 0 (by omega)
      have hp : ∀ j : ℕ, j < m → p.getD j 0 = 0 := by
        intro j hj
        simpa [List.getD_eq_getElem?_getD] using h (j+1) (by omega)
      intro j hj
      simp [composePhi, hc, phi_gap t a _ m (ih m hp) j hj]

theorem composePhi_initial (t : Fin q → ℝ) (a : Fin q → ℂ) (p : List ℂ) (m : ℕ)
    (h : ∀ j : ℕ, 0 < j → j < m → p.getD j 0 = 0) :
    ∀ j : ℕ, j < m → composePhi t a p j = if j = 0 then p.getD 0 0 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    cases p with
    | nil => simp [composePhi,List.getD_eq_getElem?_getD]
    | cons c p =>
      have hp : ∀ j : ℕ, j < m → p.getD j 0 = 0 := by
        intro j hj
        simpa [List.getD_eq_getElem?_getD] using h (j+1) (by omega) (by omega)
      intro j hj
      simp [composePhi,List.getD_eq_getElem?_getD, phi_gap t a _ m (composePhi_gap t a p m hp) j hj]


theorem mix_jensen (t : Fin q → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (x : Fin q → ℂ) :
    normSq (mix t x) ≤ storage t x := by
  have h := mix_balance t hs x (-mix t x)
  simp only [add_neg_cancel, map_zero, add_zero] at h
  exact le_trans (le_add_of_nonneg_left
    (sum_nonneg (fun i _ => mul_nonneg (ht i) (normSq_nonneg _)))) h.le

theorem average_contract {q r n m : ℕ} (_hm : 0 < m) (a : Fin q → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (b : ℕ → ℝ) (d : ℕ → ℂ)
    (T : Fin r → Fin q → ℝ) (w : Fin r → ℝ)
    (ht : ∀ k i, 0 ≤ T k i) (hs : ∀ k, ∑ i, T k i = 1)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hd : ∀ j ≤ n, d j = ∑ k, (w k : ℂ) * composePhi (T k) a
      ((List.replicate m (0:ℂ)) ++ (List.ofFn fun i : Fin (n+1) => (b i : ℂ))) (m+j)) :
    (∑ j ∈ Finset.range (n+1), ‖d j‖^2) ≤ ∑ j ∈ Finset.range (n+1), (b j)^2 := by
  let p := (List.replicate m (0:ℂ)) ++ (List.ofFn fun i : Fin (n+1) => (b i : ℂ))
  have he : (p.map normSq).sum = ∑ j ∈ Finset.range (n+1), (b j)^2 := by
    simp only [p, List.map_append, List.map_replicate, List.map_ofFn, List.sum_append,
      List.sum_replicate, map_zero, smul_zero, zero_add, List.sum_ofFn, Function.comp_apply,
      normSq_ofReal, ← pow_two]
    exact Fin.sum_univ_eq_sum_range (fun j => (b j)^2) (n+1)
  have hstep (k : Fin r) : (∑ j ∈ range (n+1), normSq (composePhi (T k) a p (m+j))) ≤
      ∑ j ∈ range (n+1), (b j)^2 := by
    have h := composePhi_sq (T k) a (ht k) (hs k) ha p (m+(n+1))
    rw [sum_range_add, he] at h
    exact le_trans (le_add_of_nonneg_left (sum_nonneg (fun i _ => normSq_nonneg _))) h
  calc
    _ ≤ ∑ j ∈ range (n+1), ∑ k, w k * normSq (composePhi (T k) a p (m+j)) := by
      refine sum_le_sum ?_
      intro j hj
      rw [← normSq_eq_norm_sq, hd j (by simp only [mem_range] at hj; omega)]
      exact mix_jensen w hw hw1 (fun k => composePhi (T k) a p (m+j))
    _ = ∑ k, w k * ∑ j ∈ range (n+1), normSq (composePhi (T k) a p (m+j)) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ k, w k * (∑ j ∈ range (n+1), (b j)^2) := by
      exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hstep k) (hw k))
    _ = _ := by rw [← sum_mul, hw1, one_mul]

end
end Sharp
