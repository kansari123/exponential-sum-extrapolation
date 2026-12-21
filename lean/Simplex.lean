import Beta
import Core
import Quadrature
import RecStep
namespace Sharp
open Polynomial
variable {R : Type} [CommRing R]

/-- In the truncated ring the affine inverse is a polynomial of bounded degree. -/
theorem beta_exists {N : ℕ} {a b z : R}
    (hz : z^(N+1)=0) (ha : ∃ y, 1-a=z*y) (hb : ∃ y, 1-b=z*y) :
    ∃ V : R[X], (C b + X*C (a-b))*V=1 ∧ V.natDegree ≤ N := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  let p := 1 - (C b + X*C (a-b))
  have hzero : p^(N+1) = 0 := by
    have h : p = C z * (C v - X*C (v-u)) := by
      unfold p
      rw [map_sub, map_sub]
      have hu' := congrArg C hu
      have hv' := congrArg C hv
      rw [map_sub, map_one, map_mul] at hu' hv'
      calc
        _ = (1-C b) - X * ((1-C b) - (1-C a)) := by ring
        _ = _ := by rw [hv',hu']; ring
    rw [h, mul_pow, ← map_pow, hz, map_zero, zero_mul]
  have hdeg : p.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  refine ⟨∑ j ∈ Finset.range (N+1), p^j, ?_, ?_⟩
  · have h := mul_neg_geom_sum p (N+1)
    rw [hzero, sub_zero, show 1-p = C b + X*C (a-b) from sub_sub_cancel _ _] at h
    exact h
  · refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hdeg).trans ?_)
    rw [Nat.mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

open Finset
noncomputable section

variable [Algebra ℂ R] {q r s N : ℕ}

private theorem pole_close {z A : R} {a : ℂ}
    (ha : (1-algebraMap ℂ R a*z)*A = 1) :
    ∃ y, 1-A = z*y := by
  refine ⟨-(algebraMap ℂ R a*A), ?_⟩
  calc
    1 - A = (1-algebraMap ℂ R a*z)*A - A := by rw [ha]
    _ = _ := by ring

private theorem av_close {z : R} (a : Fin q → ℂ) (A : Fin q → R)
    (ha : ∀ i, (1-algebraMap ℂ R (a i)*z)*A i = 1)
    (T : Fin q → ℝ) (hT : ∑ i, T i = 1) :
    ∃ y, 1-av T A = z*y := by
  choose y hy using fun i => pole_close (ha i)
  have hone : ∑ i, algebraMap ℂ R (T i : ℂ) = 1 := by
    rw [← map_sum, ← Complex.ofReal_sum, hT, Complex.ofReal_one, map_one]
  refine ⟨av T y, ?_⟩
  unfold av
  rw [← hone, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← mul_one_sub, hy]
  ring

private def extendT (t : ℝ) (T : Fin q → ℝ) : Fin (q+1) → ℝ :=
  Fin.cons (1-t) (fun i => t*T i)

private theorem extendT_pos {t : ℝ} {T : Fin q → ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hT : ∀ i, 0 ≤ T i) (i) : 0 ≤ extendT t T i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [extendT] using sub_nonneg.mpr ht.2
  · simpa [extendT] using mul_nonneg ht.1 (hT j)

private theorem extendT_one (t : ℝ) (T : Fin q → ℝ) (hT : ∑ i, T i = 1) :
    ∑ i, extendT t T i = 1 := by
  simp only [Fin.sum_univ_succ, extendT, Fin.cons_zero, Fin.cons_succ, ← mul_sum, hT]
  ring

private theorem extendT_av (t : ℝ) (T : Fin q → ℝ) (A : Fin (q+1) → R) :
    av (extendT t T) A = A 0 + algebraMap ℂ R (t:ℂ)*(av T (fun i => A i.succ) - A 0) := by
  unfold av
  rw [Fin.sum_univ_succ]
  simp only [extendT, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, map_sub, map_one, map_mul, mul_assoc, ← mul_sum]
  ring

private theorem prod_sum_one (w : Fin r → ℝ) (v : Fin s → ℝ) (hw : ∑ i, w i = 1)
    (hv : ∑ i, v i = 1) :
    ∑ m : Fin (r*s), w (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2 = 1 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, ← mul_sum, hv, mul_one, hw]

private theorem av_prod (w : Fin r → ℝ) (v : Fin s → ℝ) (F : Fin r → Fin s → R) :
    av (fun m : Fin (r*s) => w (finProdFinEquiv.symm m).1 * v (finProdFinEquiv.symm m).2)
      (fun m => F (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) =
      av w (fun i => av v (F i)) := by
  unfold av
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Complex.ofReal_mul, map_mul, mul_assoc, mul_sum]

private theorem single_cert (N : ℕ) (z : R) (a : Fin 1 → ℂ) (A : Fin 1 → R)
    (ha : ∀ i, (1-algebraMap ℂ R (a i)*z)*A i=1) :
    ∃ (r : ℕ) (T : Fin r → Fin 1 → ℝ) (w : Fin r → ℝ) (V : Fin r → R),
      cert N z a A T w V := by
  refine ⟨1, fun _ _ => 1, fun _ => 1, fun _ => 1-algebraMap ℂ R (a 0)*z,
    fun _ _ => zero_le_one, by simp, fun _ => zero_le_one, by simp, ?_, ?_⟩
  · intro l
    simpa [av, mul_comm] using ha 0
  · intro k _
    refine ⟨(1-C (a 0)*X)^k, ?_, ?_⟩
    · have hd : (1-C (a 0)*X).natDegree ≤ 1 := by
        exact (natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans natDegree_X_le))
      exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hd).trans (by simp))
    · simp [av, Fin.prod_univ_one, pow_add]


private theorem weight_one {s : ℕ} (hq : 0 < q) (x c : Fin s → ℝ)
    (h : ∀ j : ℕ, j ≤ (q+N+2)*(N+2) → (∑ l, c l * x l ^ j) * ((j:ℝ)+1) = 1) :
    (∑ l, (q:ℝ)*c l*x l^(q-1)) = 1 := by
  have h₀ := h (q-1) ((Nat.sub_le q 1).trans (by nlinarith))
  rw [Nat.cast_pred hq, sub_add_cancel, mul_comm] at h₀
  simp only [mul_assoc, ← mul_sum]
  exact h₀

/-- Positive finite simplex averages, exact to the desired truncation order.
One new pole is introduced at each step with a beta-distributed mixing weight. -/
theorem simplex : simplexRule := by
  intro R _ _ N q hq z hz a A ha
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : q = 0
    · subst q
      exact single_cert N z a A ha
    have hq' : 0 < q := Nat.pos_of_ne_zero h
    let a' : Fin q → ℂ := fun i => a i.succ
    let A' : Fin q → R := fun i => A i.succ
    have ha' : ∀ i, (1-algebraMap ℂ R (a' i)*z)*A' i=1 := fun i => ha i.succ
    obtain ⟨r,T,w,V,hT,hT1,hw,hw1,hV,hp⟩ := ih hq' a' A' ha'
    let B := fun i => av (T i) A'
    choose U hu hd using fun i =>
      beta_exists hz (av_close a' A' ha' (T i) (hT1 i)) (pole_close (ha 0))
    obtain ⟨s,x,c,hx,hc,hquad⟩ := quadrature ((q+N+2)*(N+2))
    let v := fun j => (q:ℝ)*c j*x j^(q-1)
    have hv (j) : 0 ≤ v j := mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hc j)) (pow_nonneg (hx j).1 _)
    have hv1 : ∑ j, v j = 1 := weight_one hq' x c hquad
    let e : Fin (r*s) ≃ Fin r × Fin s := finProdFinEquiv.symm
    let W := fun i j => (U i).eval (algebraMap ℂ R (x j:ℂ))
    refine ⟨r*s, fun m => extendT (x (e m).2) (T (e m).1),
      fun m => w (e m).1 * v (e m).2,
      fun m => W (e m).1 (e m).2,
      fun m => extendT_pos (hx _) (hT _),
      fun m => extendT_one _ _ (hT1 _),
      fun m => mul_nonneg (hw _) (hv _),
      prod_sum_one w v hw1 hv1, ?_, ?_⟩
    · intro m
      rw [extendT_av]
      have hf := congrArg (Polynomial.eval (algebraMap ℂ R (x (e m).2:ℂ))) (hu (e m).1)
      simp only [eval_mul, eval_add, eval_C, eval_X, eval_one] at hf
      exact hf
    · intro k hk
      rw [Fin.prod_univ_succ, av_prod w v (fun i j => W i j ^ (q+1+k))]
      exact rec_step hq' _ z (A 0) (a 0) (ha 0) w B V hV hp U hu hd x c hquad k hk

end
end Sharp
#print axioms Sharp.simplex
