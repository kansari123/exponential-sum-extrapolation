import Base
import Mathlib.Algebra.Polynomial.Div

namespace Sharp
open Polynomial Finset

/-- A factorization valid in every nilpotent test algebra lifts to a polynomial identity
when both sides have degree strictly below the truncation. Evaluating at the roots
of the first factor yields exact interpolation with the same energy bound. -/
theorem lifting {q n m : ℕ} (hm : 0 < m) (hqn : q ≤ n+1)
    (a : Fin q → ℂ) (C : ℝ)
    (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (z : R), z^(m+n+1)=0 →
      ∃ (d : ℕ → ℂ) (p : Polynomial ℂ),
        (∑ j ∈ Finset.range (n+1), ‖d j‖^2) ≤ C ∧ p.natDegree ≤ m+n-q ∧
        1 - (∑ j ∈ Finset.range (n+1), algebraMap ℂ R (d j) * z^(m+j)) =
        (∏ i, (1 - algebraMap ℂ R (a i) * z)) * Polynomial.aeval z p)
    (ξ : Fin q → ℂ) (hξ : ∀ i, a i * ξ i = 1) :
    ∃ d : ℕ → ℂ, (∑ j ∈ Finset.range (n+1), ‖d j‖^2) ≤ C ∧
      ∀ i, ∑ j ∈ Finset.range (n+1), d j * (ξ i)^(m+j) = 1 := by
  let I : Ideal (Polynomial ℂ) := Ideal.span {X^(m+n+1)}
  let f : Polynomial ℂ →ₐ[ℂ] (Polynomial ℂ ⧸ I) := Ideal.Quotient.mkₐ ℂ I
  have hzero : (f X)^(m+n+1) = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨d,p,hd,hp,he⟩ := h _ (f X) hzero
  let P : Polynomial ℂ := 1 - ∑ j ∈ Finset.range (n+1), Polynomial.C (d j) * X^(m+j)
  let Q : Polynomial ℂ := ∏ i, (1 - Polynomial.C (a i) * X)
  have hfC : ∀ x : ℂ, f (Polynomial.C x) = algebraMap ℂ (Polynomial ℂ ⧸ I) x :=
    fun x => f.commutes x
  have hPQ : f (P-Q*p) = 0 := by
    rw [map_sub, sub_eq_zero]
    simp only [P,Q,map_mul,map_sum,map_prod,map_sub,map_one,map_pow,hfC]
    rw [aeval_algHom_apply f, aeval_X_left] at he
    exact he
  have hDiv : (X : Polynomial ℂ)^(m+n+1) ∣ P-Q*p :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp hPQ)
  have hP : P.natDegree ≤ m+n := by
    apply (natDegree_sub_le _ _).trans
    refine max_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_)
    intro j hj
    have hle := Finset.mem_range.mp hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hQ : Q.natDegree ≤ q := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin q, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        apply (natDegree_sub_le _ _).trans
        exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
      _ = q := by simp
  have hdeg : (P - Q*p).natDegree ≤ m+n := by
    apply (natDegree_sub_le _ _).trans
    exact max_le hP (natDegree_mul_le.trans (by omega))
  have heq : P = Q*p := by
    apply sub_eq_zero.mp
    refine Classical.byContradiction ?_
    intro hne
    have hlo := natDegree_le_of_dvd hDiv hne
    rw [natDegree_X_pow] at hlo
    omega
  refine ⟨d, hd, ?_⟩
  intro i
  have hz : (∏ l : Fin q, (1-a l*ξ i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hξ, sub_self])
  have heval := congrArg (Polynomial.aeval (ξ i) : Polynomial ℂ →ₐ[ℂ] ℂ) heq
  simp only [P,Q,map_mul,map_sum,map_prod,map_sub,map_one,map_pow,aeval_X,
    aeval_C,show ∀ x : ℂ, algebraMap ℂ ℂ x = x from fun _ => rfl,hz,zero_mul] at heval
  exact (sub_eq_zero.mp heval).symm
#print axioms lifting
end Sharp
