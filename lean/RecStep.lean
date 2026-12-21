import Core
import Beta
namespace Sharp
open Polynomial Finset

section
variable {R : Type} [CommRing R] [Algebra ℂ R] {z D b : R} {k : ℕ}

private theorem nice_sum {u v : R} (hu : nice z D k u) (hv : nice z D k v) :
    nice z D k (u + v) := by
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨t,ht,rfl⟩ := hv
  exact ⟨p+t, (natDegree_add_le p t).trans (max_le hp ht), by rw [map_add, mul_add]⟩

private theorem nice_scale {u : R} (hu : nice z D k u) (c : ℂ) :
    nice z D k (algebraMap ℂ R c * u) := by
  obtain ⟨p,hp,rfl⟩ := hu
  exact ⟨C c * p, (natDegree_C_mul_le c p).trans hp, by rw [map_mul, aeval_C, mul_left_comm]⟩

private theorem nice_nat {u : R} (hu : nice z D k u) (c : ℕ) :
    nice z D k ((c : R) * u) := by
  simpa only [map_natCast] using nice_scale hu (c : ℂ)

private theorem nice_prev {u : R} {a : ℂ}
    (hu : nice z ((1-algebraMap ℂ R a*z)*D) k u) :
    nice z D (k+1) u := by
  obtain ⟨p,hp,rfl⟩ := hu
  refine ⟨p * (1 - C a * X), natDegree_mul_le.trans (Nat.add_le_add hp ?_), ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  · rw [map_mul, map_sub, map_one, map_mul, aeval_C, aeval_X]
    ring

private theorem nice_div {u : R} {q : ℕ} (hq : q > 0) {e : R} (hb : e*b=1)
    (hu : nice z D k (((q:R)+k)*b*u)) :
    nice z (e*D) k u := by
  have hn : (q:ℂ) + (k:ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  let c := algebraMap ℂ R ((q:ℂ) + (k:ℂ))⁻¹
  have hc : c * ((q:R)+k) = 1 := by
    unfold c
    rw [← map_natCast (algebraMap ℂ R) q, ← map_natCast (algebraMap ℂ R) k,
      ← map_add, ← map_mul, inv_mul_cancel₀ hn, map_one]
  obtain ⟨p,hp,he⟩ := nice_scale hu ((q:ℂ) + (k:ℂ))⁻¹
  refine ⟨p,hp,?_⟩
  rw [mul_assoc e D, ← he]
  change u = e * (c * (((q:R)+k)*b*u))
  rw [← mul_assoc c, ← mul_assoc c, hc, one_mul, ← mul_assoc, hb, one_mul]

private theorem step_weight {s : ℕ} (q : ℕ) (x c : Fin s → ℝ) (f : Fin s → R) :
    av (fun l => (q:ℝ)*c l*x l ^(q-1)) f =
    (q:R) * (∑ l, algebraMap ℂ R ((c l * x l ^ (q-1) : ℝ) : ℂ) * f l) := by
  simp only [av, mul_assoc, Complex.ofReal_mul, Complex.ofReal_natCast,
    map_mul, map_natCast, Finset.mul_sum]

end

theorem rec_step {R : Type} [CommRing R] [Algebra ℂ R] {N r s q : ℕ}
 (hq : 0 < q) (D z b : R) (a : ℂ) (hb : (1-algebraMap ℂ R a*z)*b=1)
 (w : Fin r → ℝ) (A V : Fin r → R) (hV : ∀ i, A i * V i=1)
 (hp : ∀ k ≤ N, nice z D k (av w (fun i => V i ^ (q+k))))
 (U : Fin r → Polynomial R)
 (hu : ∀ i, (Polynomial.C b + Polynomial.X * Polynomial.C (A i-b))*U i=1)
 (hd : ∀ i, (U i).natDegree ≤ N)
 (x c : Fin s → ℝ)
 (hqdr : ∀ j : ℕ, j ≤ (q+N+2)*(N+2) → (∑ l, c l * x l ^ j) * ((j:ℝ)+1) = 1) :
 ∀ k ≤ N, nice z ((1-algebraMap ℂ R a*z)*D) k
 (av w (fun i => av (fun l => (q:ℝ)*c l*x l ^(q-1)) (fun l =>
 ((U i).eval (algebraMap ℂ R (x l : ℂ)))^(q+1+k)))) := by
  have heval (i : Fin r) : (U i).eval 1 = V i := by
    apply inv_unique _ (hV i)
    have hh := congrArg (Polynomial.eval 1) (hu i)
    simpa only [eval_mul, eval_add, eval_C, eval_X, one_mul, add_sub_cancel, eval_one] using hh
  let F (m : ℕ) (i : Fin r) := av (fun l => (q:ℝ)*c l*x l ^(q-1)) (fun l =>
    ((U i).eval (algebraMap ℂ R (x l : ℂ)))^m)
  let H (m : ℕ) := av w (F m)
  have hrec (k : ℕ) (hk : k ≤ N) :
      ((q:R)+k)*b*H (q+k+1) =
        (q:R) * av w (fun i => V i ^ (q+k)) + (k:R)*H (q+k) := by
    have hi (i : Fin r) : ((q:R)+k)*b*F (q+k+1) i =
        (q:R)*V i ^ (q+k) + (k:R)*F (q+k) i := by
      have h := beta_rec (k:=k) hq (A i) b (U i) (hu i) (hd i) x c
        (fun j hj => hqdr j (hj.trans (Nat.mul_le_mul_right _ (by omega))))
      unfold F
      rw [step_weight, step_weight, mul_left_comm, h, heval]
      ring
    unfold H
    simp only [av, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, hi]
    ring
  intro k
  rw [Nat.add_right_comm q 1 k]
  change k ≤ N → nice z ((1-algebraMap ℂ R a*z)*D) k (H (q+k+1))
  induction k with
  | zero =>
    intro hk
    apply nice_div hq hb
    rw [hrec 0 hk, Nat.cast_zero, zero_mul, add_zero]
    exact nice_nat (hp 0 hk) q
  | succ k ih =>
    intro hk
    apply nice_div hq hb
    rw [hrec _ hk]
    apply nice_sum (nice_nat (hp _ hk) q)
    exact nice_nat (nice_prev (ih (by omega))) (k+1)
end Sharp

#print axioms Sharp.rec_step
