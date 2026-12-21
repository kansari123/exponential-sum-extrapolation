import Core
import Formal
import Division

namespace Sharp
open Polynomial Finset

private theorem nice_combine {R : Type} [CommRing R] [Algebra ℂ R] (z D : R)
    (N : ℕ) (x : ℕ → R) (c : ℕ → ℂ) (s : Finset ℕ)
    (hx : ∀ k ∈ s, nice z D N (x k)) :
    nice z D N (∑ k ∈ s, algebraMap ℂ R (c k) * (x k)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨p, hp, hep⟩ := hx k (mem_insert_self _ _)
    obtain ⟨u, hu, heu⟩ := ih (fun i hi => hx i (mem_insert_of_mem hi))
    refine ⟨C (c k) * p + u, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp) hu)
    · rw [sum_insert hk, hep, heu, map_add, map_mul, aeval_C]
      ring

/-- A finite simplex identity converts the collision predictor into a contractive
interpolant, exactly in every truncated test algebra. -/
theorem assemble (rule : simplexRule) {q n m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hqn : q ≤ n+1) (a : Fin q → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, k < q → (∑ j ∈ Finset.range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k)
    (R : Type) [CommRing R] [Algebra ℂ R] (z : R) (hz : z^(m+n+1)=0) :
    ∃ (d : ℕ → ℂ) (p : Polynomial ℂ),
      (∑ j ∈ Finset.range (n+1), ‖d j‖^2) ≤ (∑ j ∈ Finset.range (n+1), b j ^ 2) ∧
      p.natDegree ≤ m+n-q ∧
      1 - (∑ j ∈ Finset.range (n+1), algebraMap ℂ R (d j) * z^(m+j)) =
      (∏ i, (1 - algebraMap ℂ R (a i) * z)) * Polynomial.aeval z p := by
  let A := fun i : Fin q => geom (algebraMap ℂ R (a i) * z) (m+n+1)
  have hA (i : Fin q) : (1-algebraMap ℂ R (a i)*z)*A i=1 := geom_aux z _ hz (a i)
  obtain ⟨r, T, w, V, ht, hs, hw, hw1, hV, herr⟩ := rule hq z hz a A hA
  let L := List.replicate m (0:ℂ) ++ (List.ofFn fun i : Fin (n+1) => (b i : ℂ))
  let d := fun j : ℕ => ∑ l, (w l : ℂ) * composePhi (T l) a L (m+j)
  have hd := average_contract (n:=n) hm a ha b d T w ht hs hw hw1 (fun _ _ => rfl)
  obtain ⟨c, hc⟩ := shifted_expansion hm hqn b hb
  let D := ∏ i, (1 - algebraMap ℂ R (a i) * z)
  let x := fun k : ℕ => av w (fun l => V l ^ (q+k))
  have hx (k : ℕ) (hk : k ∈ range (m+n-q+1)) : nice z D (m+n-q) (x k) := by
    have hk' := mem_range.mp hk
    obtain ⟨p, hp, hep⟩ := herr k (by omega)
    exact ⟨p, by omega, hep⟩
  obtain ⟨p, hp, hep⟩ := nice_combine z D _ x c _ hx
  refine ⟨d,p,hd,hp,?_⟩
  refine Eq.trans ?_ hep
  have hid (l : Fin r) :
      1 - (∑ j ∈ range (n+1), algebraMap ℂ R (composePhi (T l) a L (m+j)) * z^(m+j)) =
      ∑ k ∈ range (m+n-q+1), algebraMap ℂ R (c k) * (V l)^(q+k) := by
    unfold L
    rw [compose_series z hz a (T l) (hs l) A hA (V l) (hV l) b,
      hc R (1-V l), sub_sub_cancel]
  calc
    _ = ∑ l, algebraMap ℂ R (w l : ℂ) *
        (1 - (∑ j ∈ range (n+1), algebraMap ℂ R (composePhi (T l) a L (m+j)) * z^(m+j))) := by
      simp only [d, map_sum, map_mul, sum_mul, mul_sub, mul_one, sum_sub_distrib,
        weighted_one w hw1, mul_sum, mul_assoc]
      rw [Finset.sum_comm (s := range (n+1))]
    _ = _ := by
      simp only [hid, x, av, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k _
      refine sum_congr rfl ?_
      intro l _
      rw [mul_left_comm]

#print axioms assemble
end Sharp
