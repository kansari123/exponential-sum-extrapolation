import Base
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology

open Set MeasureTheory Filter
namespace Sharp

/-- Finite-dimensional compactness of a convex hull, from Carathéodory's theorem. -/
private theorem compact_hull {d : ℕ} (s : Set (Fin d → ℝ)) (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let C (n : ℕ) := (fun p : (Fin n → ℝ) × (Fin n → Fin d → ℝ) => ∑ i, p.1 i • p.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ {z : Fin n → Fin d → ℝ | ∀ i, z i ∈ s})
  have hc (n : ℕ) : IsCompact (C n) := by
    have hpi : IsCompact { z : Fin n → Fin d → ℝ | ∀ i, z i ∈ s} :=
      isCompact_pi_infinite (s := fun _ : Fin n => s) (fun _ => hs)
    exact ((isCompact_stdSimplex _).prod hpi).image (by fun_prop)
  have he : convexHull ℝ s = ⋃ n ∈ Set.Iic (d+1), C n := by
    ext y
    simp only [mem_iUnion, exists_prop, mem_Iic]
    constructor
    · intro hy
      obtain ⟨ι, fi, z, w, hz, hlin, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
      have hk : Fintype.card ι ≤ d + 1 := by
        rcases isEmpty_or_nonempty ι with h|h₀
        · simp
        obtain ⟨i₀⟩ := h₀
        have hdim := ((affineIndependent_iff_linearIndependent_vsub ℝ z i₀).mp hlin).fintype_card_le_finrank
        rw [Module.finrank_pi,Fintype.card_fin] at hdim
        have card_eq : Fintype.card {i // i ≠ i₀} = Fintype.card ι - 1 := by
          simp
        omega
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, hk, ⟨(w ∘ e, z ∘ e), ?_, ?_⟩⟩
      · exact ⟨⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hw1⟩,fun i => hz (mem_range_self (e i))⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hsum
    · rintro ⟨n, _, ⟨⟨w,z⟩, hwz, rfl⟩⟩
      exact mem_convexHull_of_exists_fintype w z hwz.1.1 hwz.1.2 hwz.2 rfl
  rw [he]
  exact (Set.finite_Iic _).isCompact_biUnion (fun n _ => hc n)

/-- The Lebesgue moments on [0,1] have a common, finite nonnegative quadrature rule. -/
theorem quadrature (D : ℕ) : ∃ (r : ℕ) (x w : Fin r → ℝ),
    (∀ k, 0 ≤ x k ∧ x k ≤ 1) ∧ (∀ k, 0 ≤ w k) ∧
    (∀ i : ℕ, i ≤ D → (∑ k, w k * x k ^ i) * ((i:ℝ)+1) = 1) := by
  let F (x : ℝ) (i : Fin (D+1)) := x^(i:ℕ)
  have hF : Continuous F := by unfold F; fun_prop
  let s := F '' Icc 0 1
  have hc : IsClosed (convexHull ℝ s) := (compact_hull _ (isCompact_Icc.image hF)).isClosed
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.restrict_apply_univ, Real.volume_Ioc]⟩
  have hf : Integrable F μ := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmem : (∫ x, F x ∂μ) ∈ convexHull ℝ s := by
    refine (convex_convexHull ℝ s).integral_mem hc ?_ hf
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=1))] with x hx
    exact subset_convexHull ℝ _ ⟨x, Ioc_subset_Icc_self hx, rfl⟩
  obtain ⟨ι, fi, w, z, hw, _, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  change ∀ k, ∃ x ∈ Icc (0:ℝ) 1, F x = z k at hz
  choose x hx hz' using hz
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, x ∘ e, w ∘ e, fun k => hx (e k), fun k => hw (e k), ?_⟩
  intro i hi
  let j : Fin (D+1) := ⟨i,by omega⟩
  have hsum := congrFun he j
  have hint : (∫ x, F x ∂μ) j = ∫ x, x^i ∂μ :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℝ) j).integral_comp_comm hf).symm
  rw [Finset.sum_apply, hint] at hsum
  simp_rw [Pi.smul_apply, smul_eq_mul, ← hz'] at hsum
  change (∑ k, w k * x k ^ i) = ∫ x in Ioc (0:ℝ) 1, x^i at hsum
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), integral_pow] at hsum
  rw [show (∑ k, (w ∘ e) k * (x ∘ e) k ^ i) = ∑ k, w k * x k ^ i from
        e.sum_comp (fun k => w k * x k ^ i), hsum, div_mul_cancel₀ _ (by positivity)]
  simp

#print axioms quadrature
end Sharp
