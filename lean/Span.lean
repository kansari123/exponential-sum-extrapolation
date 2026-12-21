import Base

/-!
An orthonormal family of q real polynomials of degree below q spans the
monomials of degree below q. Therefore a sampling identity on the given
family reproduces the unscaled discrete moments.
-/

open Finset
namespace Sharp
noncomputable section

variable {q : ℕ}

theorem combo_coeffs (B : Fin q → ℝ → ℝ)
    (hex : ∀ i, ∃ a : Fin q → ℝ, ∀ x, B i x = ∑ j : Fin q, a j * x ^ (j:ℕ))
    (u : Fin q → ℝ) :
    ∃ a : Fin q → ℝ, ∀ x, (∑ i, u i * B i x) = ∑ j : Fin q, a j * x ^ (j:ℕ) := by
  choose a ha using hex
  refine ⟨fun j => ∑ i, u i * a i j, ?_⟩
  intro x
  simp_rw [ha, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem combo_integral (B : Fin q → ℝ → ℝ)
    (hB : ∀ i, Continuous (B i))
    (ho : ∀ i j, (∫ x in (0:ℝ)..1, B i x * B j x) = if i = j then 1 else 0)
    (u : Fin q → ℝ) (j : Fin q) :
    (∫ x in (0:ℝ)..1, (∑ i, u i * B i x) * B j x) = u j := by
  simp_rw [sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finset_sum
    (f := fun i x => u i * (B i x * B j x))]
  · simp_rw [intervalIntegral.integral_const_mul, ho]
    simp [mul_ite]
  · intro i _
    exact (continuous_const.mul ((hB i).mul (hB j))).intervalIntegrable _ _

theorem span_monomial (B : Fin q → ℝ → ℝ)
    (hB : ∀ i, Continuous (B i))
    (ho : ∀ i j, (∫ x in (0:ℝ)..1, B i x * B j x) = if i = j then 1 else 0)
    (hex : ∀ i, ∃ a : Fin q → ℝ, ∀ x, B i x = ∑ j : Fin q, a j * x ^ (j:ℕ))
    (k : Fin q) :
    ∃ u : Fin q → ℝ, ∀ x : ℝ, (∑ i, u i * B i x) = x ^ (k:ℕ) := by
  choose a ha using hex
  let A : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun u j => ∑ i, u i * a i j
      map_add' := by intro x y; ext j; simp [add_mul, sum_add_distrib]
      map_smul' := by intro r x; ext j; simp [mul_assoc, mul_sum] }
  have hA (u : Fin q → ℝ) (x : ℝ) :
      (∑ i, u i * B i x) = ∑ j : Fin q, A u j * x ^ (j:ℕ) := by
    change _ = ∑ j : Fin q, (∑ i, u i * a i j) * x ^ (j:ℕ)
    simp_rw [ha, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have hinj : Function.Injective A := by
    intro u v huv
    ext j
    rw [← combo_integral B hB ho u j, ← combo_integral B hB ho v j]
    simp_rw [hA, huv]
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun j => if j = k then 1 else 0)
  refine ⟨u, ?_⟩
  intro x
  rw [hA, hu]
  simp [ite_mul]

theorem span_moments (B : Fin q → ℝ → ℝ)
    (hB : ∀ i, Continuous (B i))
    (ho : ∀ i j, (∫ x in (0:ℝ)..1, B i x * B j x) = if i = j then 1 else 0)
    (hex : ∀ i, ∃ a : Fin q → ℝ, ∀ x, B i x = ∑ j : Fin q, a j * x ^ (j:ℕ))
    (n m : ℕ) (hn : 0 < n) (b : ℕ → ℝ)
    (hb : ∀ i, (∑ j ∈ Finset.range (n+1), b j * B i (j / (n:ℝ))) = B i (-(m:ℝ) / (n:ℝ)))
    (k : ℕ) (hk : k < q) :
    (∑ j ∈ Finset.range (n+1), b j * (j:ℝ)^k) = (-(m:ℝ))^k := by
  obtain ⟨u, hu⟩ := span_monomial B hB ho hex ⟨k, hk⟩
  have hp : (∑ j ∈ Finset.range (n+1), b j * ((j:ℝ) / (n:ℝ))^k) =
      (-(m:ℝ) / (n:ℝ))^k := by
    change ∀ x : ℝ, (∑ i, u i * B i x) = x ^ k at hu
    simp_rw [← hu, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← hb, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [div_pow, ← mul_div_assoc, ← sum_div] at hp
  exact (div_left_inj' (pow_ne_zero k (by positivity : (n : ℝ) ≠ 0))).mp hp

end
end Sharp
#print axioms Sharp.span_moments
