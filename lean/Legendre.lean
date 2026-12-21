import Base

/-! Orthogonality of the shifted Legendre basis by partial fractions.
The normalization is L n x = P_n(1 - 2x), where P_n(1)=1.
The moment ratio is (n-s)/(s+n+2). Its reflection law avoids factorials.
-/
namespace Sharp
open Finset
noncomputable section

def legCoeff : ℕ → ℕ → ℝ
 | 0, _ => 1
 | n+1, i =>
   if i = n+1 then
     2 * (n+1 : ℝ) * ∑ j ∈ range (n+1), legCoeff n j / ((j:ℝ) - n - 1)
   else legCoeff n i * ((n:ℝ) + i + 1) / ((n:ℝ) - i + 1)

def L (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (n+1), legCoeff n i * x ^ i

theorem L_expansion (n : ℕ) : ∃ a : ℕ → ℝ, ∀ x, L n x = ∑ j ∈ Finset.range (n+1), a j * x ^ j :=
  ⟨legCoeff n, fun _ => rfl⟩

theorem L_cont (n : ℕ) : Continuous (L n) := by
  unfold L
  fun_prop

theorem legCoeff_zero (n : ℕ) : legCoeff n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [legCoeff, ih, div_self, show (n:ℝ)+1 ≠ 0 by positivity]

theorem L_zero (n : ℕ) : L n 0 = 1 := by
  rw [L, sum_range_succ']
  simp [legCoeff_zero]

def legMoment (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), legCoeff n j / (s+j+1)

theorem legMoment_step (n : ℕ) (s : ℝ) (hs : 0 ≤ s ∨ s < -(n:ℝ) - 2) :
    (s+n+2) * legMoment (n+1) s = ((n:ℝ)-s) * legMoment n s := by
  have h : s+(n:ℝ)+2 ≠ 0 := by rcases hs with h|h <;> linarith
  unfold legMoment
  rw [sum_range_succ _ (n+1), mul_add]
  simp only [Nat.cast_add, Nat.cast_one, show s + ((n:ℝ)+1)+1 = s+n+2 by ring]
  rw [mul_div_cancel₀ _ h]
  simp only [legCoeff, if_pos rfl, if_true]
  rw [mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjr : (j:ℝ) ≤ n := by exact_mod_cast hjn
  have h1 : (n:ℝ) - j + 1 ≠ 0 := by linarith
  have h2 : (j:ℝ) - n - 1 ≠ 0 := by linarith
  have h3 : s+j+1 ≠ 0 := by rcases hs with h|h <;> linarith
  rw [if_neg (Nat.ne_of_lt (mem_range.mp hj))]
  field_simp
  ring

theorem legMoment_refl (n : ℕ) (s : ℝ) (hs : (n:ℝ) < s) :
    ((s-n)*(s+n+1)) * (legMoment n s * legMoment n (-s-1)) = -1 := by
  induction n with
  | zero =>
    have h : s > 0 := by simpa using hs
    simp only [legMoment, legCoeff, sum_range_one, Nat.cast_zero, sub_zero, add_zero]
    have h1 : -s-1+1 ≠ 0 := by linarith
    have h2 : s+1 ≠ 0 := by linarith
    field_simp
    ring
  | succ n ih =>
    push_cast at hs ⊢
    specialize ih (by linarith)
    have h1 := legMoment_step n s (Or.inl (by linarith))
    have h2 := legMoment_step n (-s-1) (Or.inr (by linarith))
    calc
      _ = - ((s+n+2) * legMoment (n+1) s) *
         (((-s-1)+n+2) * legMoment (n+1) (-s-1)) := by ring
      _ = _ := by rw [h1,h2]; linarith only [ih]

theorem legMoment_orth (n k : ℕ) (hk : k < n) : legMoment n k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := legMoment_step n k (Or.inl (by positivity))
    have h0 : ((k:ℝ)+n+2) ≠ 0 := by positivity
    apply (mul_eq_zero.mp (show ((k:ℝ)+n+2)*legMoment (n+1) k = 0 from ?_)).resolve_left h0
    rw [h]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|h'
    · rw [ih h', mul_zero]
    · simp [h']

theorem legMoment_norm (n : ℕ) :
    legCoeff n n * legMoment n n = (2 * (n:ℝ)+1)⁻¹ := by
  cases n with
  | zero => simp [legCoeff, legMoment]
  | succ n =>
    have hc : legCoeff (n+1) (n+1) = 2*((n:ℝ)+1)*legMoment n (-((n:ℝ)+1)-1) := by
      rw [legCoeff, if_pos rfl, legMoment]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [show -((n:ℝ)+1)-1+i+1 = i-(n:ℝ)-1 by ring]
    have h := legMoment_step n ((n:ℝ)+1) (Or.inl (by positivity))
    have h' := legMoment_refl n ((n:ℝ)+1) (by linarith)
    rw [hc]
    push_cast
    rw [← one_div, eq_div_iff (by positivity)]
    calc
      _ = (2*((n:ℝ)+1)*legMoment n (-(↑n+1)-1)) *
           ((↑n+1+↑n+2) * legMoment (n+1) (↑n+1)) := by ring
      _ = 1 := by rw [h]; linarith only [h']

theorem L_moment (n k : ℕ) :
    (∫ x in (0:ℝ)..1, L n x * x^k) = legMoment n k := by
  simp only [L, sum_mul, mul_assoc, ←pow_add]
  rw [intervalIntegral.integral_finset_sum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  unfold legMoment
  apply sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
  rw [add_comm (j:ℝ) (k:ℝ), mul_one_div]

theorem L_prod (n k : ℕ) (hk : k ≤ n) :
    (∫ x in (0:ℝ)..1, L n x * L k x) = if n = k then (2 * (n:ℝ) + 1)⁻¹ else 0 := by
  have h (x : ℝ) : L n x * L k x =
      ∑ j ∈ range (k+1), legCoeff k j * (L n x * x^j) := by
    conv => lhs; rhs; unfold L
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  simp only [h]
  rw [intervalIntegral.integral_finset_sum (by
    intros
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((L_cont n).mul (continuous_id.pow _)))]
  simp_rw [intervalIntegral.integral_const_mul, L_moment]
  rw [sum_range_succ, sum_eq_zero (by
    intro j hj
    rw [legMoment_orth n j (lt_of_lt_of_le (mem_range.mp hj) hk), mul_zero]), zero_add]
  split
  · subst k; exact legMoment_norm n
  · rw [legMoment_orth n k (by omega), mul_zero]

theorem L_orth (i j : ℕ) :
    (∫ x in (0:ℝ)..1, L i x * L j x) = if i = j then (2 * (i:ℝ) + 1)⁻¹ else 0 := by
  rcases le_or_gt j i with h|h
  · exact L_prod i j h
  · simp_rw [mul_comm (L i _) (L j _)]
    rw [L_prod j i h.le, if_neg h.ne, if_neg h.ne']

end
end Sharp
#print axioms Sharp.L_orth
