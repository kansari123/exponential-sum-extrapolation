import Filter

/-! The delay-line realization in Filter.lean agrees coefficient by coefficient
with the rational substitution used in the averaging argument, modulo every
positive power of z. The statement works over arbitrary commutative ℂ-algebras. -/
noncomputable section
open Finset Complex
namespace Sharp
variable {R : Type*} [CommRing R] [Algebra ℂ R] {q N : ℕ}

def pref (z : R) (N : ℕ) (u : ℕ → ℂ) : R :=
  ∑ j ∈ range N, algebraMap ℂ R (u j) * z ^ j

def geom (z : R) (N : ℕ) : R :=
  ∑ j ∈ range N, z ^ j

def den (z : R) (N : ℕ) (t : Fin q → ℝ) (a : Fin q → ℂ) : R :=
  ∑ j, algebraMap ℂ R (t j : ℂ) * geom (algebraMap ℂ R (a j) * z) N

def hornerAt (z : R) : List ℂ → R
  | [] => 0
  | c::p => algebraMap ℂ R c + z * hornerAt z p

lemma pref_const_add (z : R) (N : ℕ) (hN : 0 < N) (u : ℕ → ℂ) (c : ℂ) :
    pref z N (fun j => (if j = 0 then c else 0) + u j) =
    algebraMap ℂ R c + pref z N u := by
  simp only [pref, map_add, add_mul, sum_add_distrib, apply_ite (algebraMap ℂ R), map_zero, ite_mul, zero_mul]
  simp [hN]

lemma pref_shift (z : R) (N : ℕ) (hN : 0 < N) (hz : z^N = 0)
    (u : ℕ → ℂ) (hu : u 0 = 0) :
    pref z N u = z * pref z N (fun j => u (j+1)) := by
  cases N with
  | zero => omega
  | succ n =>
    unfold pref
    rw [sum_range_succ', mul_sum, sum_range_succ (fun j => z * _)]
    simp only [hu, map_zero, zero_mul, add_zero]
    have hend : z * (algebraMap ℂ R (u (n+1)) * z ^ n) = 0 := by
      rw [mul_left_comm, ← pow_succ', hz, mul_zero]
    simp only [hend, add_zero]
    refine sum_congr rfl ?_
    intro i _
    rw [pow_succ', mul_left_comm]

lemma pref_lines (z : R) (N : ℕ) (hN : 0 < N) (hz : z^N = 0)
    (t : Fin q → ℝ) (a : Fin q → ℂ) (u : ℕ → ℂ) (i : Fin q) :
    pref z N (fun j => lines t a u j i) =
      (algebraMap ℂ R (a i) * z) *
       (pref z N (fun j => lines t a u j i) + (pref z N u - pref z N (phi t a u))) := by
  refine (pref_shift z N hN hz (fun j => lines t a u j i) (by simp [lines])).trans ?_
  simp only [pref, lines, phi, map_mul, map_add, map_sub]
  rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  ring

lemma pref_mix (z : R) (N : ℕ)
    (t : Fin q → ℝ) (a : Fin q → ℂ) (u : ℕ → ℂ) :
    pref z N (phi t a u) =
      ∑ i, algebraMap ℂ R (t i : ℂ) * pref z N (fun j => lines t a u j i) := by
  simp only [pref, phi, mix, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

lemma weighted_one (t : Fin q → ℝ) (hs : ∑ i, t i = 1) :
    ∑ i, algebraMap ℂ R (t i : ℂ) = 1 := by
  rw [← map_sum, ← ofReal_sum, hs, ofReal_one, map_one]

theorem phi_series (z : R) (N : ℕ) (hN : 0 < N) (hz : z^N = 0)
    (t : Fin q → ℝ) (a : Fin q → ℂ) (hs : ∑ i, t i = 1)
    (A : Fin q → R) (hA : ∀ i, (1-algebraMap ℂ R (a i)*z)*A i=1)
    (V : R) (hV : (∑ i, algebraMap ℂ R (t i : ℂ)*A i)*V=1) (u : ℕ → ℂ) :
    pref z N (phi t a u) = (1 - V) * pref z N u := by
  let D := pref z N u - pref z N (phi t a u)
  have hlin (i : Fin q) :
      A i * D = pref z N (fun j => lines t a u j i) + D := by
    have hl : pref z N (fun j => lines t a u j i) =
      (algebraMap ℂ R (a i) * z) * (pref z N (fun j => lines t a u j i) + D) :=
        pref_lines z N hN hz t a u i
    have he : D = (1 - algebraMap ℂ R (a i) * z) *
        (pref z N (fun j => lines t a u j i) + D) := by
      rw [sub_mul, one_mul, ← hl, add_sub_cancel_left]
    exact (congrArg (fun r => A i * r) he).trans <| by
      rw [← mul_assoc, mul_comm (A i), hA i, one_mul]
  have hu : (∑ i, algebraMap ℂ R (t i : ℂ)* A i) * D = pref z N u := by
    rw [sum_mul]
    simp_rw [mul_assoc, hlin, mul_add, sum_add_distrib]
    rw [← sum_mul, weighted_one t hs, one_mul, ← pref_mix]
    dsimp [D]; ring
  have hd : D = V * pref z N u := by
    rw [← hu, ← mul_assoc, mul_comm V, hV, one_mul]
  rw [sub_mul, one_mul, ← hd]
  dsimp [D]
  ring

theorem composePhi_series (z : R) (N : ℕ) (hN : 0 < N) (hz : z^N = 0)
    (t : Fin q → ℝ) (a : Fin q → ℂ) (hs : ∑ i, t i = 1)
    (A : Fin q → R) (hA : ∀ i, (1-algebraMap ℂ R (a i)*z)*A i=1)
    (V : R) (hV : (∑ i, algebraMap ℂ R (t i : ℂ)*A i)*V=1) (p : List ℂ) :
    pref z N (composePhi t a p) = hornerAt (1 - V) p := by
  induction p with
  | nil => simp [pref, composePhi, hornerAt]
  | cons c p ih =>
    change pref z N (fun i => (if i = 0 then c else 0) + phi t a (composePhi t a p) i) = _
    rw [pref_const_add z N hN, phi_series z N hN hz t a hs A hA V hV, ih, hornerAt]

lemma horner_pad (z : R) (m : ℕ) (c : List ℂ) :
    hornerAt z ((List.replicate m (0:ℂ)) ++ c) = z^m * hornerAt z c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, hornerAt, map_zero, zero_add, ih, pow_succ', mul_assoc]

lemma horner_list (z : R) (n : ℕ) (b : ℕ → ℝ) :
    hornerAt z (List.ofFn fun i : Fin n => (b i : ℂ)) =
      ∑ j ∈ range n, algebraMap ℂ R (b j : ℂ) * z^j := by
  induction n generalizing b with
  | zero => simp [hornerAt]
  | succ n ih =>
    rw [List.ofFn_succ, hornerAt, sum_range_succ']
    change algebraMap ℂ R (b 0 : ℂ) +
      z * hornerAt z (List.ofFn fun i : Fin n => (b (i.val+1) : ℂ)) = _
    rw [ih (fun k => b (k+1)), mul_sum, pow_zero, mul_one, add_comm]
    refine congrArg (fun x => x + algebraMap ℂ R (b 0 : ℂ)) (sum_congr rfl ?_)
    intro j _
    rw [pow_succ', mul_left_comm]

theorem compose_series {q n m : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (z : R) (hz : z^(m+n+1)=0) (a : Fin q → ℂ) (t : Fin q → ℝ) (hs : ∑ i, t i = 1)
    (A : Fin q → R) (hA : ∀ i, (1-algebraMap ℂ R (a i)*z)*A i=1)
    (V : R) (hV : (∑ i, algebraMap ℂ R (t i : ℂ)*A i)*V=1) (b : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n+1), algebraMap ℂ R (composePhi t a
      ((List.replicate m (0:ℂ)) ++ (List.ofFn fun i : Fin (n+1) => (b i : ℂ))) (m+j)) * z^(m+j)) =
    ∑ j ∈ Finset.range (n+1), algebraMap ℂ R (b j : ℂ) * (1-V)^(m+j) := by
  let p := ((List.replicate m (0:ℂ)) ++ (List.ofFn fun i : Fin (n+1) => (b i : ℂ)))
  have hp : ∀ j : ℕ, j < m → p.getD j 0 = 0 := by
    intro j hj
    unfold p
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj),
      List.getElem?_replicate, if_pos hj]
    rfl
  have hzero : (∑ j ∈ range m, algebraMap ℂ R (composePhi t a p j) * z ^ j) = 0 := by
    refine sum_eq_zero ?_
    intro j hj
    rw [composePhi_gap t a p m hp j (mem_range.mp hj), map_zero, zero_mul]
  have h := composePhi_series z _ (by exact Nat.succ_pos (m+n)) hz t a hs A hA V hV p
  rw [pref, Nat.add_assoc m n 1, sum_range_add, hzero, zero_add] at h
  refine h.trans ?_
  unfold p
  rw [horner_pad, horner_list, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [pow_add, mul_left_comm]

end Sharp

namespace Sharp
open Finset Complex

lemma geom_aux {R : Type} [CommRing R] [Algebra ℂ R] (z : R) (N : ℕ) (hz : z^N = 0) (a : ℂ) :
    (1 - algebraMap ℂ R a * z) * geom (algebraMap ℂ R a * z) N = 1 := by
  rw [geom, mul_comm, geom_sum_mul_neg, mul_pow, hz, mul_zero, sub_zero]

theorem inv_den {q N : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (z : R)
    (hz : z^N = 0) (a : Fin q → ℂ) (t : Fin q → ℝ) (hs : ∑ i, t i = 1) :
    ∃ (A : Fin q → R) (V : R),
      (∀ i, (1-algebraMap ℂ R (a i)*z)*A i=1) ∧
      (∑ i, algebraMap ℂ R (t i : ℂ)*A i)*V=1 := by
  let A := fun i : Fin q => geom (algebraMap ℂ R (a i) * z) N
  have hA (i : Fin q) : (1-algebraMap ℂ R (a i)*z)*A i=1 := geom_aux z N hz (a i)
  refine ⟨A, geom (1 - den z N t a) N, hA, ?_⟩
  change den z N t a * geom (1 - den z N t a) N = 1
  have hd : 1 - den z N t a =
      (∑ i, -(algebraMap ℂ R (t i : ℂ) * A i *
        algebraMap ℂ R (a i))) * z := by
    change 1 - (∑ i, algebraMap ℂ R (t i : ℂ) * A i) = _
    rw [← weighted_one (R:=R) t hs, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    calc
      _ = algebraMap ℂ R (t i : ℂ) * ((1 - algebraMap ℂ R (a i) * z) * A i) -
          algebraMap ℂ R (t i : ℂ) * A i := by rw [hA, mul_one]
      _ = _ := by ring
  have hh : (1 - den z N t a)^N = 0 := by rw [hd, mul_pow, hz, mul_zero]
  have h := geom_sum_mul_neg (1 - den z N t a) N
  rw [hh, sub_zero, sub_sub_cancel] at h
  rw [mul_comm]
  exact h

end Sharp
