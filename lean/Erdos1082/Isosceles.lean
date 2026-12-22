import Erdos1082.LinearB

/-!
# From isosceles triangles to distances

`isoDouble A = 2T`. An upper bound for `T` immediately gives a lower bound for `D`:

* `distances_from_isosceles`: `2T ≤ n(n-1) + E·n` implies `D ≥ (n-1)/2 - E/4`;
* `distances_from_isosceles_strong` (Cauchy–Schwarz): `2T ≤ ρ·n(n-1)` implies `(1+ρ)·D ≥ n-1`;
* `excess_eq`: `2T - n(n-1) = 2·(pairs with two witnesses) - 2·(pairs without witnesses)`, on ordered pairs.
-/

open Finset

namespace Erdos1082

theorem distances_from_isosceles (A : Finset Plane) (hA : 0 < A.card) (E : ℝ)
    (h : isoDouble A ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) + E * A.card) :
    ((A.card : ℝ) - 1) / 2 - E / 4 ≤ numDistances A := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA
  have h1 := deviation_identity A 2
  have h2 := deviation_nonneg A 2
  have h3 : (A.card : ℝ) * (((A.card : ℝ) - 1) / 2 - E / 4) ≤ A.card * numDistances A := by nlinarith
  exact le_of_mul_le_mul_left h3 hn

theorem distances_from_isosceles_strong (A : Finset Plane) (hA : 0 < A.card) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : isoDouble A ≤ ρ * ((A.card : ℝ) * ((A.card : ℝ) - 1))) :
    (A.card : ℝ) - 1 ≤ (1 + ρ) * numDistances A := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA
  have h1 := deviation_identity A (1 + ρ)
  have h2 := deviation_nonneg A (1 + ρ)
  have h3 : (A.card : ℝ) * ((1 + ρ) * ((A.card : ℝ) - 1)) ≤
      A.card * ((1 + ρ) * ((1 + ρ) * numDistances A)) := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 hn
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- `2T` counts the witnesses: the sum of `witnessCount` over the distinct ordered pairs. -/
theorem isoDouble_eq_witnesses (A : Finset Plane) :
    isoDouble A = 2 * (A.card * ((A.card : ℝ) - 1)) - deficit A := by
  have h1 := budget_identity A
  have h2 := deviation_identity A 3
  linarith

/-- The excess over `n(n-1)` = (ordered) pairs with two witnesses minus pairs without any witness. -/
theorem excess_eq (A : Finset Plane) (hA : NoThreeCollinear A) : by
    classical exact isoDouble A - A.card * ((A.card : ℝ) - 1) =
      ((A.offDiag.filter fun q => witnessCount A q.1 q.2 = 2).card : ℝ)
        - (A.offDiag.filter fun q => witnessCount A q.1 q.2 = 0).card := by
  classical
  have e1 : ∑ q ∈ A, ∑ r ∈ A.erase q, ((witnessCount A q r : ℝ) - 1) =
      ∑ q ∈ A.offDiag, ((witnessCount A q.1 q.2 : ℝ) - 1) := by
    rw [sum_sigma']
    refine sum_bij' (fun x _ => (x.1, x.2)) (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨q, r⟩ hx
      simp only [mem_sigma, mem_erase, mem_offDiag] at hx ⊢
      exact ⟨hx.1, hx.2.2, hx.2.1.symm⟩
    · rintro ⟨q, r⟩ hx
      simp only [mem_sigma, mem_erase, mem_offDiag] at hx ⊢
      exact ⟨hx.1, hx.2.2.symm, hx.2.1⟩
    all_goals rintro ⟨q, r⟩ _; rfl
  have e2 : ∑ q ∈ A, ∑ r ∈ A.erase q, ((witnessCount A q r : ℝ) - 1) =
      A.card * ((A.card : ℝ) - 1) - deficit A := by
    have h3 := sum_erase_const (Q := A) 1
    simp only [mul_one] at h3
    rw [← h3]
    unfold deficit
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by ring
  have e3 : ∀ q ∈ A.offDiag, ((witnessCount A q.1 q.2 : ℝ) - 1) =
      (if witnessCount A q.1 q.2 = 2 then (1 : ℝ) else 0) - if witnessCount A q.1 q.2 = 0 then (1 : ℝ) else 0 := by
    intro q hq
    have h4 := witnessCount_le_two hA (mem_offDiag.1 hq).2.2
    interval_cases h5 : witnessCount A q.1 q.2 <;> norm_num
  rw [isoDouble_eq_witnesses, card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib, ← sum_congr rfl e3, ← e1, e2]
  ring

end Erdos1082
