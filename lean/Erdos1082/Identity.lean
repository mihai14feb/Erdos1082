import Erdos1082.Diameter

/-!
# The identity with deviations

`δ p d` = how many points of `A` are at distance `d` from `p`; `isoDouble A = ∑ δ(δ-1) = 2T`, where `T` is
the number of isosceles triangles (with a marked apex).

* `deviation_identity`: for every real `c`, `∑ (δ-c)² = 2T + (1-2c)·n(n-1) + c²·nD`. It requires nothing about
  collinearity.
* `deviation_identity_three` (c = 3): `D = (n-1)/3 + (2n(n-1) - 2T)/(9n) + ∑(δ-3)²/(9n)`. With no three
  collinear points both correction terms are `≥ 0`, whence Szemerédi's bound.
* `deviation_identity_two` (c = 2): `D = (n-1)/2 + (n(n-1) - 2T)/(4n) + ∑(δ-2)²/(4n)`.
* `question1_iff_deviation`: question (i) is EQUIVALENT to `2T - n(n-1) ≤ ∑(δ-2)²`.
* `bound_from_rare_distances`: if `k` of the distances occur in total at most `c·kn` times, with
  `c ≤ 3/2`, then `D ≥ (n-1)/3 + k(3-2c)²/9`.
-/

open Finset

namespace Erdos1082

/-- How many points of `A`, different from `p`, are at distance `d` from `p`. -/
noncomputable def delta (A : Finset Plane) (p : Plane) (d : ℝ) : ℕ := by
  classical
  exact ((A.erase p).filter fun q => dist p q = d).card

/-- Twice the number of isosceles triangles: `∑ δ(δ-1)`. -/
noncomputable def isoDouble (A : Finset Plane) : ℝ :=
  ∑ p ∈ A, ∑ d ∈ distances A, (delta A p d : ℝ) * ((delta A p d : ℝ) - 1)

/-- The sum of the squares of the deviations of `δ` from `c`. -/
noncomputable def deviation (A : Finset Plane) (c : ℝ) : ℝ :=
  ∑ p ∈ A, ∑ d ∈ distances A, ((delta A p d : ℝ) - c) ^ 2

theorem deviation_nonneg (A : Finset Plane) (c : ℝ) : 0 ≤ deviation A c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sum_delta (A : Finset Plane) (p : Plane) (hp : p ∈ A) :
    ∑ d ∈ distances A, (delta A p d : ℝ) = (A.card : ℝ) - 1 := by
  classical
  have h : (A.erase p).card = ∑ d ∈ distances A, delta A p d :=
    card_eq_sum_card_fiberwise fun q hq =>
      dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
  have h2 : (A.erase p).card + 1 = A.card := card_erase_add_one hp
  have h3 : ((A.erase p).card : ℝ) + 1 = A.card := by exact_mod_cast h2
  rw [← Nat.cast_sum, ← h]
  linarith

theorem deviation_identity (A : Finset Plane) (c : ℝ) :
    deviation A c = isoDouble A + (1 - 2 * c) * ((A.card : ℝ) * ((A.card : ℝ) - 1))
      + c ^ 2 * ((A.card : ℝ) * numDistances A) := by
  have h : ∀ p ∈ A, ∑ d ∈ distances A, ((delta A p d : ℝ) - c) ^ 2 =
      ∑ d ∈ distances A, (delta A p d : ℝ) * ((delta A p d : ℝ) - 1)
        + ((1 - 2 * c) * ((A.card : ℝ) - 1) + c ^ 2 * numDistances A) := by
    intro p hp
    have e : ∀ d ∈ distances A, ((delta A p d : ℝ) - c) ^ 2 =
        (delta A p d : ℝ) * ((delta A p d : ℝ) - 1) + ((1 - 2 * c) * (delta A p d : ℝ) + c ^ 2) :=
      fun d _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_delta A p hp, sum_const,
      nsmul_eq_mul]
    unfold numDistances
    ring
  unfold deviation isoDouble
  rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

theorem deviation_identity_three (A : Finset Plane) (hA : 0 < A.card) :
    (numDistances A : ℝ) = ((A.card : ℝ) - 1) / 3
      + (2 * ((A.card : ℝ) * ((A.card : ℝ) - 1)) - isoDouble A) / (9 * A.card)
      + deviation A 3 / (9 * A.card) := by
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [deviation_identity A 3]
  field_simp
  ring

theorem deviation_identity_two (A : Finset Plane) (hA : 0 < A.card) :
    (numDistances A : ℝ) = ((A.card : ℝ) - 1) / 2
      + ((A.card : ℝ) * ((A.card : ℝ) - 1) - isoDouble A) / (4 * A.card)
      + deviation A 2 / (4 * A.card) := by
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [deviation_identity A 2]
  field_simp
  ring

/-- Exact reformulation of question (i): the surplus of isosceles triangles above `n(n-1)/2` must be
compensated by the deviation of the degrees from 2. -/
theorem question1_iff_deviation :
    Question1 ↔ ∀ A : Finset Plane, NoThreeCollinear A →
      isoDouble A - (A.card : ℝ) * ((A.card : ℝ) - 1) ≤ deviation A 2 := by
  rw [question1_iff]
  refine forall₂_congr fun A _ => ?_
  have h := deviation_identity A 2
  rcases A.card.eq_zero_or_pos with h0 | hpos
  · have hA : A = ∅ := card_eq_zero.1 h0
    subst hA
    simp [isoDouble, deviation]
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hpos
  constructor
  · intro hle
    have hle' : (A.card : ℝ) ≤ 2 * numDistances A + 1 := by exact_mod_cast hle
    nlinarith
  · intro hle
    have h1 : (A.card : ℝ) * (A.card : ℝ) ≤ (A.card : ℝ) * (2 * numDistances A + 1) := by nlinarith
    have h2 := le_of_mul_le_mul_left h1 hn
    exact_mod_cast h2

/-- With no three collinear points, each perpendicular bisector contains at most two points: `T ≤ n(n-1)`. -/
theorem isoDouble_le (A : Finset Plane) (h : NoThreeCollinear A) :
    isoDouble A ≤ 2 * ((A.card : ℝ) * ((A.card : ℝ) - 1)) := by
  classical
  set R : Plane → Plane × Plane → Prop := fun p q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2
  have h1 : ∀ p ∈ A, ∑ d ∈ distances A, (delta A p d : ℝ) * ((delta A p d : ℝ) - 1) ≤
      ((A.offDiag.filter (R p)).card : ℝ) := by
    intro p _
    set F : ℝ → Finset Plane := fun d => (A.erase p).filter fun q => dist p q = d with hF
    have hterm : ∀ d ∈ distances A, (delta A p d : ℝ) * ((delta A p d : ℝ) - 1) =
        ((F d).offDiag.card : ℝ) := by
      intro d _
      have hd : delta A p d = (F d).card := rfl
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), hd]
      push_cast
      ring
    rw [sum_congr rfl hterm, ← Nat.cast_sum]
    refine Nat.cast_le.2 ?_
    rw [← card_biUnion]
    · refine card_le_card fun q hq => ?_
      simp only [mem_biUnion, mem_offDiag, hF, mem_filter, mem_erase] at hq
      obtain ⟨r, _, h1, h2, h3⟩ := hq
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨h1.1.2, h2.1.2, h3⟩, h1.1.1.symm, h2.1.1.symm,
        h1.2.trans h2.2.symm⟩
    · intro r _ s _ hrs
      refine disjoint_left.2 fun q h1 h2 => hrs ?_
      simp only [mem_offDiag, hF, mem_filter] at h1 h2
      exact h1.1.2.symm.trans h2.1.2
  have h2 : ∑ p ∈ A, (A.offDiag.filter (R p)).card ≤ A.offDiag.card * 2 := by
    have e : ∑ p ∈ A, (A.offDiag.filter (R p)).card =
        ∑ q ∈ A.offDiag, (A.filter fun p => R p q).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    rw [e]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    by_contra hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hc)
    simp only [mem_filter] at ha hb hc'
    exact h a ha.1 b hb.1 c hc'.1 hab hac hbc
      (collinear_on_perpBisectors (mem_offDiag.1 hq).2.2 ha.2.2.2 hb.2.2.2 hc'.2.2.2)
  have h3 : (A.offDiag.card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  calc isoDouble A ≤ ∑ p ∈ A, ((A.offDiag.filter (R p)).card : ℝ) := sum_le_sum h1
    _ = ((∑ p ∈ A, (A.offDiag.filter (R p)).card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((A.offDiag.card * 2 : ℕ) : ℝ) := Nat.cast_le.2 h2
    _ = 2 * ((A.card : ℝ) * ((A.card : ℝ) - 1)) := by push_cast; rw [h3]; ring

theorem mult_eq_sum_delta (A : Finset Plane) (d : ℝ) : mult A d = ∑ p ∈ A, delta A p d := by
  classical
  unfold delta
  rw [← card_sigma]
  symm
  refine card_bij' (fun x _ => (x.1, x.2)) (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hx
    simp only [mem_sigma, mem_filter, mem_erase, mem_offDiag] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1.2, hx.2.1.1.symm⟩, hx.2.2⟩
  · rintro ⟨p, q⟩ hx
    simp only [mem_sigma, mem_filter, mem_erase, mem_offDiag] at hx ⊢
    exact ⟨hx.1.1, ⟨hx.1.2.2.symm, hx.1.2.1⟩, hx.2⟩
  · rintro ⟨p, q⟩ _; rfl
  · rintro ⟨p, q⟩ _; rfl

/-- If a family `S` of distances occurs in total at most `c·|S|·n` times (unordered pairs),
with `c ≤ 3/2`, Szemerédi's bound improves by `|S|(3-2c)²/9`. -/
theorem bound_from_rare_distances (A : Finset Plane) (h : NoThreeCollinear A) (hA : 0 < A.card)
    (S : Finset ℝ) (hS : S ⊆ distances A) (c : ℝ) (hc : c ≤ 3 / 2)
    (hm : ((∑ d ∈ S, mult A d : ℕ) : ℝ) ≤ 2 * c * (S.card * A.card)) :
    ((A.card : ℝ) - 1) / 3 + S.card * (3 - 2 * c) ^ 2 / 9 ≤ numDistances A := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA
  have hsw : ∑ p ∈ A, ∑ d ∈ S, (delta A p d : ℝ) = ((∑ d ∈ S, mult A d : ℕ) : ℝ) := by
    rw [sum_comm]
    push_cast
    exact sum_congr rfl fun d _ => by rw [mult_eq_sum_delta]; push_cast; rfl
  have h1 : (A.card : ℝ) * (S.card * (3 - 2 * c) ^ 2) ≤ deviation A 3 := by
    have hpt : ∀ x : ℝ, (3 - 2 * c) ^ 2 + 2 * (3 - 2 * c) * (2 * c) - 2 * (3 - 2 * c) * x ≤
        (x - 3) ^ 2 := fun x => by nlinarith [sq_nonneg (x - 2 * c)]
    have h2 : ∑ p ∈ A, ∑ d ∈ S, ((3 - 2 * c) ^ 2 + 2 * (3 - 2 * c) * (2 * c)
        - 2 * (3 - 2 * c) * (delta A p d : ℝ)) ≤ deviation A 3 := by
      refine sum_le_sum fun p _ => ?_
      refine (sum_le_sum fun d _ => hpt (delta A p d)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
    have h3 : ∑ p ∈ A, ∑ d ∈ S, ((3 - 2 * c) ^ 2 + 2 * (3 - 2 * c) * (2 * c)
        - 2 * (3 - 2 * c) * (delta A p d : ℝ)) =
        A.card * (S.card * ((3 - 2 * c) ^ 2 + 2 * (3 - 2 * c) * (2 * c)))
          - 2 * (3 - 2 * c) * ∑ p ∈ A, ∑ d ∈ S, (delta A p d : ℝ) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [h3, hsw] at h2
    have h4 : 2 * (3 - 2 * c) * ((∑ d ∈ S, mult A d : ℕ) : ℝ) ≤
        2 * (3 - 2 * c) * (2 * c * (S.card * A.card)) :=
      mul_le_mul_of_nonneg_left hm (by linarith)
    nlinarith
  have h5 := isoDouble_le A h
  have h6 := deviation_identity A 3
  have h7 : (A.card : ℝ) * (((A.card : ℝ) - 1) / 3 + S.card * (3 - 2 * c) ^ 2 / 9) ≤
      A.card * numDistances A := by nlinarith
  exact le_of_mul_le_mul_left h7 hn

end Erdos1082
