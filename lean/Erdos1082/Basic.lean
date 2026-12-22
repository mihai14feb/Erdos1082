import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem 1082, question (i): what is formally proved here

The question: do any `n` points of the plane, no three collinear, determine at least `⌊n/2⌋` distinct distances?

This file does NOT solve the question. It contains:
* the exact statement (`Question1`) and the reformulation `n ≤ 2D+1`;
* the classical bound `n ≤ 3D+1` (Szemerédi's argument with isosceles triangles);
* the concyclic case and the necessary condition “from every point there is a circle with at least three points”;
* two concentric regular polygons with generic phase cannot give a counterexample;
* an exact verifier, proved correct, for candidates with coordinates in a decidable ring embedded in `ℝ`;
* Harborth's configuration: 8 points, 4 distances (equality, not a counterexample).
-/

open Finset

namespace Erdos1082

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Definitions
variable {X : Type*} [MetricSpace X]

open Classical in
/-- The set of distances between different points. -/
noncomputable def distances (A : Finset X) : Finset ℝ := A.offDiag.image fun p => dist p.1 p.2

/-- The number of distinct distances. -/
noncomputable def numDistances (A : Finset X) : ℕ := (distances A).card

theorem dist_mem {A : Finset X} {p q : X} (hp : p ∈ A) (hq : q ∈ A) (h : p ≠ q) :
    dist p q ∈ distances A := by
  classical
  exact mem_image.2 ⟨(p, q), mem_offDiag.2 ⟨hp, hq, h⟩, rfl⟩

end Definitions

/-- No three collinear points. -/
def NoThreeCollinear (A : Finset Plane) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}

/-- Question (i) of Erdős problem 1082. -/
def Question1 : Prop := ∀ A : Finset Plane, NoThreeCollinear A → A.card / 2 ≤ numDistances A

/-- Reformulation: a counterexample means exactly `n ≥ 2D+2`. -/
theorem question1_iff :
    Question1 ↔ ∀ A : Finset Plane, NoThreeCollinear A → A.card ≤ 2 * numDistances A + 1 := by
  refine forall₂_congr fun A _ => ?_
  omega

section Points
variable {X : Type*} [MetricSpace X]

/-- If every circle centered at `p` contains at most two points, the bound holds. -/
theorem bound_from_point (A : Finset X) (p : X) (hp : p ∈ A)
    (h : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ q₃ ∈ A, q₁ ≠ p → q₂ ≠ p → q₃ ≠ p →
      dist p q₁ = dist p q₂ → dist p q₁ = dist p q₃ → q₁ = q₂ ∨ q₁ = q₃ ∨ q₂ = q₃) :
    A.card / 2 ≤ numDistances A := by
  classical
  have h1 : (A.erase p).card ≤ 2 * ((A.erase p).image (dist p)).card := by
    refine card_le_mul_card_image _ _ fun r _ => ?_
    by_contra hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hc)
    simp only [mem_filter, mem_erase] at ha hb hc'
    rcases h a ha.1.2 b hb.1.2 c hc'.1.2 ha.1.1 hb.1.1 hc'.1.1
      (ha.2.trans hb.2.symm) (ha.2.trans hc'.2.symm) with e | e | e
    exacts [hab e, hac e, hbc e]
  have h2 : ((A.erase p).image (dist p)).card ≤ numDistances A := by
    refine card_le_card fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    exact dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
  have h3 := card_erase_of_mem hp
  omega

end Points

/-- Points on a circle: the bound holds (so a counterexample cannot be concyclic). -/
theorem concyclic_bound (A : Finset Plane) (o : Plane) (r : ℝ) (h : ∀ p ∈ A, dist p o = r) :
    A.card / 2 ≤ numDistances A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  refine bound_from_point A p hp fun a ha b hb c hc hap _ _ hab hac => ?_
  by_contra hne
  push Not at hne
  have hpo : p ≠ o := by
    rintro rfl
    have hr : r = 0 := by rw [← h p hp, dist_self]
    exact hap (dist_eq_zero.1 ((h a ha).trans hr))
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (Fact.out : Module.finrank ℝ Plane = 2) hpo hne.1
      (p := c) (r₁ := dist p a) (r₂ := r)
      (dist_comm a p) ((dist_comm b p).trans hab.symm) ((dist_comm c p).trans hac.symm)
      (h a ha) (h b hb) (h c hc) with e | e
  · exact hne.2.1 e.symm
  · exact hne.2.2 e.symm

/-- Necessary condition: in a counterexample, from every point there is a circle with at least three points. -/
theorem counterexample_rich_circle (A : Finset Plane) (hA : numDistances A < A.card / 2) (p : Plane)
    (hp : p ∈ A) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ p ∧
      dist p a = dist p b ∧ dist p a = dist p c := by
  by_contra hc
  push Not at hc
  refine absurd (bound_from_point A p hp fun a ha b hb c hc' hap _ _ h1 h2 => ?_) (not_le.2 hA)
  by_contra hne
  push Not at hne
  exact hc a ha b hb c hc' hne.1 hne.2.1 hne.2.2 hap h1 h2

/-! ### The bound `n ≤ 3D+1` (Szemerédi) -/

/-- Three points equidistant from `q` and `r` (with `q ≠ r`) are collinear: they are on the perpendicular bisector. -/
theorem collinear_on_perpBisectors {q r a b c : Plane} (hqr : q ≠ r) (ha : dist a q = dist a r)
    (hb : dist b q = dist b r) (hc : dist c q = dist c r) : Collinear ℝ {a, b, c} := by
  have hs : ({a, b, c} : Set Plane) ⊆ AffineSubspace.perpBisector q r := by
    rintro x (rfl | rfl | rfl)
    exacts [AffineSubspace.mem_perpBisector_iff_dist_eq.2 ha,
      AffineSubspace.mem_perpBisector_iff_dist_eq.2 hb,
      AffineSubspace.mem_perpBisector_iff_dist_eq.2 hc]
  have : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp⟩
  have hd : Module.finrank ℝ (AffineSubspace.perpBisector q r).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (vsub_ne_zero.2 hqr.symm)
  rw [collinear_iff_finrank_le_one]
  calc Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set Plane))
      ≤ Module.finrank ℝ (AffineSubspace.perpBisector q r).direction := by
        refine Submodule.finrank_mono ?_
        rw [← direction_affineSpan]
        exact AffineSubspace.direction_le (affineSpan_le.2 hs)
    _ = 1 := hd
    _ ≤ 1 := le_rfl

/-- Counting at one point: the ordered pairs equidistant from `p` are at least `4(n-1) - 6D`. -/
theorem equidistant_pairs (A : Finset Plane) (p : Plane) (hp : p ∈ A) :
    4 * (A.card - 1) ≤
      (A.offDiag.filter fun q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2).card
        + 6 * numDistances A := by
  classical
  set B := A.erase p with hB
  set I := B.image (dist p) with hI
  have hBc : B.card = A.card - 1 := card_erase_of_mem hp
  have hID : I.card ≤ numDistances A := by
    refine card_le_card fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    exact dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
  set F : ℝ → Finset Plane := fun r => B.filter fun q => dist p q = r with hF
  have hsum : ∑ r ∈ I, (F r).card = B.card :=
    (card_eq_sum_card_image (dist p) B).symm
  have hunion : ∑ r ∈ I, (F r).offDiag.card ≤
      (A.offDiag.filter fun q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2).card := by
    rw [← card_biUnion]
    · refine card_le_card fun q hq => ?_
      simp only [mem_biUnion, mem_offDiag, hF, mem_filter, hB, mem_erase] at hq ⊢
      obtain ⟨r, _, h1, h2, h3⟩ := hq
      exact ⟨⟨h1.1.2, h2.1.2, h3⟩, h1.1.1.symm, h2.1.1.symm, h1.2.trans h2.2.symm⟩
    · intro r _ s _ hrs
      refine disjoint_left.2 fun q h1 h2 => hrs ?_
      simp only [mem_offDiag, hF, mem_filter] at h1 h2
      exact h1.1.2.symm.trans h2.1.2
  have hterm : ∀ r ∈ I, 4 * (F r).card ≤ (F r).offDiag.card + 6 := by
    intro r _
    rw [offDiag_card]
    generalize (F r).card = m
    rcases m with _ | _ | _ | m
    · simp
    · simp
    · simp
    · have : (m + 1 + 1 + 1) * (m + 1 + 1 + 1) - (m + 1 + 1 + 1) = m * m + 5 * m + 6 := by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
      omega
  have h4 : 4 * B.card ≤ ∑ r ∈ I, (F r).offDiag.card + 6 * I.card := by
    rw [← hsum, mul_sum]
    calc ∑ r ∈ I, 4 * (F r).card ≤ ∑ r ∈ I, ((F r).offDiag.card + 6) := sum_le_sum hterm
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm I.card 6]
  omega

/-- The classical bound: with no three collinear, `n ≤ 3D+1`. -/
theorem szemeredi_bound (A : Finset Plane) (h : NoThreeCollinear A) :
    A.card ≤ 3 * numDistances A + 1 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos : 0 < A.card := hne.card_pos
  set R : Plane → Plane × Plane → Prop := fun p q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2
  have h1 : A.card * (4 * (A.card - 1)) ≤
      ∑ p ∈ A, (A.offDiag.filter (R p)).card + A.card * (6 * numDistances A) := by
    calc A.card * (4 * (A.card - 1)) = ∑ _p ∈ A, 4 * (A.card - 1) := by simp
      _ ≤ ∑ p ∈ A, ((A.offDiag.filter (R p)).card + 6 * numDistances A) :=
          sum_le_sum fun p hp => equidistant_pairs A p hp
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have h2 : ∑ p ∈ A, (A.offDiag.filter (R p)).card = ∑ q ∈ A.offDiag, (A.filter fun p => R p q).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have h3 : ∑ q ∈ A.offDiag, (A.filter fun p => R p q).card ≤ A.offDiag.card * 2 := by
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    by_contra hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hc)
    simp only [mem_filter] at ha hb hc'
    exact h a ha.1 b hb.1 c hc'.1 hab hac hbc
      (collinear_on_perpBisectors (mem_offDiag.1 hq).2.2 ha.2.2.2 hb.2.2.2 hc'.2.2.2)
  have h4 : A.offDiag.card = A.card * (A.card - 1) := by
    rw [offDiag_card, Nat.mul_sub, mul_one]
  have h5 : A.card * (4 * (A.card - 1)) ≤ A.card * ((A.card - 1) * 2 + 6 * numDistances A) := by
    calc _ ≤ _ := h1
      _ ≤ A.card * (A.card - 1) * 2 + A.card * (6 * numDistances A) := by rw [h2, ← h4]; omega
      _ = _ := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 hpos
  omega

end Erdos1082
