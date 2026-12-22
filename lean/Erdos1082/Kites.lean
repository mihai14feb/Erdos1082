import Erdos1082.H1Concyclic

/-!
# Kites: pairs with two points on the perpendicular bisector

Double counting with no dependence on Zhou's notes.

For an ordered pair `q = (a, b)` with `a ≠ b`, `bisectorCount A q` counts the points of `A` on the
perpendicular bisector of `ab`. With no three collinear points, `bisectorCount ≤ 2`. We denote by `numKites A` the ordered pairs
with two points on the perpendicular bisector and by `numEmpty A` the ordered pairs with none. In unordered
pairs these are `2K` and `2Z₀`.

* `isoDouble_eq`: `∑_p ∑_d δ(δ-1) = ∑_{(a,b)} bisectorCount(a,b)` (an equality, with no hypotheses).
* `kite_identity`: with no three collinear,
  `∑_p ∑_d (δ-2)² = (numKites - numEmpty) + 4nD - 2n(n-1)`.
* `not_perfect_le_kites`: for `n = 2D+1`, `2·#{p not perfect} ≤ numKites - numEmpty`, that is
  `#{non-perfect} ≤ K - Z₀`.
* `odd_kites_imply_three_perfect`: if `K - Z₀ ≤ N - 3` in every odd equality
  configuration, then `ThreePerfectHypothesis` holds (and hence also question (i)).
* `kites_even`: for `n = 2D+2`, `3n ≤ numKites - numEmpty`, that is `K - Z₀ ≥ 3n/2`.
* `question1_iff_kites_even`: question (i) is equivalent to `K - Z₀ < 3n/2` for every set
  with no three collinear points with `2D+2` points (an exact reformulation, not a reduction).
-/

open Finset

namespace Erdos1082

open Classical

/-- `p` is on the perpendicular bisector of the ordered pair `q` and different from its endpoints. -/
abbrev OnBisector (p : Plane) (q : Plane × Plane) : Prop := p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2

/-- How many points of `A` are on the perpendicular bisector of the pair `q`. -/
noncomputable def bisectorCount (A : Finset Plane) (q : Plane × Plane) : ℕ := (A.filter fun p => OnBisector p q).card

/-- Ordered pairs with two points on the perpendicular bisector. -/
noncomputable def numKites (A : Finset Plane) : ℕ := (A.offDiag.filter fun q => bisectorCount A q = 2).card

/-- Ordered pairs with no point on the perpendicular bisector. -/
noncomputable def numEmpty (A : Finset Plane) : ℕ := (A.offDiag.filter fun q => bisectorCount A q = 0).card

/-- At a point `p ∈ A`: `∑_d δ(δ-1)` is exactly the number of ordered pairs with `p` on the perpendicular bisector. -/
theorem sum_delta_pairs (A : Finset Plane) {p : Plane} (hp : p ∈ A) :
    ∑ d ∈ distances A, (delta A p d : ℝ) * ((delta A p d : ℝ) - 1) =
      (((A.offDiag.filter fun q => OnBisector p q)).card : ℝ) := by
  classical
  set F : ℝ → Finset Plane := fun d => (A.erase p).filter fun q => dist p q = d with hF
  have hterm : ∀ d ∈ distances A, (delta A p d : ℝ) * ((delta A p d : ℝ) - 1) =
      ((F d).offDiag.card : ℝ) := by
    intro d _
    have hd : delta A p d = (F d).card := rfl
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), hd]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  rw [← card_biUnion]
  · congr 1
    ext q
    simp only [mem_biUnion, mem_offDiag, hF, mem_filter, mem_erase]
    constructor
    · rintro ⟨r, _, h1, h2, h3⟩
      exact ⟨⟨h1.1.2, h2.1.2, h3⟩, h1.1.1.symm, h2.1.1.symm, h1.2.trans h2.2.symm⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨dist p q.1, dist_mem hp h1 h4, ⟨⟨Ne.symm h4, h1⟩, rfl⟩, ⟨⟨Ne.symm h5, h2⟩, h6.symm⟩, h3⟩
  · intro r _ s _ hrs
    refine disjoint_left.2 fun q h1 h2 => hrs ?_
    simp only [mem_offDiag, hF, mem_filter] at h1 h2
    exact h1.1.2.symm.trans h2.1.2

/-- `∑_p ∑_d δ(δ-1) = ∑_{(a,b)} bisectorCount(a,b)`. -/
theorem isoDouble_eq (A : Finset Plane) :
    isoDouble A = ∑ q ∈ A.offDiag, (bisectorCount A q : ℝ) := by
  classical
  unfold isoDouble
  rw [sum_congr rfl fun p hp => sum_delta_pairs A hp, ← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  unfold bisectorCount
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _

/-- With no three collinear points, a perpendicular bisector contains at most two points. -/
theorem bisectorCount_le_two {A : Finset Plane} (h : NoThreeCollinear A) {q : Plane × Plane}
    (hq : q ∈ A.offDiag) : bisectorCount A q ≤ 2 := by
  classical
  unfold bisectorCount
  by_contra hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hc)
  simp only [mem_filter] at ha hb hc'
  exact h a ha.1 b hb.1 c hc'.1 hab hac hbc
    (collinear_on_perpBisectors (mem_offDiag.1 hq).2.2 ha.2.2.2 hb.2.2.2 hc'.2.2.2)

/-- `∑_{(a,b)} (bisectorCount - 1) = numKites - numEmpty`. -/
theorem sum_bisectorCount_sub_one {A : Finset Plane} (h : NoThreeCollinear A) :
    ∑ q ∈ A.offDiag, ((bisectorCount A q : ℝ) - 1) = (numKites A : ℝ) - numEmpty A := by
  classical
  have e : ∀ q ∈ A.offDiag, (bisectorCount A q : ℝ) - 1 =
      (if bisectorCount A q = 2 then (1 : ℝ) else 0) - (if bisectorCount A q = 0 then (1 : ℝ) else 0) := by
    intro q hq
    have h2 := bisectorCount_le_two h hq
    rcases (by omega : bisectorCount A q = 0 ∨ bisectorCount A q = 1 ∨ bisectorCount A q = 2) with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · rw [h0]; norm_num
  rw [sum_congr rfl e, sum_sub_distrib, sum_boole, sum_boole]
  rfl

/-- **The kite identity.** With no three collinear,
`∑_p ∑_d (δ-2)² = (numKites - numEmpty) + 4nD - 2n(n-1)`. -/
theorem kite_identity {A : Finset Plane} (h : NoThreeCollinear A) :
    deviation A 2 = ((numKites A : ℝ) - numEmpty A) + 4 * (A.card : ℝ) * numDistances A
      - 2 * ((A.card : ℝ) * ((A.card : ℝ) - 1)) := by
  have h1 := deviation_identity A 2
  have h2 : isoDouble A = ((numKites A : ℝ) - numEmpty A) + (A.card : ℝ) * ((A.card : ℝ) - 1) := by
    rw [isoDouble_eq, ← sum_bisectorCount_sub_one h, sum_sub_distrib, sum_const, nsmul_eq_mul, offDiag_card,
      Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [h1, h2]
  ring

/-- The sum of deviations at a point: `∑_d (δ - 2) = n - 1 - 2D`. -/
theorem sum_deviations_point {S : Finset Plane} {p : Plane} (hp : p ∈ S) :
    ∑ d ∈ distances S, ((delta S p d : ℝ) - 2) = (S.card : ℝ) - 1 - 2 * numDistances S := by
  rw [sum_sub_distrib, sum_delta S p hp, sum_const, nsmul_eq_mul]
  unfold numDistances
  ring

/-- A point that is not perfect sees some distance at least three times. -/
theorem not_perfect_three {S : Finset Plane} {p : Plane} (hp : p ∈ S) (hnp : ¬ Perfect S p) :
    ∃ d ∈ distances S, 3 ≤ delta S p d := by
  classical
  unfold Perfect at hnp
  push Not at hnp
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h1p, h2p, h3p, h12, h13, hne⟩ := hnp
  refine ⟨dist p q₁, dist_mem hp hq₁ (Ne.symm h1p), ?_⟩
  rw [← card_distClass]
  have : 2 < (distClass S p (dist p q₁)).card := two_lt_card_iff.2
    ⟨q₁, q₂, q₃, mem_distClass.2 ⟨h1p, hq₁, rfl⟩, mem_distClass.2 ⟨h2p, hq₂, h12.symm⟩,
      mem_distClass.2 ⟨h3p, hq₃, h13.symm⟩, hne.1, hne.2.1, hne.2.2⟩
  omega

/-- For `n = 2D+1`, a non-perfect point has `∑_d (δ-2)² ≥ 2`. -/
theorem deviation_point_not_perfect {S : Finset Plane} {p : Plane} (hp : p ∈ S)
    (hcard : S.card = 2 * numDistances S + 1) (hnp : ¬ Perfect S p) :
    2 ≤ ∑ d ∈ distances S, ((delta S p d : ℝ) - 2) ^ 2 := by
  classical
  obtain ⟨d, hd, h3⟩ := not_perfect_three hp hnp
  have hs := sum_deviations_point hp
  have hc : (S.card : ℝ) = 2 * numDistances S + 1 := by exact_mod_cast hcard
  rw [hc] at hs
  have h3' : (3 : ℝ) ≤ delta S p d := by exact_mod_cast h3
  -- there is `d' ≠ d` with `δ(d') ≤ 1`
  obtain ⟨d', hd', hdd', h1⟩ : ∃ d' ∈ distances S, d' ≠ d ∧ delta S p d' ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hpos : ∀ e ∈ (distances S).erase d, (0 : ℝ) ≤ (delta S p e : ℝ) - 2 := by
      intro e he
      have := hcon e (mem_of_mem_erase he) (ne_of_mem_erase he)
      have : (2 : ℝ) ≤ delta S p e := by exact_mod_cast this
      linarith
    have := add_sum_erase (distances S) (fun e => (delta S p e : ℝ) - 2) hd
    have := sum_nonneg hpos
    linarith
  have h1' : (delta S p d' : ℝ) ≤ 1 := by exact_mod_cast h1
  have h0' : (0 : ℝ) ≤ delta S p d' := Nat.cast_nonneg _
  have hd'e : d' ∈ (distances S).erase d := mem_erase.2 ⟨hdd', hd'⟩
  have e1 := add_sum_erase (distances S) (fun e => ((delta S p e : ℝ) - 2) ^ 2) hd
  have e2 := add_sum_erase ((distances S).erase d) (fun e => ((delta S p e : ℝ) - 2) ^ 2) hd'e
  have e3 : 0 ≤ ∑ e ∈ ((distances S).erase d).erase d', ((delta S p e : ℝ) - 2) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- For `n = 2D+2`, every point has `∑_d (δ-2)² ≥ 1`. -/
theorem deviation_point_even {S : Finset Plane} {p : Plane} (hp : p ∈ S)
    (hcard : S.card = 2 * numDistances S + 2) :
    1 ≤ ∑ d ∈ distances S, ((delta S p d : ℝ) - 2) ^ 2 := by
  classical
  have hs := sum_deviations_point hp
  have hc : (S.card : ℝ) = 2 * numDistances S + 2 := by exact_mod_cast hcard
  rw [hc] at hs
  obtain ⟨d, hd, hne⟩ : ∃ d ∈ distances S, delta S p d ≠ 2 := by
    by_contra hcon
    push Not at hcon
    have : ∑ d ∈ distances S, ((delta S p d : ℝ) - 2) = 0 :=
      sum_eq_zero fun d hd => by rw [hcon d hd]; norm_num
    linarith
  have hsq : (1 : ℝ) ≤ ((delta S p d : ℝ) - 2) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (delta S p d : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
      have : (0 : ℝ) ≤ delta S p d := Nat.cast_nonneg _
      nlinarith
    · have : (3 : ℝ) ≤ delta S p d := by exact_mod_cast hgt
      nlinarith
  exact hsq.trans (single_le_sum (f := fun e => ((delta S p e : ℝ) - 2) ^ 2)
    (fun _ _ => sq_nonneg _) hd)

/-- **Non-perfect points and kites.** For `n = 2D+1` with no three collinear,
`2·#{non-perfect} ≤ numKites - numEmpty` (in unordered pairs: `#{non-perfect} ≤ K - Z₀`). -/
theorem not_perfect_le_kites {S : Finset Plane} (h : NoThreeCollinear S)
    (hcard : S.card = 2 * numDistances S + 1) :
    2 * ((S.filter fun p => ¬ Perfect S p).card : ℝ) ≤ (numKites S : ℝ) - numEmpty S := by
  classical
  have hc : (S.card : ℝ) = 2 * numDistances S + 1 := by exact_mod_cast hcard
  have e : deviation S 2 = (numKites S : ℝ) - numEmpty S := by
    rw [kite_identity h, hc]
    ring
  rw [← e]
  unfold deviation
  calc 2 * ((S.filter fun p => ¬ Perfect S p).card : ℝ)
      = ∑ _p ∈ S.filter (fun p => ¬ Perfect S p), (2 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ S.filter (fun p => ¬ Perfect S p),
          ∑ d ∈ distances S, ((delta S p d : ℝ) - 2) ^ 2 :=
        sum_le_sum fun p hp => deviation_point_not_perfect (mem_filter.1 hp).1 hcard (mem_filter.1 hp).2
    _ ≤ ∑ p ∈ S, ∑ d ∈ distances S, ((delta S p d : ℝ) - 2) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The number of perfect points: `2·#{perfect} ≥ 2N - (numKites - numEmpty)`. -/
theorem perfect_from_kites {S : Finset Plane} (h : NoThreeCollinear S)
    (hcard : S.card = 2 * numDistances S + 1) :
    2 * (S.card : ℝ) - ((numKites S : ℝ) - numEmpty S) ≤
      2 * ((S.filter fun p => Perfect S p).card : ℝ) := by
  classical
  have h1 := not_perfect_le_kites h hcard
  have h2 := card_filter_add_card_filter_not (s := S) (fun p => Perfect S p)
  have h2' : ((S.filter fun p => Perfect S p).card : ℝ) +
      ((S.filter fun p => ¬ Perfect S p).card : ℝ) = S.card := by exact_mod_cast h2
  linarith

/-- The kite hypothesis for odd configurations (NOT proved): `K - Z₀ ≤ N - 3`. -/
def OddKiteHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 3 ≤ S.card → S.card = 2 * numDistances S + 1 →
    (numKites S : ℝ) - numEmpty S ≤ 2 * ((S.card : ℝ) - 3)

theorem odd_kites_imply_three_perfect (H : OddKiteHypothesis) : ThreePerfectHypothesis := by
  classical
  intro S h h3 hcard
  have h1 := perfect_from_kites h hcard
  have h2 := H S h h3 hcard
  have h4 : (3 : ℝ) ≤ ((S.filter fun p => Perfect S p).card : ℝ) := by linarith
  have h5 : 2 < (S.filter fun p => Perfect S p).card := by exact_mod_cast h4
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 h5
  rw [mem_filter] at ha hb hc
  exact ⟨a, ha.1, b, hb.1, c, hc.1, hab, hac, hbc, ha.2, hb.2, hc.2⟩

theorem odd_kites_imply_question1 (H : OddKiteHypothesis) : Question1 :=
  deletion_reduction (odd_kites_imply_three_perfect H)

/-- **Kites in a counterexample.** For `n = 2D+2` with no three collinear,
`3n ≤ numKites - numEmpty` (in unordered pairs: `K - Z₀ ≥ 3n/2`). -/
theorem kites_even {P : Finset Plane} (h : NoThreeCollinear P)
    (hcard : P.card = 2 * numDistances P + 2) :
    3 * (P.card : ℝ) ≤ (numKites P : ℝ) - numEmpty P := by
  have hc : (P.card : ℝ) = 2 * numDistances P + 2 := by exact_mod_cast hcard
  have e : deviation P 2 = (numKites P : ℝ) - numEmpty P - 2 * P.card := by
    rw [kite_identity h, hc]
    ring
  have hlow : (P.card : ℝ) ≤ deviation P 2 := by
    unfold deviation
    calc (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := sum_le_sum fun p hp => deviation_point_even hp hcard
  linarith

/-- The kite hypothesis for `2D+2` points (NOT proved). -/
def EvenKiteHypothesis : Prop :=
  ∀ P : Finset Plane, NoThreeCollinear P → P.card = 2 * numDistances P + 2 →
    (numKites P : ℝ) - numEmpty P < 3 * P.card

/-- The reformulation is exact: question (i) ⇔ `EvenKiteHypothesis`. -/
theorem question1_iff_kites_even : Question1 ↔ EvenKiteHypothesis := by
  constructor
  · intro H P hP hcard
    have := H P hP
    rw [hcard] at this
    omega
  · intro H
    by_contra hcon
    obtain ⟨P, hP, hcard, _⟩ := minimal_counterexample_full hcon
    have h1 := kites_even hP hcard
    have h2 := H P hP hcard
    linarith

end Erdos1082
