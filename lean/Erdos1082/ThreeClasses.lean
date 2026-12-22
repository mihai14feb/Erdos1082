import Erdos1082.TwoParts

/-!
# Three classes: the bound `12·D ≥ 5n − 3`

Setting: a set with no three collinear points, split into at most three classes so that no
distance occurs both inside a class and between classes.

* `class_count`: the basic counting for one class (from inside and from outside).
* `three_class_arithmetic`: the purely algebraic part (four cases, the proof proposed by Astra).
* `three_classes_bound`: for a hereditary family in which every set with at least two points
  splits in this way, `5n ≤ 12·D + 3`.
-/

open Finset

namespace Erdos1082

/-- Counting at a point, the variant for groups of 2 and 3:
`4|S| ≤ 6·(distinct distances from p to S) + ordered pairs equidistant from p`. -/
theorem pinned_count_four (S : Finset Plane) (p : Plane) : by
    classical exact 4 * S.card ≤ 6 * (S.image (dist p)).card +
      (S.offDiag.filter fun q => dist p q.1 = dist p q.2).card := by
  classical
  set I := S.image (dist p) with hI
  set F : ℝ → Finset Plane := fun r => S.filter fun q => dist p q = r with hF
  have hsum : ∑ r ∈ I, (F r).card = S.card := (card_eq_sum_card_image (dist p) S).symm
  have hunion : ∑ r ∈ I, (F r).offDiag.card ≤
      (S.offDiag.filter fun q => dist p q.1 = dist p q.2).card := by
    rw [← card_biUnion]
    · refine card_le_card fun q hq => ?_
      simp only [mem_biUnion, mem_offDiag, hF, mem_filter] at hq ⊢
      obtain ⟨r, _, h1, h2, h3⟩ := hq
      exact ⟨⟨h1.1, h2.1, h3⟩, h1.2.trans h2.2.symm⟩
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
  have h4 : 4 * S.card ≤ ∑ r ∈ I, (F r).offDiag.card + 6 * I.card := by
    rw [← hsum, mul_sum]
    calc ∑ r ∈ I, 4 * (F r).card ≤ ∑ r ∈ I, ((F r).offDiag.card + 6) := sum_le_sum hterm
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm I.card 6]
  omega

/-- The counting for a class `X ⊆ Q`. `W` bounds the distances seen from a point of the class to the
rest of the class, and `k` those seen from a point outside the class to the class. `A` is the number
of ordered pairs of `X` equidistant from a point of `X`, summed over the points of `X`. -/
theorem class_count (Q X : Finset Plane) (hX : X ⊆ Q) (hc : NoThreeCollinear Q) (W k : ℕ)
    (hW : ∀ p ∈ X, ((X.erase p).image (dist p)).card ≤ W)
    (hk : ∀ p ∈ Q \ X, (X.image (dist p)).card ≤ k) :
    ∃ A : ℕ, 2 * (X.card * X.card) ≤ 2 * (X.card * W) + A + 2 * X.card ∧
      4 * (X.card * X.card) ≤ 6 * (X.card * W) + A + 4 * X.card ∧
      2 * (X.card * (Q \ X).card) + A + 2 * X.card ≤
        2 * ((Q \ X).card * k) + 2 * (X.card * X.card) := by
  classical
  set R : Plane → Plane × Plane → Prop := fun p q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2
  -- the budget: each pair has at most two witnesses
  have hbudget : ∑ p ∈ Q, (X.offDiag.filter (R p)).card ≤ X.offDiag.card * 2 := by
    rw [show ∑ p ∈ Q, (X.offDiag.filter (R p)).card =
        ∑ q ∈ X.offDiag, (Q.filter fun p => R p q).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hcon)
    simp only [mem_filter] at ha hb hc'
    exact hc a ha.1 b hb.1 c hc'.1 hab hac hbc
      (collinear_on_perpBisectors (mem_offDiag.1 hq).2.2 ha.2.2.2 hb.2.2.2 hc'.2.2.2)
  have hoff : X.offDiag.card + X.card = X.card * X.card := by
    rw [offDiag_card]
    have := Nat.le_mul_self X.card
    omega
  have hsplit : ∑ p ∈ Q \ X, (X.offDiag.filter (R p)).card +
      ∑ p ∈ X, (X.offDiag.filter (R p)).card = ∑ p ∈ Q, (X.offDiag.filter (R p)).card :=
    sum_sdiff hX
  -- points in the class
  have hown : ∀ p ∈ X, 2 * X.card ≤ 2 * W + (X.offDiag.filter (R p)).card + 2 ∧
      4 * X.card ≤ 6 * W + (X.offDiag.filter (R p)).card + 4 := by
    intro p hp
    have e := card_erase_of_mem hp
    have hpos : 0 < X.card := card_pos.2 ⟨p, hp⟩
    have h1 : 2 * (X.erase p).card ≤
        2 * ((X.erase p).image (dist p)).card + (X.offDiag.filter (R p)).card :=
      (pinned_count (X.erase p) p).trans (Nat.add_le_add_left (card_le_card fun q hq => by
        simp only [mem_filter, mem_offDiag, mem_erase] at hq ⊢
        exact ⟨⟨hq.1.1.2, hq.1.2.1.2, hq.1.2.2⟩, hq.1.1.1.symm, hq.1.2.1.1.symm, hq.2⟩) _)
    have h2 : 4 * (X.erase p).card ≤
        6 * ((X.erase p).image (dist p)).card + (X.offDiag.filter (R p)).card :=
      (pinned_count_four (X.erase p) p).trans (Nat.add_le_add_left (card_le_card fun q hq => by
        simp only [mem_filter, mem_offDiag, mem_erase] at hq ⊢
        exact ⟨⟨hq.1.1.2, hq.1.2.1.2, hq.1.2.2⟩, hq.1.1.1.symm, hq.1.2.1.1.symm, hq.2⟩) _)
    have h3 := hW p hp
    constructor <;> omega
  -- points outside the class
  have hout : ∀ p ∈ Q \ X, 2 * X.card ≤ 2 * k + (X.offDiag.filter (R p)).card := by
    intro p hp
    have hpX : p ∉ X := (mem_sdiff.1 hp).2
    have h1 : 2 * X.card ≤ 2 * (X.image (dist p)).card + (X.offDiag.filter (R p)).card :=
      (pinned_count X p).trans (Nat.add_le_add_left (card_le_card fun q hq => by
        simp only [mem_filter, mem_offDiag] at hq ⊢
        exact ⟨hq.1, fun e => hpX (by rw [e]; exact hq.1.1),
          fun e => hpX (by rw [e]; exact hq.1.2.1), hq.2⟩) _)
    have := hk p hp
    omega
  have s1 : X.card * (2 * X.card) ≤
      X.card * (2 * W) + ∑ p ∈ X, (X.offDiag.filter (R p)).card + X.card * 2 := by
    calc X.card * (2 * X.card) = ∑ _p ∈ X, 2 * X.card := by simp
      _ ≤ ∑ p ∈ X, (2 * W + (X.offDiag.filter (R p)).card + 2) :=
          sum_le_sum fun p hp => (hown p hp).1
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have s2 : X.card * (4 * X.card) ≤
      X.card * (6 * W) + ∑ p ∈ X, (X.offDiag.filter (R p)).card + X.card * 4 := by
    calc X.card * (4 * X.card) = ∑ _p ∈ X, 4 * X.card := by simp
      _ ≤ ∑ p ∈ X, (6 * W + (X.offDiag.filter (R p)).card + 4) :=
          sum_le_sum fun p hp => (hown p hp).2
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have s3 : (Q \ X).card * (2 * X.card) ≤
      (Q \ X).card * (2 * k) + ∑ p ∈ Q \ X, (X.offDiag.filter (R p)).card := by
    calc (Q \ X).card * (2 * X.card) = ∑ _p ∈ Q \ X, 2 * X.card := by simp
      _ ≤ ∑ p ∈ Q \ X, (2 * k + (X.offDiag.filter (R p)).card) := sum_le_sum hout
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have e1 : X.card * (2 * X.card) = 2 * (X.card * X.card) := by ring
  have e2 : X.card * (2 * W) = 2 * (X.card * W) := by ring
  have e3 : X.card * (4 * X.card) = 4 * (X.card * X.card) := by ring
  have e4 : X.card * (6 * W) = 6 * (X.card * W) := by ring
  have e5 : (Q \ X).card * (2 * X.card) = 2 * (X.card * (Q \ X).card) := by ring
  have e6 : (Q \ X).card * (2 * k) = 2 * ((Q \ X).card * k) := by ring
  refine ⟨∑ p ∈ X, (X.offDiag.filter (R p)).card, ?_, ?_, ?_⟩ <;> omega

/-- The algebraic part of the `5/12` bound (four cases). All quantities are real:
`a ≥ b ≥ c` the sizes of the classes, `W` and `k` the numbers of distances inside the classes and between
classes, `Aa`, `Ab`, `Ac` the quantities from `class_count`. -/
theorem three_class_arithmetic (a b c W k D Aa Ab Ac : ℝ)
    (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (hb : 1 ≤ b) (hD : W + k ≤ D)
    (hIH : 5 * a ≤ 12 * W + 3)
    (a1 : 2 * (a * a) ≤ 2 * (a * W) + Aa + 2 * a)
    (a2 : 4 * (a * a) ≤ 6 * (a * W) + Aa + 4 * a)
    (a3 : 2 * (a * (b + c)) + Aa + 2 * a ≤ 2 * ((b + c) * k) + 2 * (a * a))
    (b1 : 2 * (b * b) ≤ 2 * (b * W) + Ab + 2 * b)
    (b2 : 4 * (b * b) ≤ 6 * (b * W) + Ab + 4 * b)
    (b3 : 2 * (b * (a + c)) + Ab + 2 * b ≤ 2 * ((a + c) * k) + 2 * (b * b))
    (c1 : 2 * (c * c) ≤ 2 * (c * W) + Ac + 2 * c)
    (c3 : 2 * (c * (a + b)) + Ac + 2 * c ≤ 2 * ((a + b) * k) + 2 * (c * c))
    (t7 : 2 * ((b + c) * a) + 2 * (b + c) ≤ 2 * (a * k) + 2 * ((b + c) * (b + c)))
    (dp : a * b ≤ a * k + b * W) :
    5 * (a + b + c) ≤ 12 * D + 3 := by
  have ha : 1 ≤ a := hb.trans hba
  have hn : 0 < a + b + c := by linarith
  have hDa : a * (W + k) ≤ a * D := mul_le_mul_of_nonneg_left hD (by linarith)
  have hDn : (a + b + c) * (W + k) ≤ (a + b + c) * D := mul_le_mul_of_nonneg_left hD hn.le
  by_cases h1 : 5 * c ≤ 2 * b
  · -- case 1: we delete the small class and use the two-part lemma
    have p1 : 0 ≤ (a - b) * (12 * W + 3 - 5 * a) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ a * (2 * b - 5 * c) := mul_nonneg (by linarith) (by linarith)
    have key : a * (5 * (a + b + c) - 3) ≤ a * (12 * D) := by linarith
    have := le_of_mul_le_mul_left key (by linarith : (0 : ℝ) < a)
    linarith
  · push Not at h1
    by_cases h2 : a ≤ b + c
    · -- case 3: the large class does not exceed half
      have hAb : 2 * (b * b) - 2 * b - 2 * (b * W) + (b + c - a) * (b - 1 - 2 * W) ≤ Ab := by
        rcases le_or_gt (b - 1 - 2 * W) 0 with hneg | hpos
        · have : (b + c - a) * (b - 1 - 2 * W) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
          linarith
        · have : 0 ≤ (2 * b - (b + c - a)) * (b - 1 - 2 * W) :=
            mul_nonneg (by linarith) hpos.le
          linarith
      have p1 : 0 ≤ (a - b) * (a + 2 * c) := mul_nonneg (by linarith) (by linarith)
      have p2 : 0 ≤ (5 * c - 2 * b) * (b - c) := mul_nonneg (by linarith) (by linarith)
      have key : (a + b + c) * (5 * (a + b + c) - 3) ≤ (a + b + c) * (12 * D) := by linarith
      have := le_of_mul_le_mul_left key hn
      linarith
    · push Not at h2
      by_cases h3 : 12 * (b + c) ≤ 7 * a
      · -- case 2: the large class dominates; its points see the rest at many distances
        have p1 : 0 ≤ a * (12 * W + 3 - 5 * a) := mul_nonneg (by linarith) (by linarith)
        have p2 : 0 ≤ (b + c) * (7 * a - 12 * (b + c)) := mul_nonneg (by linarith) (by linarith)
        have key : a * (5 * (a + b + c) - 3) ≤ a * (12 * D) := by linarith
        have := le_of_mul_le_mul_left key (by linarith : (0 : ℝ) < a)
        linarith
      · -- case 4
        push Not at h3
        have hAa : 2 * (a * a) - 2 * a - 2 * (a * W) + (a + b + c) * (a - 1 - 2 * W) ≤ Aa := by
          rcases le_or_gt (a - 1 - 2 * W) 0 with hneg | hpos
          · have : (a + b + c) * (a - 1 - 2 * W) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hn.le hneg
            linarith
          · have : 0 ≤ (2 * a - (a + b + c)) * (a - 1 - 2 * W) :=
              mul_nonneg (by linarith) hpos.le
            linarith
        have p1 : 0 ≤ (12 * (b + c) - 7 * a) * (14 * a - 11 * (b + c)) :=
          mul_nonneg (by linarith) (by linarith)
        have p2 : 0 ≤ (5 * c - 2 * b) * (5 * b - 2 * c) := mul_nonneg (by linarith) (by linarith)
        have p3 := sq_nonneg (b + c)
        have key : (a + b + c) * (5 * (a + b + c) - 3) ≤ (a + b + c) * (12 * D) := by linarith
        have := le_of_mul_le_mul_left key hn
        linarith

/-- The core: three disjoint classes `A`, `B`, `C` with `|A| ≥ |B| ≥ |C|`, `|B| ≥ 1`. -/
theorem three_classes_core (A B C : Finset Plane) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hc : NoThreeCollinear (A ∪ B ∪ C)) (W k D : ℕ)
    (hWA : ∀ p ∈ A, ((A.erase p).image (dist p)).card ≤ W)
    (hWB : ∀ p ∈ B, ((B.erase p).image (dist p)).card ≤ W)
    (hWC : ∀ p ∈ C, ((C.erase p).image (dist p)).card ≤ W)
    (hkA : ∀ p ∈ A, ((B ∪ C).image (dist p)).card ≤ k)
    (hkB : ∀ p ∈ B, ((A ∪ C).image (dist p)).card ≤ k)
    (hkC : ∀ p ∈ C, ((A ∪ B).image (dist p)).card ≤ k)
    (hD : W + k ≤ D) (hIH : 5 * A.card ≤ 12 * W + 3)
    (hkAB : (distancesBetween A B).card ≤ k) (hDB : numDistances B ≤ W)
    (hba : B.card ≤ A.card) (hcb : C.card ≤ B.card) (hb : 0 < B.card) :
    5 * (A.card + B.card + C.card) ≤ 12 * D + 3 := by
  classical
  set Q := A ∪ B ∪ C with hQ
  have hABC : Disjoint (A ∪ B) C := disjoint_union_left.2 ⟨hAC, hBC⟩
  have hQc : Q.card = A.card + B.card + C.card := by
    rw [hQ, card_union_of_disjoint hABC, card_union_of_disjoint hAB]
  have hABQ : A ∪ B ⊆ Q := subset_union_left
  have hAQ : A ⊆ Q := subset_union_left.trans hABQ
  have hBQ : B ⊆ Q := subset_union_right.trans hABQ
  have hCQ : C ⊆ Q := subset_union_right
  have hmem : ∀ p ∈ Q, p ∈ A ∨ p ∈ B ∨ p ∈ C := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · rcases mem_union.1 h with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · exact Or.inr (Or.inr h)
  have cA : (Q \ A).card = B.card + C.card := by rw [card_sdiff_of_subset hAQ]; omega
  have cB : (Q \ B).card = A.card + C.card := by rw [card_sdiff_of_subset hBQ]; omega
  have cC : (Q \ C).card = A.card + B.card := by rw [card_sdiff_of_subset hCQ]; omega
  obtain ⟨Aa, a1, a2, a3⟩ := class_count Q A hAQ hc W k hWA (by
    intro p hp
    obtain ⟨hpQ, hpA⟩ := mem_sdiff.1 hp
    rcases hmem p hpQ with h | h | h
    · exact absurd h hpA
    · exact (card_le_card (image_subset_image subset_union_left)).trans (hkB p h)
    · exact (card_le_card (image_subset_image subset_union_left)).trans (hkC p h))
  obtain ⟨Ab, b1, b2, b3⟩ := class_count Q B hBQ hc W k hWB (by
    intro p hp
    obtain ⟨hpQ, hpB⟩ := mem_sdiff.1 hp
    rcases hmem p hpQ with h | h | h
    · exact (card_le_card (image_subset_image subset_union_left)).trans (hkA p h)
    · exact absurd h hpB
    · exact (card_le_card (image_subset_image subset_union_right)).trans (hkC p h))
  obtain ⟨Ac, c1, -, c3⟩ := class_count Q C hCQ hc W k hWC (by
    intro p hp
    obtain ⟨hpQ, hpC⟩ := mem_sdiff.1 hp
    rcases hmem p hpQ with h | h | h
    · exact (card_le_card (image_subset_image subset_union_right)).trans (hkA p h)
    · exact (card_le_card (image_subset_image subset_union_right)).trans (hkB p h)
    · exact absurd h hpC)
  rw [cA] at a3
  rw [cB] at b3
  rw [cC] at c3
  -- the points of the large class see the rest
  have hBCc : (B ∪ C).card = B.card + C.card := card_union_of_disjoint hBC
  have hBCQ : B ∪ C ⊆ Q := union_subset hBQ hCQ
  have cT : (Q \ (B ∪ C)).card = A.card := by rw [card_sdiff_of_subset hBCQ]; omega
  obtain ⟨At, -, -, t3⟩ := class_count Q (B ∪ C) hBCQ hc (B ∪ C).card k
    (fun p _ => card_image_le.trans (card_erase_le)) (by
      intro p hp
      obtain ⟨hpQ, hpT⟩ := mem_sdiff.1 hp
      rcases hmem p hpQ with h | h | h
      · exact hkA p h
      · exact absurd (mem_union_left _ h) hpT
      · exact absurd (mem_union_right _ h) hpT)
  rw [cT, hBCc] at t3
  have t7 : 2 * ((B.card + C.card) * A.card) + 2 * (B.card + C.card) ≤
      2 * (A.card * k) + 2 * ((B.card + C.card) * (B.card + C.card)) := by omega
  -- the two-part lemma for A and B
  have dp := two_parts A B hAB fun x hx y hy z hz => hc x (hABQ hx) y (hABQ hy) z (hABQ hz)
  have dp' : A.card * B.card ≤ A.card * k + B.card * W :=
    dp.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hkAB) (Nat.mul_le_mul_left _ hDB))
  have key := three_class_arithmetic (A.card : ℝ) B.card C.card W k D Aa Ab Ac
    (Nat.cast_nonneg _) (by exact_mod_cast hcb) (by exact_mod_cast hba) (by exact_mod_cast hb)
    (by exact_mod_cast hD) (by exact_mod_cast hIH)
    (by exact_mod_cast a1) (by exact_mod_cast a2) (by exact_mod_cast a3)
    (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast b3)
    (by exact_mod_cast c1) (by exact_mod_cast c3) (by exact_mod_cast t7) (by exact_mod_cast dp')
  exact_mod_cast key

theorem distances_mono {A B : Finset Plane} (h : A ⊆ B) : distances A ⊆ distances B := by
  classical
  intro r hr
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hr
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
  exact dist_mem (h hp) (h hq) hne

theorem order_three (f : Fin 3 → ℕ) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ f l ≤ f j ∧ f j ≤ f i := by
  rcases le_total (f 0) (f 1) with h01 | h01 <;> rcases le_total (f 1) (f 2) with h12 | h12 <;>
    rcases le_total (f 0) (f 2) with h02 | h02
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h01, h12⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h01, h12⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h02, h12⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, h01⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h02⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h12, h02⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, h01⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, h01⟩

theorem fin3_cover : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → ∀ m : Fin 3,
    m = i ∨ m = j ∨ m = l := by decide

/-- **The `5/12` bound for hereditary families with at most three classes.** If every set in the
family with at least two points splits into classes `X 0`, `X 1`, `X 2` (at least two nonempty)
such that no distance occurs both inside a class and between classes, then every
set in the family with no three collinear points has `5n ≤ 12·D + 3`. -/
theorem three_classes_bound (Cl : Finset Plane → Prop)
    (hered : ∀ Q, Cl Q → ∀ S, S ⊆ Q → Cl S)
    (hsplit : ∀ Q, Cl Q → 2 ≤ Q.card → ∃ X : Fin 3 → Finset Plane,
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ Q = X 0 ∪ X 1 ∪ X 2 ∧
      (∃ i j, i ≠ j ∧ (X i).Nonempty ∧ (X j).Nonempty) ∧
      Disjoint (univ.biUnion fun m => distances (X m))
        ((univ.filter fun z : Fin 3 × Fin 3 => z.1 ≠ z.2).biUnion fun z =>
          distancesBetween (X z.1) (X z.2))) :
    ∀ Q, Cl Q → NoThreeCollinear Q → 2 ≤ Q.card → 5 * Q.card ≤ 12 * numDistances Q + 3 := by
  classical
  suffices key : ∀ n, ∀ Q : Finset Plane, Q.card = n → Cl Q → NoThreeCollinear Q →
      2 ≤ Q.card → 5 * Q.card ≤ 12 * numDistances Q + 3 from fun Q => key Q.card Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro Q hn hQ hc h2
  have hD1 : 1 ≤ numDistances Q := by
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by omega : 1 < Q.card)
    exact card_pos.2 ⟨_, dist_mem hp hq hpq⟩
  rcases Nat.lt_or_ge Q.card 4 with h4 | h4
  · omega
  obtain ⟨X, hdisj, hQX, ⟨i₀, j₀, hij₀, hi₀, hj₀⟩, hsep⟩ := hsplit Q hQ h2
  obtain ⟨i, j, l, hij, hil, hjl, hlj, hji⟩ := order_three fun m => (X m).card
  have hlj' : (X l).card ≤ (X j).card := hlj
  have hji' : (X j).card ≤ (X i).card := hji
  have hcov := fin3_cover i j l hij hil hjl
  have hXQ : ∀ m, X m ⊆ Q := by
    intro m p hp
    rw [hQX]
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) m with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ hp)
    · exact mem_union_left _ (mem_union_right _ hp)
    · exact mem_union_right _ hp
  have hQ' : Q = X i ∪ X j ∪ X l := by
    ext p
    constructor
    · intro hp
      have hex : ∃ m, p ∈ X m := by
        rw [hQX] at hp
        rcases mem_union.1 hp with h | h
        · rcases mem_union.1 h with h | h
          exacts [⟨0, h⟩, ⟨1, h⟩]
        · exact ⟨2, h⟩
      obtain ⟨m, hm⟩ := hex
      rcases hcov m with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hm)
      · exact mem_union_left _ (mem_union_right _ hm)
      · exact mem_union_right _ hm
    · intro hp
      rcases mem_union.1 hp with h | h
      · rcases mem_union.1 h with h | h
        exacts [hXQ i h, hXQ j h]
      · exact hXQ l h
  have hcard : Q.card = (X i).card + (X j).card + (X l).card := by
    have e1 : (X i ∪ X j ∪ X l).card = (X i).card + (X j).card + (X l).card := by
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hdisj i l hil, hdisj j l hjl⟩),
        card_union_of_disjoint (hdisj i j hij)]
    rw [← e1, ← hQ']
  set Win := univ.biUnion fun m => distances (X m) with hWin
  set Cr := (univ.filter fun z : Fin 3 × Fin 3 => z.1 ≠ z.2).biUnion fun z =>
    distancesBetween (X z.1) (X z.2) with hCr
  have hWsub : ∀ m, distances (X m) ⊆ Win := fun m r hr => mem_biUnion.2 ⟨m, mem_univ _, hr⟩
  have hCsub : ∀ m m', m ≠ m' → distancesBetween (X m) (X m') ⊆ Cr := fun m m' hne r hr =>
    mem_biUnion.2 ⟨(m, m'), mem_filter.2 ⟨mem_univ _, hne⟩, hr⟩
  have hWD : Win.card + Cr.card ≤ numDistances Q := by
    rw [← card_union_of_disjoint hsep]
    refine card_le_card fun r hr => ?_
    rcases mem_union.1 hr with h | h
    · obtain ⟨m, -, hm⟩ := mem_biUnion.1 h
      exact distances_mono (hXQ m) hm
    · obtain ⟨z, hz, hr'⟩ := mem_biUnion.1 h
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hr'
      obtain ⟨hp, hq⟩ := mem_product.1 hpq
      exact dist_mem (hXQ _ hp) (hXQ _ hq) fun e =>
        disjoint_left.1 (hdisj _ _ (mem_filter.1 hz).2) hp (by rw [e]; exact hq)
  have hWpin : ∀ m, ∀ p ∈ X m, (((X m).erase p).image (dist p)).card ≤ Win.card := by
    intro m p hp
    refine card_le_card fun r hr => hWsub m ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    exact dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
  have hkpin : ∀ m m' m'', m ≠ m' → m ≠ m'' → ∀ p ∈ X m,
      ((X m' ∪ X m'').image (dist p)).card ≤ Cr.card := by
    intro m m' m'' h1 h2' p hp
    refine card_le_card fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    rcases mem_union.1 hq with h | h
    · exact hCsub m m' h1 (mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, h⟩, rfl⟩)
    · exact hCsub m m'' h2' (mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, h⟩, rfl⟩)
  have hbpos : 0 < (X j).card := by
    by_contra h0
    have hj0 : (X j).card = 0 := by omega
    have hl0 : (X l).card = 0 := by omega
    have e1 : ∀ m, (X m).Nonempty → m = i := by
      intro m hm
      have hpos := card_pos.2 hm
      rcases hcov m with h | h | h
      · exact h
      · rw [h] at hpos; omega
      · rw [h] at hpos; omega
    exact hij₀ ((e1 _ hi₀).trans (e1 _ hj₀).symm)
  have hapos : 2 ≤ (X i).card := by omega
  have hIH : 5 * (X i).card ≤ 12 * Win.card + 3 := by
    have h := ih (X i).card (by omega) (X i) rfl (hered Q hQ _ (hXQ i))
      (fun a ha b hb c hc' => hc a (hXQ i ha) b (hXQ i hb) c (hXQ i hc')) hapos
    have h' : numDistances (X i) ≤ Win.card := card_le_card (hWsub i)
    omega
  have hcQ : NoThreeCollinear (X i ∪ X j ∪ X l) := hQ' ▸ hc
  have hfin := three_classes_core (X i) (X j) (X l) (hdisj i j hij) (hdisj i l hil)
    (hdisj j l hjl) hcQ Win.card Cr.card (numDistances Q)
    (hWpin i) (hWpin j) (hWpin l)
    (hkpin i j l hij hil) (hkpin j i l hij.symm hjl) (hkpin l i j hil.symm hjl.symm)
    hWD hIH (card_le_card (hCsub i j hij)) (card_le_card (hWsub j)) hji' hlj' hbpos
  omega

end Erdos1082
