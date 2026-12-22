import Erdos1082.Diameter

/-!
# Two parts: the bipartition inequality

* `two_parts`: for disjoint `A`, `B`, with `A ∪ B` having no three collinear points,
  `|A|·|B| ≤ |A|·k + |B|·D(B)`, where `k` is the number of distances between `A` and `B`.
* `bipartition_bound`: if no distance between the parts also occurs inside a part,
  and the larger part satisfies the bound `n/2`, then the union satisfies it too.
* `bound_from_bipartitions`: a hereditary class of sets in which every set splits like this
  satisfies the bound `n/2` (the abstract form of the Wu–Peng argument for rational points).
* `minimal_counterexample_no_bipartition`: in a minimal counterexample, every split into two has a
  distance that occurs both between the parts and inside a part.
* `minimal_counterexample_covering`: in a minimal counterexample, `2k` points cannot cover all
  occurrences of `k` distances.
-/

open Finset

namespace Erdos1082

/-- The distances between the points of `A` and the points of `B`. -/
noncomputable def distancesBetween (A B : Finset Plane) : Finset ℝ := by
  classical
  exact (A ×ˢ B).image fun p => dist p.1 p.2

theorem distancesBetween_comm (A B : Finset Plane) : distancesBetween A B = distancesBetween B A := by
  classical
  ext r
  simp only [distancesBetween, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq⟩, rfl⟩
    exact ⟨q, p, ⟨hq, hp⟩, dist_comm q p⟩
  · rintro ⟨p, q, ⟨hp, hq⟩, rfl⟩
    exact ⟨q, p, ⟨hq, hp⟩, dist_comm q p⟩

/-- Counting at a point: `2|S| ≤ 2·(distinct distances from p to S) + ordered pairs equidistant from p`. -/
theorem pinned_count (S : Finset Plane) (p : Plane) : by
    classical exact 2 * S.card ≤ 2 * (S.image (dist p)).card +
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
  have hterm : ∀ r ∈ I, 2 * (F r).card ≤ (F r).offDiag.card + 2 := by
    intro r _
    rw [offDiag_card]
    generalize (F r).card = m
    rcases m with _ | _ | m
    · simp
    · simp
    · have : (m + 1 + 1) * (m + 1 + 1) - (m + 1 + 1) = m * m + 3 * m + 2 := by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
      omega
  have h4 : 2 * S.card ≤ ∑ r ∈ I, (F r).offDiag.card + 2 * I.card := by
    rw [← hsum, mul_sum]
    calc ∑ r ∈ I, 2 * (F r).card ≤ ∑ r ∈ I, ((F r).offDiag.card + 2) := sum_le_sum hterm
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm I.card 2]
  omega

theorem two_parts (A B : Finset Plane) (hd : Disjoint A B) (hc : NoThreeCollinear (A ∪ B)) :
    A.card * B.card ≤ A.card * (distancesBetween A B).card + B.card * numDistances B := by
  classical
  set P := A ∪ B with hP
  set R : Plane → Plane × Plane → Prop := fun p q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2
  -- at each point
  have hpin : ∀ p ∈ P, 2 * (B.erase p).card ≤
      2 * ((B.erase p).image (dist p)).card + (B.offDiag.filter (R p)).card := by
    intro p _
    refine (pinned_count (B.erase p) p).trans (Nat.add_le_add_left (card_le_card fun q hq => ?_) _)
    simp only [mem_filter, mem_offDiag, mem_erase] at hq ⊢
    exact ⟨⟨hq.1.1.2, hq.1.2.1.2, hq.1.2.2⟩, hq.1.1.1.symm, hq.1.2.1.1.symm, hq.2⟩
  -- witnesses: at most two per pair
  have h2 : ∑ p ∈ P, (B.offDiag.filter (R p)).card = ∑ q ∈ B.offDiag, (P.filter fun p => R p q).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have h3 : ∑ q ∈ B.offDiag, (P.filter fun p => R p q).card ≤ B.offDiag.card * 2 := by
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hcon)
    simp only [mem_filter] at ha hb hc'
    exact hc a ha.1 b hb.1 c hc'.1 hab hac hbc
      (collinear_on_perpBisectors (mem_offDiag.1 hq).2.2 ha.2.2.2 hb.2.2.2 hc'.2.2.2)
  have h4 : B.offDiag.card = B.card * (B.card - 1) := by
    rw [offDiag_card, Nat.mul_sub, mul_one]
  -- the sum over A and over B
  have hA : ∀ p ∈ A, 2 * B.card ≤ 2 * (distancesBetween A B).card + (B.offDiag.filter (R p)).card := by
    intro p hp
    have hpB : p ∉ B := disjoint_left.1 hd hp
    have h5 := hpin p (mem_union_left _ hp)
    rw [erase_eq_of_notMem hpB] at h5
    have h6 : (B.image (dist p)).card ≤ (distancesBetween A B).card := by
      refine card_le_card fun r hr => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
      exact mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩
    omega
  have hB : ∀ p ∈ B, 2 * (B.card - 1) ≤ 2 * numDistances B + (B.offDiag.filter (R p)).card := by
    intro p hp
    have h5 := hpin p (mem_union_right _ hp)
    rw [card_erase_of_mem hp] at h5
    have h6 : ((B.erase p).image (dist p)).card ≤ numDistances B := by
      refine card_le_card fun r hr => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
      exact dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
    omega
  have hsA : A.card * (2 * B.card) ≤
      A.card * (2 * (distancesBetween A B).card) + ∑ p ∈ A, (B.offDiag.filter (R p)).card := by
    calc A.card * (2 * B.card) = ∑ _p ∈ A, 2 * B.card := by simp
      _ ≤ ∑ p ∈ A, (2 * (distancesBetween A B).card + (B.offDiag.filter (R p)).card) := sum_le_sum hA
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hsB : B.card * (2 * (B.card - 1)) ≤
      B.card * (2 * numDistances B) + ∑ p ∈ B, (B.offDiag.filter (R p)).card := by
    calc B.card * (2 * (B.card - 1)) = ∑ _p ∈ B, 2 * (B.card - 1) := by simp
      _ ≤ ∑ p ∈ B, (2 * numDistances B + (B.offDiag.filter (R p)).card) := sum_le_sum hB
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hsum : ∑ p ∈ P, (B.offDiag.filter (R p)).card =
      ∑ p ∈ A, (B.offDiag.filter (R p)).card + ∑ p ∈ B, (B.offDiag.filter (R p)).card :=
    sum_union hd
  have h7 : ∑ p ∈ A, (B.offDiag.filter (R p)).card + ∑ p ∈ B, (B.offDiag.filter (R p)).card ≤
      B.card * (B.card - 1) * 2 := by
    rw [← hsum, h2, ← h4]; exact h3
  have e1 : A.card * (2 * B.card) = 2 * (A.card * B.card) := by ring
  have e2 : B.card * (2 * (B.card - 1)) = B.card * (B.card - 1) * 2 := by ring
  have e3 : A.card * (2 * (distancesBetween A B).card) = 2 * (A.card * (distancesBetween A B).card) := by ring
  have e4 : B.card * (2 * numDistances B) = 2 * (B.card * numDistances B) := by ring
  omega

/-- The distances of the union contain the distances between the parts and those inside the parts. -/
theorem distances_union (A B : Finset Plane) (hd : Disjoint A B) :
    distancesBetween A B ∪ (distances A ∪ distances B) ⊆ distances (A ∪ B) := by
  classical
  intro r hr
  rcases mem_union.1 hr with h | h
  · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 h
    obtain ⟨hp, hq⟩ := mem_product.1 hpq
    exact dist_mem (mem_union_left _ hp) (mem_union_right _ hq)
      fun e => disjoint_left.1 hd hp (e ▸ hq)
  · rcases mem_union.1 h with h | h
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 h
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
      exact dist_mem (mem_union_left _ hp) (mem_union_left _ hq) hne
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 h
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
      exact dist_mem (mem_union_right _ hp) (mem_union_right _ hq) hne

theorem bipartition_bound (A B : Finset Plane) (hd : Disjoint A B)
    (hc : NoThreeCollinear (A ∪ B)) (hBA : B.card ≤ A.card)
    (hsep : Disjoint (distancesBetween A B) (distances A ∪ distances B))
    (hA : A.card / 2 ≤ numDistances A) : (A ∪ B).card / 2 ≤ numDistances (A ∪ B) := by
  classical
  have h1 := two_parts A B hd hc
  set W := (distances A ∪ distances B).card with hW
  set k := (distancesBetween A B).card with hk
  have h2 : k + W ≤ numDistances (A ∪ B) := by
    have := card_le_card (distances_union A B hd)
    rwa [card_union_of_disjoint hsep] at this
  have h3 : numDistances A ≤ W := card_le_card subset_union_left
  have h4 : numDistances B ≤ W := card_le_card subset_union_right
  have h5 : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hd
  by_contra hcon
  have h6 : 2 * numDistances (A ∪ B) + 2 ≤ A.card + B.card := by omega
  have h7 : A.card ≤ 2 * W + 1 := by omega
  -- pass to real numbers
  have r1 : (A.card : ℝ) * B.card ≤ A.card * k + B.card * W := by
    have : A.card * B.card ≤ A.card * k + B.card * W :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h4) _)
    exact_mod_cast this
  have r2 : 2 * (k : ℝ) + 2 * W + 2 ≤ A.card + B.card := by
    have : 2 * k + 2 * W + 2 ≤ A.card + B.card := by omega
    exact_mod_cast this
  have r3 : (A.card : ℝ) ≤ 2 * W + 1 := by exact_mod_cast h7
  have r4 : (B.card : ℝ) ≤ A.card := by exact_mod_cast hBA
  have r5 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have r6 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have s1 : (A.card : ℝ) * (2 * k) ≤ A.card * (A.card + B.card - 2 * W - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) r5
  have s2 : ((A.card : ℝ) - B.card) * (A.card - 1) ≤ (A.card - B.card) * (2 * W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have s3 : (A.card : ℝ) + B.card ≤ 0 := by linarith
  have s4 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have s5 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  linarith

/-- Abstract form: a hereditary class in which every set with at least two points splits into
two nonempty parts with no common distances between "between the parts" and "inside the parts". -/
theorem bound_from_bipartitions (C : Finset Plane → Prop)
    (hered : ∀ Q, C Q → ∀ S, S ⊆ Q → C S)
    (hsplit : ∀ Q, C Q → 2 ≤ Q.card → ∃ A B : Finset Plane, Disjoint A B ∧ A ∪ B = Q ∧
      A.Nonempty ∧ B.Nonempty ∧ Disjoint (distancesBetween A B) (distances A ∪ distances B)) :
    ∀ Q, C Q → NoThreeCollinear Q → Q.card / 2 ≤ numDistances Q := by
  classical
  suffices key : ∀ n, ∀ Q : Finset Plane, Q.card = n → C Q → NoThreeCollinear Q →
      Q.card / 2 ≤ numDistances Q from fun Q => key Q.card Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro Q hn hQ hc
  rcases Nat.lt_or_ge Q.card 2 with h2 | h2
  · have : Q.card / 2 = 0 := by omega
    omega
  obtain ⟨A, B, hd, hAB, hAne, hBne, hsep⟩ := hsplit Q hQ h2
  have hcard : A.card + B.card = Q.card := by rw [← hAB, card_union_of_disjoint hd]
  have hApos := hAne.card_pos
  have hBpos := hBne.card_pos
  have hsubA : A ⊆ Q := hAB ▸ subset_union_left
  have hsubB : B ⊆ Q := hAB ▸ subset_union_right
  have hcA : NoThreeCollinear A := fun a ha b hb c hc' => hc a (hsubA ha) b (hsubA hb) c (hsubA hc')
  have hcB : NoThreeCollinear B := fun a ha b hb c hc' => hc a (hsubB ha) b (hsubB hb) c (hsubB hc')
  have iA : A.card / 2 ≤ numDistances A :=
    ih A.card (by omega) A rfl (hered Q hQ A hsubA) hcA
  have iB : B.card / 2 ≤ numDistances B :=
    ih B.card (by omega) B rfl (hered Q hQ B hsubB) hcB
  clear ih
  rcases le_total B.card A.card with hle | hle
  · have := bipartition_bound A B hd (hAB ▸ hc) hle hsep iA
    rwa [hAB] at this
  · have hsep' : Disjoint (distancesBetween B A) (distances B ∪ distances A) := by
      rwa [distancesBetween_comm, union_comm]
    have hBA' : B ∪ A = Q := by rw [union_comm]; exact hAB
    have := bipartition_bound B A hd.symm (hBA' ▸ hc) hle hsep' iB
    rwa [hBA'] at this

theorem minimal_counterexample_no_bipartition (Q : Finset Plane) (hQ : NoThreeCollinear Q)
    (hlt : numDistances Q < Q.card / 2)
    (hmin : ∀ S : Finset Plane, S.card < Q.card → NoThreeCollinear S → S.card / 2 ≤ numDistances S)
    (A B : Finset Plane) (hd : Disjoint A B) (hAB : A ∪ B = Q) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ d ∈ distancesBetween A B, d ∈ distances A ∨ d ∈ distances B := by
  classical
  by_contra hcon
  push Not at hcon
  have hsep : Disjoint (distancesBetween A B) (distances A ∪ distances B) :=
    disjoint_left.2 fun d hd' h => by
      rcases mem_union.1 h with h | h
      exacts [(hcon d hd').1 h, (hcon d hd').2 h]
  have hcard : A.card + B.card = Q.card := by rw [← hAB, card_union_of_disjoint hd]
  have hApos := hA.card_pos
  have hBpos := hB.card_pos
  have hsubA : A ⊆ Q := hAB ▸ subset_union_left
  have hsubB : B ⊆ Q := hAB ▸ subset_union_right
  have iA : A.card / 2 ≤ numDistances A :=
    hmin A (by omega) fun a ha b hb c hc' => hQ a (hsubA ha) b (hsubA hb) c (hsubA hc')
  have iB : B.card / 2 ≤ numDistances B :=
    hmin B (by omega) fun a ha b hb c hc' => hQ a (hsubB ha) b (hsubB hb) c (hsubB hc')
  rcases le_total B.card A.card with hle | hle
  · have := bipartition_bound A B hd (hAB ▸ hQ) hle hsep iA
    rw [hAB] at this
    omega
  · have hsep' : Disjoint (distancesBetween B A) (distances B ∪ distances A) := by
      rwa [distancesBetween_comm, union_comm]
    have hBA' : B ∪ A = Q := by rw [union_comm]; exact hAB
    have := bipartition_bound B A hd.symm (hBA' ▸ hQ) hle hsep' iB
    rw [hBA'] at this
    omega

/-- In a minimal counterexample, `2k` points cannot cover all occurrences of `k` distances. -/
theorem minimal_counterexample_covering (A : Finset Plane) (hA : NoThreeCollinear A)
    (hlt : numDistances A < A.card / 2)
    (hmin : ∀ B : Finset Plane, B.card < A.card → NoThreeCollinear B → B.card / 2 ≤ numDistances B)
    (S : Finset ℝ) (hS : S ⊆ distances A) (hne : S.Nonempty) (X : Finset Plane)
    (hX : X.card ≤ 2 * S.card) :
    ∃ d ∈ S, ∃ p ∈ A, ∃ q ∈ A, dist p q = d ∧ p ∉ X ∧ q ∉ X := by
  classical
  by_contra hc
  push Not at hc
  set B := A \ X with hB
  have hBA : B ⊆ A := sdiff_subset
  have hsub : distances B ⊆ distances A \ S := by
    intro r hr
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hr
    obtain ⟨hp, hq, hne'⟩ := mem_offDiag.1 hpq
    simp only at hp hq hne'
    refine mem_sdiff.2 ⟨dist_mem (hBA hp) (hBA hq) hne', fun hmem => ?_⟩
    exact (mem_sdiff.1 hq).2 (hc _ hmem p (hBA hp) q (hBA hq) rfl (mem_sdiff.1 hp).2)
  have h1 : numDistances B + S.card ≤ numDistances A := by
    have h : (distances B).card ≤ (distances A).card - S.card := by
      have h0 := card_le_card hsub
      rwa [card_sdiff_of_subset hS] at h0
    have h' : S.card ≤ (distances A).card := card_le_card hS
    show (distances B).card + S.card ≤ (distances A).card
    omega
  have hSpos := hne.card_pos
  have h2 : A.card ≤ B.card + X.card := by
    have h0 : A.card - X.card ≤ B.card := le_card_sdiff X A
    omega
  rcases (card_le_card hBA).lt_or_eq with h3 | h3
  · have := hmin B h3 fun a ha b hb c hc' => hA a (hBA ha) b (hBA hb) c (hBA hc')
    omega
  · have hBeq : B = A := eq_of_subset_of_card_le hBA h3.ge
    rw [hBeq] at h1
    omega

end Erdos1082
