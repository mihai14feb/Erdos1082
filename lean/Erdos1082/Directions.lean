import Erdos1082.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Directions (slopes) of a set with no three collinear points

The direction of the segment `(a, b)` is the vector line spanned by `b − a` (a point of `Projectivization ℝ Plane`).

* `dirFiber_injOn_fst`: two parallel segments do not have a common endpoint (otherwise three collinear points), so
  the (oriented) segments with the same direction have distinct first endpoints;
* `dirFiber_even`: the oriented segments with the same direction are even in number (reversing the orientation);
* `dirFiber_card_le`: a direction contains at most `2⌊N/2⌋` oriented segments (at most `⌊N/2⌋` segments);
* `directions_bound`: `N(N−1) ≤ 2⌊N/2⌋ · ν`, where `ν` = the number of directions;
* `directions_odd`: for odd `N`, `ν ≥ N`;
* `directions_equality`: if `N` is odd and `ν = N`, each direction contains exactly `N − 1` oriented
  segments, that is, exactly `(N−1)/2` segments, and leaves a single point unpaired.

Item (a) of the sixth round. Without Zhou.
-/

open Finset

namespace Erdos1082

open Classical

/-- A fixed nonzero vector (used only for the degenerate pairs). -/
noncomputable def unitVec : Plane := EuclideanSpace.single 0 1

theorem unitVec_ne_zero : unitVec ≠ 0 := by
  unfold unitVec
  intro h
  have := congrArg (fun v : Plane => v 0) h
  simp at this

/-- The direction of the oriented segment `(a, b)`. -/
noncomputable def segDirection (p : Plane × Plane) : Projectivization ℝ Plane :=
  if h : p.2 - p.1 ≠ 0 then Projectivization.mk ℝ (p.2 - p.1) h
  else Projectivization.mk ℝ unitVec unitVec_ne_zero

/-- The set of directions determined by `S`. -/
noncomputable def directions (S : Finset Plane) : Finset (Projectivization ℝ Plane) := S.offDiag.image segDirection

/-- The number of directions. -/
noncomputable def numDirections (S : Finset Plane) : ℕ := (directions S).card

theorem segDirection_eq {a b : Plane} (h : a ≠ b) :
    segDirection (a, b) = Projectivization.mk ℝ (b - a) (sub_ne_zero.2 (Ne.symm h)) := by
  unfold segDirection
  simp only [ne_eq]
  rw [dite_eq_left (sub_ne_zero.2 (Ne.symm h))]

theorem segDirection_swap {a b : Plane} (h : a ≠ b) : segDirection (b, a) = segDirection (a, b) := by
  rw [segDirection_eq h, segDirection_eq (Ne.symm h)]
  apply (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).2
  refine ⟨-1, ?_⟩
  simp

/-- If `(a, b)` and `(a, c)` have the same direction, then `a, b, c` are collinear. -/
theorem collinear_of_segDirection {a b c : Plane} (hab : a ≠ b) (hac : a ≠ c)
    (h : segDirection (a, b) = segDirection (a, c)) : Collinear ℝ ({a, b, c} : Set Plane) := by
  rw [segDirection_eq hab, segDirection_eq hac] at h
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).1 h
  -- ht : (t : ℝˣ) • (c - a) = b - a
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨c - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨(t : ℝ), ?_⟩
    rw [vadd_eq_add, ← Units.smul_def, ht]
    abel
  · exact ⟨1, by simp⟩

/-- The fiber of a direction. -/
noncomputable def dirFiber (S : Finset Plane) (d : Projectivization ℝ Plane) : Finset (Plane × Plane) :=
  S.offDiag.filter fun p => segDirection p = d

theorem dirFiber_injOn_fst (S : Finset Plane) (hS : NoThreeCollinear S) (d : Projectivization ℝ Plane) :
    Set.InjOn Prod.fst (dirFiber S d : Set (Plane × Plane)) := by
  rintro ⟨a, b⟩ h1 ⟨a', c⟩ h2 (he : a = a')
  subst he
  simp only [dirFiber, coe_filter, mem_offDiag, Set.mem_ofPred_eq] at h1 h2
  obtain ⟨⟨ha, hb, hab⟩, hd1⟩ := h1
  obtain ⟨⟨_, hc, hac⟩, hd2⟩ := h2
  by_contra hne
  have hbc : b ≠ c := fun e => hne (by rw [e])
  exact hS a ha b hb c hc hab hac hbc (collinear_of_segDirection hab hac (hd1.trans hd2.symm))

/-- A fixed-point-free involution on a finite set splits it into pairs: even cardinality. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) →
      Even s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hmap hinv hfix
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    set s' := (s.erase x).erase (f x) with hs'
    have hfx : f x ∈ s.erase x := mem_erase.2 ⟨hfix x hx, hmap x hx⟩
    have hcard : s'.card + 2 = s.card := by
      have h1 : (s.erase x).card + 1 = s.card := card_erase_add_one hx
      have h2 : s'.card + 1 = (s.erase x).card := card_erase_add_one hfx
      omega
    have hsub : s' ⊂ s := by
      refine ⟨fun y hy => mem_of_mem_erase (mem_of_mem_erase hy), fun h => ?_⟩
      have := h hx
      simp [hs'] at this
    have hmem : ∀ y, y ∈ s' ↔ y ∈ s ∧ y ≠ x ∧ y ≠ f x := by
      intro y; simp only [hs', mem_erase]; tauto
    have ih' := ih s' hsub
      (by
        intro y hy
        obtain ⟨hy, hyx, hyfx⟩ := (hmem y).1 hy
        refine (hmem (f y)).2 ⟨hmap y hy, fun e => hyfx ?_, fun e => hyx ?_⟩
        · rw [← e, hinv y hy]
        · rw [← hinv y hy, e, hinv x hx])
      (fun y hy => hinv y ((hmem y).1 hy).1) (fun y hy => hfix y ((hmem y).1 hy).1)
    rw [← hcard]
    exact ih'.add (by norm_num)

theorem dirFiber_even (S : Finset Plane) (d : Projectivization ℝ Plane) : Even (dirFiber S d).card := by
  apply even_card_of_involution Prod.swap
  · rintro ⟨a, b⟩ h
    simp only [dirFiber, mem_filter, mem_offDiag] at h ⊢
    obtain ⟨⟨ha, hb, hab⟩, hd⟩ := h
    exact ⟨⟨hb, ha, Ne.symm hab⟩, by rw [Prod.swap_prod_mk, segDirection_swap hab]; exact hd⟩
  · intro x _; rfl
  · rintro ⟨a, b⟩ h he
    simp only [dirFiber, mem_filter, mem_offDiag] at h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    exact h.1.2.2 he.2

theorem dirFiber_card_le (S : Finset Plane) (hS : NoThreeCollinear S) (d : Projectivization ℝ Plane) :
    (dirFiber S d).card ≤ 2 * (S.card / 2) := by
  have h1 : (dirFiber S d).card ≤ S.card := by
    rw [← card_image_of_injOn (dirFiber_injOn_fst S hS d)]
    apply card_le_card
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    simp only [dirFiber, mem_filter, mem_offDiag] at hp
    exact hp.1.1
  obtain ⟨k, hk⟩ := dirFiber_even S d
  omega

theorem directions_bound (S : Finset Plane) (hS : NoThreeCollinear S) :
    S.card * S.card - S.card ≤ 2 * (S.card / 2) * numDirections S := by
  rw [← offDiag_card]
  apply card_le_mul_card_image_of_maps_to (f := segDirection) (t := directions S)
  · intro p hp
    exact mem_image_of_mem _ hp
  · intro d _
    exact dirFiber_card_le S hS d

/-- For odd `N`, a set with no three collinear points determines at least `N` directions. -/
theorem directions_odd (S : Finset Plane) (hS : NoThreeCollinear S) (hodd : S.card % 2 = 1)
    (h3 : 3 ≤ S.card) : S.card ≤ numDirections S := by
  have h := directions_bound S hS
  have e : 2 * (S.card / 2) = S.card - 1 := by omega
  rw [e] at h
  have e2 : S.card * S.card - S.card = S.card * (S.card - 1) := by
    rw [Nat.mul_sub, mul_one]
  rw [e2, mul_comm (S.card - 1)] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

/-- The equality case: `N` odd and exactly `N` directions ⇒ each direction has exactly `N − 1` oriented
segments (that is, `(N−1)/2` segments), so it leaves exactly one point unpaired. -/
theorem directions_equality (S : Finset Plane) (hS : NoThreeCollinear S) (hodd : S.card % 2 = 1)
    (hν : numDirections S = S.card) : ∀ d ∈ directions S, (dirFiber S d).card = S.card - 1 := by
  have hsum : S.offDiag.card = ∑ d ∈ directions S, (dirFiber S d).card := by
    unfold dirFiber
    exact card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
  have hle : ∀ d ∈ directions S, (dirFiber S d).card ≤ S.card - 1 := by
    intro d _
    have := dirFiber_card_le S hS d
    omega
  rw [offDiag_card] at hsum
  have htot : ∑ d ∈ directions S, (dirFiber S d).card = ∑ _d ∈ directions S, (S.card - 1) := by
    apply le_antisymm (sum_le_sum hle)
    rw [sum_const, smul_eq_mul, ← hsum]
    unfold numDirections at hν
    rw [hν, Nat.mul_sub, mul_one]
  intro d hd
  by_contra hne
  have hlt : (dirFiber S d).card < S.card - 1 := lt_of_le_of_ne (hle d hd) hne
  have := sum_lt_sum hle ⟨d, hd, hlt⟩
  omega

end Erdos1082
