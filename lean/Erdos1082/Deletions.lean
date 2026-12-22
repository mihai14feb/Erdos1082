import Erdos1082.Parity
import Erdos1082.Identity
import Erdos1082.ThreeClasses

/-!
# Reduction by deletions

A point `p` is *perfect* in `S` if no circle centered at `p` contains three points of `S`.

`ThreePerfectHypothesis`: every set with no three collinear points, with `2D+1 ≥ 3` points and `D`
distances, has at least three perfect points. (Without the condition "at least 3 points" the statement would be false
for a single point.)

`deletion_reduction`: the hypothesis implies question (i) of Erdős problem 1082.

The idea (Astra): in a counterexample with the minimum number of points, deleting any point leaves an
odd equality configuration. Counting the pairs (perfect point, deleted point) shows that every
point sees every distance at least twice, hence has exactly two diameters (Hopf–Pannwitz), and
then the number of points is odd (`diameter_parity`), contradiction.
-/

open Finset

namespace Erdos1082

/-- `p` is perfect in `S`: no circle centered at `p` contains three points of `S`. -/
def Perfect (S : Finset Plane) (p : Plane) : Prop :=
  ∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ q₃ ∈ S, q₁ ≠ p → q₂ ≠ p → q₃ ≠ p →
    dist p q₁ = dist p q₂ → dist p q₁ = dist p q₃ → q₁ = q₂ ∨ q₁ = q₃ ∨ q₂ = q₃

/-- The hypothesis of three perfect points (NOT proved). -/
def ThreePerfectHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 3 ≤ S.card → S.card = 2 * numDistances S + 1 →
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      Perfect S p₁ ∧ Perfect S p₂ ∧ Perfect S p₃

/-- If `p` is perfect after the deletion of `q` and `2D` other points remain, then `p` sees every
distance exactly twice among them. -/
theorem perfect_fibers (P : Finset Plane) {p q : Plane} (hp : p ∈ P)
    (hperf : Perfect (P.erase q) p)
    (hcard : ((P.erase q).erase p).card = 2 * numDistances P) :
    ∀ d ∈ distances P, (((P.erase q).erase p).filter fun y => dist p y = d).card = 2 := by
  classical
  have hIsub : ((P.erase q).erase p).image (dist p) ⊆ distances P := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hr
    have hy' := mem_erase.1 hy
    exact dist_mem hp (mem_of_mem_erase hy'.2) hy'.1.symm
  have hle : ∀ d ∈ ((P.erase q).erase p).image (dist p),
      (((P.erase q).erase p).filter fun y => dist p y = d).card ≤ 2 := by
    intro d _
    by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hcon)
    simp only [mem_filter] at ha hb hc
    have ha' := mem_erase.1 ha.1
    have hb' := mem_erase.1 hb.1
    have hc' := mem_erase.1 hc.1
    rcases hperf a ha'.2 b hb'.2 c hc'.2 ha'.1 hb'.1 hc'.1 (ha.2.trans hb.2.symm)
      (ha.2.trans hc.2.symm) with e | e | e
    exacts [hab e, hac e, hbc e]
  have hsum : ∑ d ∈ ((P.erase q).erase p).image (dist p),
      (((P.erase q).erase p).filter fun y => dist p y = d).card = ((P.erase q).erase p).card :=
    (card_eq_sum_card_image (dist p) ((P.erase q).erase p)).symm
  have h1 : ((P.erase q).erase p).card ≤ 2 * (((P.erase q).erase p).image (dist p)).card := by
    rw [← hsum]
    calc ∑ d ∈ ((P.erase q).erase p).image (dist p),
          (((P.erase q).erase p).filter fun y => dist p y = d).card
        ≤ ∑ _d ∈ ((P.erase q).erase p).image (dist p), 2 := sum_le_sum hle
      _ = 2 * (((P.erase q).erase p).image (dist p)).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : (((P.erase q).erase p).image (dist p)).card ≤ numDistances P := card_le_card hIsub
  have h3 : (distances P).card ≤ (((P.erase q).erase p).image (dist p)).card := by
    have : numDistances P = (distances P).card := rfl
    omega
  have hIeq : ((P.erase q).erase p).image (dist p) = distances P :=
    eq_of_subset_of_card_le hIsub h3
  have hall : ∀ d ∈ ((P.erase q).erase p).image (dist p),
      (((P.erase q).erase p).filter fun y => dist p y = d).card = 2 := by
    have hs : ∑ d ∈ ((P.erase q).erase p).image (dist p),
        (((P.erase q).erase p).filter fun y => dist p y = d).card =
        ∑ _d ∈ ((P.erase q).erase p).image (dist p), 2 := by
      rw [hsum, sum_const, smul_eq_mul]; omega
    exact (sum_eq_sum_iff_of_le hle).1 hs
  intro d hd
  exact hall d (by rw [hIeq]; exact hd)

/-- The number of points at distance `d` from `p`, in the whole set. -/
theorem fiber_formula (P : Finset Plane) {p q : Plane} (hp : p ∈ P) (hq : q ∈ P) (hqp : q ≠ p)
    (hperf : Perfect (P.erase q) p) (hcard : ((P.erase q).erase p).card = 2 * numDistances P)
    {d : ℝ} (hd : d ∈ distances P) : by
    classical exact ((P.erase p).filter fun y => dist p y = d).card =
      2 + if dist p q = d then 1 else 0 := by
  classical
  have h2 := perfect_fibers P hp hperf hcard d hd
  have e : P.erase p = insert q ((P.erase q).erase p) := by
    ext y
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨h1, h3⟩
      by_cases hy : y = q
      · exact Or.inl hy
      · exact Or.inr ⟨h1, hy, h3⟩
    · rintro (h1 | ⟨h1, -, h3⟩)
      · rw [h1]; exact ⟨hqp, hq⟩
      · exact ⟨h1, h3⟩
  have hnot : q ∉ ((P.erase q).erase p).filter fun y => dist p y = d := by
    simp
  rw [e, filter_insert]
  by_cases h : dist p q = d
  · rw [if_pos h, if_pos h, card_insert_of_notMem hnot, h2]
  · rw [if_neg h, if_neg h, h2]

/-- For a point `p`, at most three deletions make it perfect. -/
theorem bad_le_three (P : Finset Plane) {p : Plane} (hp : p ∈ P)
    (hcard : ∀ q ∈ P, q ≠ p → ((P.erase q).erase p).card = 2 * numDistances P) : by
    classical exact (P.filter fun q => q ≠ p ∧ Perfect (P.erase q) p).card ≤ 3 := by
  classical
  rcases (P.filter fun q => q ≠ p ∧ Perfect (P.erase q) p).eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0]; simp
  obtain ⟨hq₀P, hq₀p, hperf₀⟩ := mem_filter.1 hq₀
  have hd₀ : dist p q₀ ∈ distances P := dist_mem hp hq₀P hq₀p.symm
  have h3 : ((P.erase p).filter fun y => dist p y = dist p q₀).card = 3 := by
    have := fiber_formula P hp hq₀P hq₀p hperf₀ (hcard q₀ hq₀P hq₀p) hd₀
    rw [if_pos rfl] at this
    exact this
  refine (card_le_card fun q hq => ?_).trans h3.le
  obtain ⟨hqP, hqp, hperf⟩ := mem_filter.1 hq
  have hd : dist p q ∈ distances P := dist_mem hp hqP hqp.symm
  have f1 := fiber_formula P hp hqP hqp hperf (hcard q hqP hqp) hd
  have f2 := fiber_formula P hp hq₀P hq₀p hperf₀ (hcard q₀ hq₀P hq₀p) hd
  rw [if_pos rfl] at f1
  refine mem_filter.2 ⟨mem_erase.2 ⟨hqp, hqP⟩, ?_⟩
  by_contra hne
  rw [f1, if_neg (fun e => hne e.symm)] at f2
  omega

/-- **Reduction by deletions.** The hypothesis of three perfect points implies question (i). -/
theorem deletion_reduction (H : ThreePerfectHypothesis) : Question1 := by
  classical
  by_contra hcon
  unfold Question1 at hcon
  push Not at hcon
  -- counterexample with the minimum number of points
  have hex : ∃ n : ℕ, ∃ A : Finset Plane, A.card = n ∧ NoThreeCollinear A ∧
      numDistances A < A.card / 2 := by
    obtain ⟨A, hA, hlt⟩ := hcon
    exact ⟨A.card, A, rfl, hA, hlt⟩
  obtain ⟨P, hPn, hP, hlt⟩ := Nat.find_spec hex
  have hmin : ∀ B : Finset Plane, B.card < P.card → NoThreeCollinear B →
      B.card / 2 ≤ numDistances B := by
    intro B hB hBc
    by_contra hBlt
    exact Nat.find_min hex (hPn ▸ hB) ⟨B, rfl, hBc, not_le.1 hBlt⟩
  have hsubc : ∀ S : Finset Plane, S ⊆ P → NoThreeCollinear S :=
    fun S hS a ha b hb c hc => hP a (hS ha) b (hS hb) c (hS hc)
  have hdel : ∀ q ∈ P, numDistances (P.erase q) = numDistances P ∧
      P.card = 2 * numDistances P + 2 := by
    intro q hq
    have h1 : (P.erase q).card + 1 = P.card := card_erase_add_one hq
    have h2 := hmin (P.erase q) (by omega) (hsubc _ (erase_subset _ _))
    have h3 : numDistances (P.erase q) ≤ numDistances P :=
      card_le_card (distances_mono (erase_subset _ _))
    constructor <;> omega
  obtain ⟨q₁, hq₁⟩ : P.Nonempty := card_pos.1 (by omega)
  have hn : P.card = 2 * numDistances P + 2 := (hdel q₁ hq₁).2
  have hcard2 : ∀ p ∈ P, ∀ q ∈ P, q ≠ p →
      ((P.erase q).erase p).card = 2 * numDistances P := by
    intro p hp q hq hqp
    have h1 : (P.erase q).card + 1 = P.card := card_erase_add_one hq
    have h2 : ((P.erase q).erase p).card + 1 = (P.erase q).card :=
      card_erase_add_one (mem_erase.2 ⟨hqp.symm, hp⟩)
    omega
  -- counting the pairs (deleted point, perfect point)
  have hdc : ∑ q ∈ P, (P.filter fun p => p ≠ q ∧ Perfect (P.erase q) p).card =
      ∑ p ∈ P, (P.filter fun q => p ≠ q ∧ Perfect (P.erase q) p).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun q p => p ≠ q ∧ Perfect (P.erase q) p)
  have hD1 : 1 ≤ numDistances P := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < P.card)
    exact card_pos.2 ⟨_, dist_mem ha hb hab⟩
  have hlow : ∀ q ∈ P, 3 ≤ (P.filter fun p => p ≠ q ∧ Perfect (P.erase q) p).card := by
    intro q hq
    have hDq := (hdel q hq).1
    have hc1 : (P.erase q).card = 2 * numDistances (P.erase q) + 1 := by
      have := card_erase_add_one hq
      omega
    obtain ⟨p₁, h1, p₂, h2, p₃, h3, h12, h13, h23, f1, f2, f3⟩ :=
      H (P.erase q) (hsubc _ (erase_subset _ _)) (by omega) hc1
    have m : ∀ p ∈ P.erase q, Perfect (P.erase q) p →
        p ∈ P.filter fun p => p ≠ q ∧ Perfect (P.erase q) p := fun p hp hf =>
      mem_filter.2 ⟨mem_of_mem_erase hp, ne_of_mem_erase hp, hf⟩
    exact two_lt_card_iff.2 ⟨p₁, p₂, p₃, m p₁ h1 f1, m p₂ h2 f2, m p₃ h3 f3, h12, h13, h23⟩
  have hup : ∀ p ∈ P, (P.filter fun q => p ≠ q ∧ Perfect (P.erase q) p).card ≤ 3 := by
    intro p hp
    have e : (P.filter fun q => p ≠ q ∧ Perfect (P.erase q) p) =
        P.filter fun q => q ≠ p ∧ Perfect (P.erase q) p := by
      ext q
      simp only [mem_filter]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2.symm, h3⟩
    rw [e]
    exact bad_le_three P hp fun q hq hqp => hcard2 p hp q hq hqp
  have hall3 : ∀ p ∈ P, (P.filter fun q => p ≠ q ∧ Perfect (P.erase q) p).card = 3 := by
    have h1 : ∑ p ∈ P, (P.filter fun q => p ≠ q ∧ Perfect (P.erase q) p).card =
        ∑ _p ∈ P, 3 := by
      refine le_antisymm (sum_le_sum hup) ?_
      rw [← hdc]
      exact sum_le_sum hlow
    exact (sum_eq_sum_iff_of_le hup).1 h1
  -- the diameter
  have hdne : (distances P).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < P.card)
    exact ⟨_, dist_mem ha hb hab⟩
  obtain ⟨Δ, hΔmem, hΔmax⟩ : ∃ Δ ∈ distances P, ∀ d ∈ distances P, d ≤ Δ :=
    ⟨(distances P).max' hdne, max'_mem _ _, fun d hd => le_max' _ _ hd⟩
  have hΔpos : 0 < Δ := by
    obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.1 hΔmem
    have hne := (mem_offDiag.1 hab).2.2
    rw [← he]
    exact dist_pos.2 hne
  have hmax : ∀ a ∈ P, ∀ b ∈ P, dist a b ≤ Δ := by
    intro a ha b hb
    by_cases hab : a = b
    · rw [hab, dist_self]; exact hΔpos.le
    · exact hΔmax _ (dist_mem ha hb hab)
  -- every point has at least two diameters
  have hdelta2 : ∀ p ∈ P, 2 ≤ delta P p Δ := by
    intro p hp
    have h3 := hall3 p hp
    obtain ⟨q, hq⟩ : (P.filter fun q => p ≠ q ∧ Perfect (P.erase q) p).Nonempty :=
      card_pos.1 (by omega)
    obtain ⟨hqP, hpq, hperf⟩ := mem_filter.1 hq
    have h2 := perfect_fibers P hp hperf (hcard2 p hp q hqP hpq.symm) Δ hΔmem
    calc 2 = (((P.erase q).erase p).filter fun y => dist p y = Δ).card := h2.symm
      _ ≤ delta P p Δ := by
          unfold delta
          refine card_le_card fun y hy => ?_
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          have hy1' := mem_erase.1 hy1
          exact mem_filter.2 ⟨mem_erase.2 ⟨hy1'.1, mem_of_mem_erase hy1'.2⟩, hy2⟩
  have hHP := hopf_pannwitz P Δ hΔpos hmax
  rw [mult_eq_sum_delta] at hHP
  have hdelta : ∀ p ∈ P, delta P p Δ = 2 := by
    have h1 : ∑ _p ∈ P, 2 = ∑ p ∈ P, delta P p Δ := by
      refine le_antisymm (sum_le_sum hdelta2) ?_
      rw [sum_const, smul_eq_mul]
      omega
    intro p hp
    exact ((sum_eq_sum_iff_of_le hdelta2).1 h1 p hp).symm
  have hdeg : ∀ p ∈ P, (P.filter fun q => dist p q = Δ).card = 2 := by
    intro p hp
    have e : (P.filter fun q => dist p q = Δ) = (P.erase p).filter fun q => dist p q = Δ := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun e => ?_, h1⟩, h2⟩
        rw [e, dist_self] at h2
        linarith
      · rintro ⟨⟨-, h1⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [e]
    have := hdelta p hp
    unfold delta at this
    exact this
  have hodd := diameter_parity P hP ⟨q₁, hq₁⟩ Δ hΔpos hmax hdeg
  exact hodd ⟨numDistances P + 1, by omega⟩

end Erdos1082
