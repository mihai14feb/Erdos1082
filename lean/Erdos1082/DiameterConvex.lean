import Erdos1082.ConvexDeletion
import Erdos1082.Diameter
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Diameters and convex position

* `diameter_endpoint_is_vertex`: an endpoint of a diameter is not in the convex hull of the other
  points (the Euclidean ball is strictly convex).
* `all_points_are_endpoints`: if the diameter occurs `n` times (ordered pairs: `2n`), every point is an endpoint
  of a diameter (otherwise Hopf–Pannwitz on the set without the isolated point gives at most `n − 1` diameters).
* `n_diameters_convex`: then the set is in convex position.
* `perfect_is_vertex`: in a configuration with `2D+1` points and `D` distances, a perfect point is an endpoint of
  exactly two diameters, so it is not in the convex hull of the others.
* `diameterN_implies_question1`: with Altman's theorem (odd) as an explicit hypothesis, the hypothesis
  “in every odd equality configuration the diameter occurs `N` times” implies question (i).
* `non_concyclic_frequent_distance`: (with Altman) in a non-concyclic odd equality configuration
  the diameter occurs at most `N − 1` times, and another distance occurs at least `N + 1` times.
* `counterexample_diameters`: (with Altman) in a minimal counterexample with `n` points the diameter occurs at
  most `n − 2` times, and some point is not an endpoint of any diameter.

Nothing from Zhou. Altman's theorem enters only through `AltmanOddHypothesis`.
-/

open Finset

namespace Erdos1082

/-- An endpoint of a diameter is not in the convex hull of the other points. -/
theorem diameter_endpoint_is_vertex (S : Finset Plane) {p q : Plane} {Δ : ℝ} (hΔ : 0 < Δ)
    (hmax : ∀ x ∈ S, dist x q ≤ Δ) (hpq : dist p q = Δ) :
    p ∉ convexHull ℝ (↑(S.erase p) : Set Plane) := by
  intro hp
  have hsub : convexHull ℝ (↑(S.erase p) : Set Plane) ⊆ Metric.closedBall q Δ :=
    convexHull_min (fun x hx => Metric.mem_closedBall.2 (hmax x (mem_of_mem_erase (mem_coe.1 hx))))
      (convex_closedBall q Δ)
  have hext : p ∈ Set.extremePoints ℝ (Metric.closedBall q Δ) :=
    StrictConvexSpace.sphere_subset_extremePoints_closedBall q hΔ.ne' (Metric.mem_sphere.2 hpq)
  have h2 : p ∈ Set.extremePoints ℝ (convexHull ℝ (↑(S.erase p) : Set Plane)) :=
    inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hp, hext⟩
  exact notMem_erase p S (mem_coe.1 (extremePoints_convexHull_subset h2))

/-- A point without a diameter does not contribute to `mult`. -/
theorem mult_erase_of_no_diameter (S : Finset Plane) {p : Plane} {Δ : ℝ}
    (hp : ∀ q ∈ S, dist p q ≠ Δ) : mult S Δ = mult (S.erase p) Δ := by
  classical
  unfold mult
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_offDiag, mem_erase]
  constructor
  · rintro ⟨⟨hx, hy, hxy⟩, hd⟩
    refine ⟨⟨⟨fun e => ?_, hx⟩, ⟨fun e => ?_, hy⟩, hxy⟩, hd⟩
    · subst e; exact hp y hy hd
    · subst e; exact hp x hx (by rw [dist_comm]; exact hd)
  · rintro ⟨⟨⟨-, hx⟩, ⟨-, hy⟩, hxy⟩, hd⟩
    exact ⟨⟨hx, hy, hxy⟩, hd⟩

/-- If the diameter occurs `n` times, every point is an endpoint of a diameter. -/
theorem all_points_are_endpoints (S : Finset Plane) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmax : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ) (h : 2 * S.card ≤ mult S Δ) :
    ∀ p ∈ S, ∃ q ∈ S, dist p q = Δ := by
  intro p hp
  by_contra hc
  push Not at hc
  have h1 := mult_erase_of_no_diameter S hc
  have h2 := hopf_pannwitz (S.erase p) Δ hΔ fun x hx y hy =>
    hmax x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have h3 : (S.erase p).card + 1 = S.card := card_erase_add_one hp
  omega

/-- The diameter occurring `n` times implies convex position. -/
theorem n_diameters_convex (S : Finset Plane) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmax : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ) (h : 2 * S.card ≤ mult S Δ) : InConvexPosition S := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := all_points_are_endpoints S hΔ hmax h p hp
  exact diameter_endpoint_is_vertex S hΔ (fun x hx => hmax x hx q hq) hpq

/-- A subset of a set in convex position is in convex position. -/
theorem convex_position_erase {S : Finset Plane} (h : InConvexPosition S) (q : Plane) :
    InConvexPosition (S.erase q) := by
  intro p hp hconv
  refine h p (mem_of_mem_erase hp) (convexHull_mono ?_ hconv)
  intro x hx
  have hx' := mem_coe.1 hx
  exact mem_coe.2 (mem_erase.2 ⟨(mem_erase.1 hx').1, mem_of_mem_erase (mem_erase.1 hx').2⟩)

/-- The diameter of a set with at least two points: a positive, maximal distance. -/
theorem exists_diameter (S : Finset Plane) (h2 : 2 ≤ S.card) :
    ∃ Δ ∈ distances S, 0 < Δ ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (show 1 < S.card by omega)
  have hne : (distances S).Nonempty := ⟨_, dist_mem ha hb hab⟩
  refine ⟨(distances S).max' hne, max'_mem _ _, ?_, ?_⟩
  · exact (dist_pos.2 hab).trans_le (le_max' _ _ (dist_mem ha hb hab))
  · intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · rw [dist_self]
      exact (dist_pos.2 hab).le.trans (le_max' _ _ (dist_mem ha hb hab))
    · exact le_max' _ _ (dist_mem hx hy hxy)

/-- A perfect point of an odd equality configuration is an endpoint of exactly two diameters,
so it is not in the convex hull of the other points. -/
theorem perfect_is_vertex {S : Finset Plane} (hcard : S.card = 2 * numDistances S + 1) {p : Plane}
    (hp : p ∈ S) (hperf : Perfect S p) {Δ : ℝ} (hΔS : Δ ∈ distances S) (hΔ : 0 < Δ)
    (hmax : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ) :
    delta S p Δ = 2 ∧ p ∉ convexHull ℝ (↑(S.erase p) : Set Plane) := by
  have h2 := perfect_delta hp hperf hcard Δ hΔS
  refine ⟨h2, ?_⟩
  have : 0 < (distClass S p Δ).card := by rw [card_distClass, h2]; norm_num
  obtain ⟨q, hq⟩ := card_pos.1 this
  obtain ⟨-, hqS, hpq⟩ := mem_distClass.1 hq
  exact diameter_endpoint_is_vertex S hΔ (fun x hx => hmax x hx q hqS) hpq

/-- Hypothesis (it is NOT proved): in every odd equality configuration with no three collinear,
the diameter occurs `N` times. -/
def DiameterNHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 3 ≤ S.card → S.card = 2 * numDistances S + 1 →
    ∀ Δ : ℝ, Δ ∈ distances S → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ) → 2 * S.card ≤ mult S Δ

/-- With Altman (odd) as an explicit hypothesis, the diameter hypothesis implies question (i). -/
theorem diameterN_implies_question1 (HA : AltmanOddHypothesis) (HD : DiameterNHypothesis) :
    Question1 := by
  by_contra hcon
  obtain ⟨P, hP, hcard, hdel⟩ := minimal_counterexample_full hcon
  have hne : P.Nonempty := by rw [← card_pos]; omega
  obtain ⟨q, hq⟩ := hne
  set S := P.erase q with hS
  have hSc : S.card = 2 * numDistances S + 1 := hdel q hq
  have h1 : S.card + 1 = P.card := card_erase_add_one hq
  have hS3 : 3 ≤ S.card := by
    by_contra hlt
    have hD0 : numDistances S = 0 := by omega
    have hP2 : P.card = 2 := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (show 1 < P.card by omega)
    have : 0 < numDistances P := card_pos.2 ⟨_, dist_mem ha hb hab⟩
    omega
  have hSc3 : NoThreeCollinear S := fun a ha b hb c hc =>
    hP a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  obtain ⟨Δ, hΔS, hΔ, hmax⟩ := exists_diameter S (by omega)
  have hm := HD S hSc3 hS3 hSc Δ hΔS hmax
  exact deletion_not_convex HA P hP hcard hq hSc (n_diameters_convex S hΔ hmax hm)

/-- With Altman: a non-concyclic odd equality configuration has the diameter at most `N − 1` times
and a distance occurring at least `N + 1` times. -/
theorem non_concyclic_frequent_distance (HA : AltmanOddHypothesis) {S : Finset Plane}
    (hcard : S.card = 2 * numDistances S + 1) (hnc : ¬ ∃ o : Plane, ∃ r : ℝ, ∀ x ∈ S, dist x o = r)
    {Δ : ℝ} (hΔS : Δ ∈ distances S) (hΔ : 0 < Δ) (hmax : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ) :
    mult S Δ < 2 * S.card ∧ ∃ d ∈ distances S, 2 * S.card < mult S d := by
  have hlt : mult S Δ < 2 * S.card := by
    by_contra hge
    exact hnc (HA S (n_diameters_convex S hΔ hmax (not_lt.1 hge)) hcard)
  refine ⟨hlt, ?_⟩
  by_contra hc
  push Not at hc
  have hs : ∑ d ∈ distances S, mult S d < ∑ _d ∈ distances S, 2 * S.card :=
    sum_lt_sum hc ⟨Δ, hΔS, hlt⟩
  rw [sum_mult S, sum_const, smul_eq_mul] at hs
  have : S.card * (S.card - 1) = numDistances S * (2 * S.card) := by
    rw [hcard]; simp only [Nat.add_sub_cancel]; ring
  unfold numDistances at this
  omega

/-- With Altman, in a minimal counterexample: some point is not an endpoint of any diameter, and
the diameter occurs at most `n − 2` times (ordered pairs: `< 2(n − 1)`). -/
theorem counterexample_diameters (HA : AltmanOddHypothesis) (P : Finset Plane)
    (hP : NoThreeCollinear P) (hcard : P.card = 2 * numDistances P + 2)
    (hdel : ∀ q ∈ P, (P.erase q).card = 2 * numDistances (P.erase q) + 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hmax : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ Δ) :
    (∃ p ∈ P, ∀ q ∈ P, dist p q ≠ Δ) ∧ mult P Δ < 2 * (P.card - 1) := by
  have hiz : ∃ p ∈ P, ∀ q ∈ P, dist p q ≠ Δ := by
    by_contra hc
    push Not at hc
    have hconv : InConvexPosition P := by
      intro p hp
      obtain ⟨q, hq, hpq⟩ := hc p hp
      exact diameter_endpoint_is_vertex P hΔ (fun x hx => hmax x hx q hq) hpq
    have hne : P.Nonempty := by rw [← card_pos]; omega
    obtain ⟨q, hq⟩ := hne
    exact deletion_not_convex HA P hP hcard hq (hdel q hq) (convex_position_erase hconv q)
  refine ⟨hiz, ?_⟩
  obtain ⟨p, hp, hpΔ⟩ := hiz
  rw [mult_erase_of_no_diameter P hpΔ]
  have h1 : (P.erase p).card + 1 = P.card := card_erase_add_one hp
  by_contra hge
  push Not at hge
  have hm : 2 * (P.erase p).card ≤ mult (P.erase p) Δ := by omega
  have hconv := n_diameters_convex (P.erase p) hΔ
    (fun x hx y hy => hmax x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) hm
  exact deletion_not_convex HA P hP hcard hp (hdel p hp) hconv

end Erdos1082
