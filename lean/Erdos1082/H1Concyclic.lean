import Erdos1082.H2Rigidity

/-!
# A deletion of a minimal counterexample is not concyclic

Results with no dependence on Zhou's notes.

* `concyclic_plus_point`: if all points of `A` except `q` lie on a circle with center
  different from `q`, then `A` satisfies the bound `⌊|A|/2⌋` (generalizes `concyclic_bound`).
* `neighbors_sum`: on the circle with center `q` and radius `r`, the two neighbors at distance `r` of a point `x`
  have sum `x + q` (the midpoint of the common chord is the midpoint of `qx`).
* `concyclic_center_collinear`: a set `Q` with `2D+1` points and `D` distances, placed on a circle
  whose radius is one of its distances, has together with the center three collinear points.
  (Going three times from neighbor to neighbor at distance `r` one reaches the diametrically opposite point.)
* `deletion_not_concyclic`: in a set with no three collinear points with `2D+2` points, in which
  the deletion of `q` leaves `2D+1` points and `D` distances, `P ∖ {q}` is not concyclic.
* `concyclic_deletion_implies_question1`: if every minimal counterexample had a concyclic
  deletion, question (i) would be true. In particular, if some deletion of a minimal
  counterexample were a regular polygon, contradiction.
-/

open Finset

namespace Erdos1082

/-- Three distinct points cannot lie on two circles with different centers. -/
theorem two_circles {o c a b x : Plane} {r s : ℝ} (hoc : o ≠ c) (hab : a ≠ b)
    (ha : dist a o = r) (hb : dist b o = r) (hx : dist x o = r)
    (ha' : dist a c = s) (hb' : dist b c = s) (hx' : dist x c = s) : x = a ∨ x = b := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (Fact.out : Module.finrank ℝ Plane = 2) hoc hab ha hb hx ha' hb' hx'

/-- If all points of `A` different from `q` lie on a circle with center `o ≠ q`, then the bound
is true for `A`: from `q`, every distance is seen at most twice. -/
theorem concyclic_plus_point (A : Finset Plane) (q : Plane) (hq : q ∈ A) (o : Plane) (r : ℝ)
    (hoq : o ≠ q) (h : ∀ p ∈ A, p ≠ q → dist p o = r) : A.card / 2 ≤ numDistances A := by
  refine bound_from_point A q hq fun a ha b hb c hc haq hbq hcq hab hac => ?_
  by_contra hne
  push Not at hne
  rcases two_circles (o := o) (c := q) (s := dist q a) hoq hne.1 (h a ha haq) (h b hb hbq)
      (h c hc hcq) (dist_comm a q) ((dist_comm b q).trans hab.symm)
      ((dist_comm c q).trans hac.symm) with e | e
  · exact hne.2.1 e.symm
  · exact hne.2.2 e.symm

/-- On the circle with center `q` and radius `r > 0`: if `y ≠ z` are both on the circle at distance `r` from
the point `x` of the circle, then `y + z = x + q` (in coordinates). -/
theorem neighbors_sum {q x y z : Plane} {r : ℝ} (hr : 0 < r) (hx : dist x q = r) (hy : dist y q = r)
    (hz : dist z q = r) (hyx : dist y x = r) (hzx : dist z x = r) (hyz : y ≠ z) :
    y 0 + z 0 = x 0 + q 0 ∧ y 1 + z 1 = x 1 + q 1 := by
  have Ex := dist_sq x q
  have Ey := dist_sq y q
  have Ez := dist_sq z q
  have Eyx := dist_sq y x
  have Ezx := dist_sq z x
  rw [hx] at Ex
  rw [hy] at Ey
  rw [hz] at Ez
  rw [hyx] at Eyx
  rw [hzx] at Ezx
  set u0 := x 0 - q 0
  set u1 := x 1 - q 1
  set a0 := y 0 - q 0
  set a1 := y 1 - q 1
  set b0 := z 0 - q 0
  set b1 := z 1 - q 1
  have Ex' : u0 ^ 2 + u1 ^ 2 = r ^ 2 := by rw [Ex]; ring
  have Ey' : a0 ^ 2 + a1 ^ 2 = r ^ 2 := by rw [Ey]; ring
  have Ez' : b0 ^ 2 + b1 ^ 2 = r ^ 2 := by rw [Ez]; ring
  have Eyx' : (a0 - u0) ^ 2 + (a1 - u1) ^ 2 = r ^ 2 := by rw [Eyx]; ring
  have Ezx' : (b0 - u0) ^ 2 + (b1 - u1) ^ 2 = r ^ 2 := by rw [Ezx]; ring
  -- scalar products
  have Ly : a0 * u0 + a1 * u1 = r ^ 2 / 2 := by linear_combination (Ey' + Ex' - Eyx') / 2
  have Lz : b0 * u0 + b1 * u1 = r ^ 2 / 2 := by linear_combination (Ez' + Ex' - Ezx') / 2
  have WU : (a0 - b0) * u0 + (a1 - b1) * u1 = 0 := by linear_combination Ly - Lz
  have WS : (a0 - b0) * (a0 + b0) + (a1 - b1) * (a1 + b1) = 0 := by linear_combination Ey' - Ez'
  set C := u0 * (a1 + b1) - u1 * (a0 + b0) with hC
  have h0 : (a0 - b0) * C = 0 := by
    rw [hC]; linear_combination (a1 + b1) * WU - u1 * WS
  have h1 : (a1 - b1) * C = 0 := by
    rw [hC]; linear_combination u0 * WS - (a0 + b0) * WU
  have hw : a0 - b0 ≠ 0 ∨ a1 - b1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hyz
    apply plane_ext
    · have := hc.1; simp only [a0, b0] at this; linarith
    · have := hc.2; simp only [a1, b1] at this; linarith
  have hC0 : C = 0 := by
    rcases hw with hw | hw
    · exact (mul_eq_zero.1 h0).resolve_left hw
    · exact (mul_eq_zero.1 h1).resolve_left hw
  -- v = s - u is orthogonal to u and parallel to u, hence zero
  have VU : (a0 + b0 - u0) * u0 + (a1 + b1 - u1) * u1 = 0 := by
    linear_combination Ly + Lz - Ex'
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hv0 : a0 + b0 - u0 = 0 := by
    have : r ^ 2 * (a0 + b0 - u0) = 0 := by
      linear_combination u0 * VU - u1 * hC0 - (a0 + b0 - u0) * Ex'
    exact (mul_eq_zero.1 this).resolve_left hr2
  have hv1 : a1 + b1 - u1 = 0 := by
    have : r ^ 2 * (a1 + b1 - u1) = 0 := by
      linear_combination u1 * VU + u0 * hC0 - (a1 + b1 - u1) * Ex'
    exact (mul_eq_zero.1 this).resolve_left hr2
  constructor
  · simp only [a0, b0, u0] at hv0; linarith
  · simp only [a1, b1, u1] at hv1; linarith

/-- On a circle with center `q ∉ Q`, from a point `x ∈ Q` every distance is seen at most
twice among the points of `Q`. -/
theorem circle_fiber_le_two (Q : Finset Plane) (q : Plane) (r : ℝ) (hqQ : q ∉ Q)
    (hcirc : ∀ x ∈ Q, dist x q = r) {x : Plane} (hx : x ∈ Q) (d : ℝ) :
    ((Q.erase x).filter fun y => dist x y = d).card ≤ 2 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hlt
  simp only [mem_filter, mem_erase] at ha hb hc
  have hxq : x ≠ q := fun e => hqQ (e ▸ hx)
  rcases two_circles (o := q) (c := x) (s := d) (Ne.symm hxq) hab (hcirc a ha.1.2)
      (hcirc b hb.1.2) (hcirc c hc.1.2) ((dist_comm a x).trans ha.2)
      ((dist_comm b x).trans hb.2) ((dist_comm c x).trans hc.2) with e | e
  · exact hac e.symm
  · exact hbc e.symm

/-- The counting: if `Q` has `2D+1` points and `D` distances and every distance is seen at most
twice from `x`, then the distance `r` (from the distance set) is seen at least twice. -/
theorem fiber_ge_two (Q : Finset Plane) {x : Plane} (hx : x ∈ Q)
    (hcard : Q.card = 2 * numDistances Q + 1)
    (hle : ∀ d : ℝ, ((Q.erase x).filter fun y => dist x y = d).card ≤ 2)
    {r : ℝ} (hr : r ∈ distances Q) :
    2 ≤ ((Q.erase x).filter fun y => dist x y = r).card := by
  classical
  have hmaps : ∀ y ∈ Q.erase x, dist x y ∈ distances Q := fun y hy =>
    dist_mem hx (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
  have hsum := card_eq_sum_card_fiberwise hmaps
  rw [← add_sum_erase _ _ hr] at hsum
  have hbound : ∑ d ∈ (distances Q).erase r, ((Q.erase x).filter fun y => dist x y = d).card ≤
      ∑ _d ∈ (distances Q).erase r, 2 := sum_le_sum fun d _ => hle d
  rw [sum_const, card_erase_of_mem hr, smul_eq_mul] at hbound
  have hQx : (Q.erase x).card = 2 * numDistances Q := by
    have := card_erase_add_one hx; omega
  have hD : 0 < numDistances Q := card_pos.2 ⟨r, hr⟩
  unfold numDistances at hQx hD
  omega

/-- A set with `2D+1` points and `D` distances, on a circle with center `q` whose radius is one
of its distances, has together with `q` three collinear points. -/
theorem concyclic_center_collinear (Q : Finset Plane) (q : Plane) (r : ℝ) (hqQ : q ∉ Q)
    (hcirc : ∀ x ∈ Q, dist x q = r) (hr : r ∈ distances Q)
    (hcard : Q.card = 2 * numDistances Q + 1) (hcol : NoThreeCollinear (insert q Q)) : False := by
  classical
  -- the radius is positive
  have hrpos : 0 < r := by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 hr
    obtain ⟨-, -, hne⟩ := mem_offDiag.1 huv
    exact dist_pos.2 hne
  -- every point has at least two neighbors at distance r
  have htwo : ∀ x ∈ Q, 2 ≤ ((Q.erase x).filter fun y => dist x y = r).card := fun x hx =>
    fiber_ge_two Q hx hcard (circle_fiber_le_two Q q r hqQ hcirc hx) hr
  -- if y is a neighbor of x, the other neighbor is x + q - y
  have hcel : ∀ x ∈ Q, ∀ y ∈ Q, y ≠ x → dist x y = r →
      ∃ z ∈ Q, z ≠ x ∧ dist x z = r ∧ z 0 = x 0 + q 0 - y 0 ∧ z 1 = x 1 + q 1 - y 1 := by
    intro x hx y hy hyx hxy
    have h2 := htwo x hx
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ (Q.erase x).filter (fun y => dist x y = r), z ≠ y := by
      by_contra hc
      push Not at hc
      have : (Q.erase x).filter (fun y => dist x y = r) ⊆ {y} := fun w hw =>
        mem_singleton.2 (hc w hw)
      have := card_le_card this
      rw [card_singleton] at this
      omega
    simp only [mem_filter, mem_erase] at hz
    obtain ⟨⟨hzx, hzQ⟩, hxz⟩ := hz
    have hs := neighbors_sum hrpos (hcirc x hx) (hcirc y hy) (hcirc z hzQ)
      ((dist_comm y x).trans hxy) ((dist_comm z x).trans hxz) (Ne.symm hzy)
    exact ⟨z, hzQ, hzx, hxz, by linarith [hs.1], by linarith [hs.2]⟩
  -- start from a point p
  obtain ⟨p, hp⟩ : Q.Nonempty := by
    obtain ⟨⟨u, v⟩, huv, -⟩ := mem_image.1 hr
    exact ⟨u, (mem_offDiag.1 huv).1⟩
  obtain ⟨a, ha, hap⟩ : ∃ a ∈ Q, a ≠ p ∧ dist p a = r := by
    obtain ⟨a, haf⟩ := card_pos.1 (lt_of_lt_of_le two_pos (htwo p hp))
    simp only [mem_filter, mem_erase] at haf
    exact ⟨a, haf.1.2, haf.1.1, haf.2⟩
  obtain ⟨a2, ha2, ha2a, haa2, e20, e21⟩ :=
    hcel a ha p hp (Ne.symm hap.1) ((dist_comm a p).trans hap.2)
  obtain ⟨a3, ha3, -, -, e30, e31⟩ :=
    hcel a2 ha2 a ha (Ne.symm ha2a) ((dist_comm a2 a).trans haa2)
  -- a3 = 2q - p
  have hpq : p ≠ q := fun e => hqQ (e ▸ hp)
  have h30 : a3 0 = 2 * q 0 - p 0 := by rw [e30, e20]; ring
  have h31 : a3 1 = 2 * q 1 - p 1 := by rw [e31, e21]; ring
  have ha3q : a3 ≠ q := fun e => hqQ (e ▸ ha3)
  have ha3p : a3 ≠ p := by
    intro e
    apply hpq
    apply plane_ext
    · have := h30; rw [e] at this; linarith
    · have := h31; rw [e] at this; linarith
  have hcoll : Collinear ℝ ({p, q, a3} : Set Plane) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q, p - q, ?_⟩
    rintro w (rfl | rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · refine ⟨-1, ?_⟩
      apply plane_ext
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [h30]; ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [h31]; ring
  exact hcol p (mem_insert_of_mem hp) q (mem_insert_self q Q) a3 (mem_insert_of_mem ha3)
    hpq (Ne.symm ha3p) (Ne.symm ha3q) hcoll

/-- **No concyclic deletion.** If `P` has no three collinear points, has `2D+2` points, and
`P ∖ {q}` has `2D+1` points and `D` distances, then `P ∖ {q}` does not lie on a circle. -/
theorem deletion_not_concyclic (P : Finset Plane) (hP : NoThreeCollinear P)
    (hcard : P.card = 2 * numDistances P + 2) {q : Plane} (hq : q ∈ P)
    (hQ : (P.erase q).card = 2 * numDistances (P.erase q) + 1) (o : Plane) (r : ℝ)
    (hcirc : ∀ x ∈ P.erase q, dist x o = r) : False := by
  classical
  by_cases hoq : o = q
  · subst hoq
    have hsub : distances (P.erase o) ⊆ distances P := distances_mono (erase_subset _ _)
    have h1 : (P.erase o).card + 1 = P.card := card_erase_add_one hq
    have heq : distances (P.erase o) = distances P :=
      eq_of_subset_of_card_le hsub (by unfold numDistances at hcard hQ; omega)
    obtain ⟨x, hx⟩ : (P.erase o).Nonempty := card_pos.1 (by omega)
    have hxo : x ≠ o := ne_of_mem_erase hx
    have hr : r ∈ distances (P.erase o) := by
      rw [heq, ← hcirc x hx]
      exact dist_mem (mem_of_mem_erase hx) hq hxo
    refine concyclic_center_collinear (P.erase o) o r (notMem_erase o P) hcirc hr hQ ?_
    rwa [insert_erase hq]
  · have := concyclic_plus_point P q hq o r hoq fun p hp hpq => hcirc p (mem_erase.2 ⟨hpq, hp⟩)
    omega

/-- Hypothesis (NOT proved in general): every minimal counterexample has a concyclic deletion. -/
def ConcyclicDeletionHypothesis : Prop :=
  ∀ P : Finset Plane, NoThreeCollinear P → P.card = 2 * numDistances P + 2 →
    (∀ q ∈ P, (P.erase q).card = 2 * numDistances (P.erase q) + 1) →
    ∃ q ∈ P, ∃ o : Plane, ∃ r : ℝ, ∀ x ∈ P.erase q, dist x o = r

/-- A counterexample of minimum cardinality: no three collinear, `2D+2` points, every deletion has
`2D+1` points and `D` distances. -/
theorem minimal_counterexample_full (hcon : ¬ Question1) :
    ∃ P : Finset Plane, NoThreeCollinear P ∧ P.card = 2 * numDistances P + 2 ∧
      ∀ q ∈ P, (P.erase q).card = 2 * numDistances (P.erase q) + 1 := by
  classical
  unfold Question1 at hcon
  push Not at hcon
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
  have hpos : P.Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨q₀, hq₀⟩ := hpos
  have hdel : ∀ q ∈ P, (P.erase q).card = 2 * numDistances (P.erase q) + 1 := by
    intro q hq
    have h1 : (P.erase q).card + 1 = P.card := card_erase_add_one hq
    have h2 := hmin (P.erase q) (by omega) (hsubc _ (erase_subset _ _))
    have h3 : numDistances (P.erase q) ≤ numDistances P :=
      card_le_card (distances_mono (erase_subset _ _))
    omega
  refine ⟨P, hP, ?_, hdel⟩
  have h1 : (P.erase q₀).card + 1 = P.card := card_erase_add_one hq₀
  have h2 := hdel q₀ hq₀
  have h3 : numDistances (P.erase q₀) ≤ numDistances P :=
    card_le_card (distances_mono (erase_subset _ _))
  omega

/-- **Reduction.** If every minimal counterexample has a concyclic deletion, question (i) is
true. (The hypothesis is not proved; the theorem says that a concyclic deletion, for example a
regular polygon, is impossible in a minimal counterexample.) -/
theorem concyclic_deletion_implies_question1 (H : ConcyclicDeletionHypothesis) : Question1 := by
  by_contra hcon
  obtain ⟨P, hP, hcard, hdel⟩ := minimal_counterexample_full hcon
  obtain ⟨q, hq, o, r, hcirc⟩ := H P hP hcard hdel
  exact deletion_not_concyclic P hP hcard hq (hdel q hq) o r hcirc

end Erdos1082
