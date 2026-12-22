import Erdos1082.Basic

/-!
# The diameter, multiplicities and what follows for question (i)

* `hopf_pannwitz`: the maximum distance occurs at most `n` times (here: ordered pairs, at most `2n`).
* `bound_n_le_3D`: with no three collinear and `n ≥ 2` we have `n ≤ 3D` (slightly better than `n ≤ 3D+1`).
* `small_cases`: question (i) is true for `n ≤ 5` and `n = 7`.
* `realization_criterion`: IF every distance becomes a diameter in another realization of the set,
  THEN the bound is true. The hypothesis is essential and is not true in general.
* `counterexample_frequent_distance`: in a counterexample, some distance occurs more than `n` times.
* `minimal_counterexample`: in a minimal counterexample, no distance disappears by deleting two points.
* `elv_implies_question1`: the conjecture "the first `k` distances occur at most `kn` times", extended to
  sets with no three collinear points, implies question (i).
-/

open Finset

namespace Erdos1082

/-- The number of ordered pairs at distance `d`. -/
noncomputable def mult {X : Type*} [MetricSpace X] (A : Finset X) (d : ℝ) : ℕ := by
  classical
  exact (A.offDiag.filter fun x => dist x.1 x.2 = d).card

theorem sum_mult {X : Type*} [MetricSpace X] (A : Finset X) :
    ∑ d ∈ distances A, mult A d = A.card * (A.card - 1) := by
  classical
  have h : A.offDiag.card = ∑ d ∈ distances A, mult A d :=
    card_eq_sum_card_image (fun x : X × X => dist x.1 x.2) A.offDiag
  rw [← h, offDiag_card, Nat.mul_sub, mul_one]

/-! ### Hopf–Pannwitz -/

theorem dist_sq (p q : Plane) : dist p q ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

/-- The cross product `(q-p) × (r-p)`; negative means "`r` is to the right of `p → q`". -/
noncomputable def cr (p q r : Plane) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem algebra_far {a b c d e f T : ℝ} (h1 : a ^ 2 + b ^ 2 = T) (h2 : c ^ 2 + d ^ 2 = T)
    (h3 : e ^ 2 + f ^ 2 = T) (hr : a * d - b * c < 0) (hs : b * e - a * f < 0) :
    T < (e + a - c) ^ 2 + (f + b - d) ^ 2 := by
  have k1 : a * c + b * d ≤ T := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  have k2 : 0 ≤ T + (a * e + b * f) := by nlinarith [sq_nonneg (a + e), sq_nonneg (b + f)]
  have hT : 0 < T := by
    rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).lt_or_eq with h | h
    · rwa [h1] at h
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst ha hb
      simp at hr
  have hid : T * (c * e + d * f) =
      (a * c + b * d) * (a * e + b * f) + (a * d - b * c) * (a * f - b * e) := by
    rw [← h1]; ring
  have hp : 0 < (b * c - a * d) * (a * f - b * e) := mul_pos (by linarith) (by linarith)
  have hq : 0 ≤ (T - (a * c + b * d)) * (T + (a * e + b * f)) := mul_nonneg (by linarith) k2
  have key : 0 < T * (T - (a * c + b * d) - (c * e + d * f) + (a * e + b * f)) := by
    nlinarith
  have key' := pos_of_mul_pos_right key hT.le
  nlinarith

/-- Two diameters "to the right" at the ends of a diameter would give a larger distance. -/
theorem far_apart {p q r s : Plane} {Δ : ℝ} (hΔ : 0 < Δ) (h1 : dist p q = Δ) (h2 : dist p r = Δ)
    (h3 : dist q s = Δ) (hr : cr p q r < 0) (hs : cr q p s < 0) : Δ < dist r s := by
  have e1 := dist_sq p q
  have e2 := dist_sq p r
  have e3 := dist_sq q s
  have e4 := dist_sq r s
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  unfold cr at hr hs
  have := algebra_far e1.symm e2.symm e3.symm hr (by nlinarith)
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [e4]
  refine this.trans_eq ?_
  ring

theorem algebra_near {a b c d T : ℝ} (hT : 0 < T) (h1 : a ^ 2 + b ^ 2 = T)
    (h2 : c ^ 2 + d ^ 2 = T) (h3 : (c - a) ^ 2 + (d - b) ^ 2 ≤ T) (hc : a * d - b * c = 0) :
    c = a ∧ d = b := by
  have hd : 0 < a * c + b * d := by nlinarith
  have hsq : (a * c + b * d) ^ 2 = T ^ 2 := by
    have : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
    rw [hc, h1, h2] at this
    nlinarith
  have he : a * c + b * d = T := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · linarith
  have hz : (c - a) ^ 2 + (d - b) ^ 2 = 0 := by nlinarith
  constructor
  · nlinarith [sq_nonneg (c - a), sq_nonneg (d - b)]
  · nlinarith [sq_nonneg (c - a), sq_nonneg (d - b)]

/-- Hopf–Pannwitz: the diameter occurs at most `n` times (ordered pairs: `2n`). -/
theorem hopf_pannwitz (A : Finset Plane) (Δ : ℝ) (hΔ : 0 < Δ)
    (hmax : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Δ) : mult A Δ ≤ 2 * A.card := by
  classical
  set E := A.offDiag.filter fun x : Plane × Plane => dist x.1 x.2 = Δ with hE
  let R : Plane × Plane → Prop := fun x => ∃ r ∈ A, dist x.1 r = Δ ∧ cr x.1 x.2 r < 0
  have hN : (E.filter fun x => ¬ R x).card ≤ A.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      have hx' := (mem_filter.1 (mem_coe.1 hx)).1
      exact (mem_offDiag.1 (mem_filter.1 hx').1).1
    · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy hpp
      obtain ⟨hxE, hxR⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyE, hyR⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨hxA, hxd⟩ := mem_filter.1 hxE
      obtain ⟨hyA, hyd⟩ := mem_filter.1 hyE
      obtain ⟨-, hq, -⟩ := mem_offDiag.1 hxA
      obtain ⟨-, hq', -⟩ := mem_offDiag.1 hyA
      simp only at hpp hxd hyd hq hq'
      subst hpp
      have c1 : 0 ≤ cr p q q' := not_lt.1 fun h => hxR ⟨q', hq', hyd, h⟩
      have c2 : 0 ≤ cr p q' q := not_lt.1 fun h => hyR ⟨q, hq, hxd, h⟩
      have c0 : cr p q q' = 0 := by
        have : cr p q' q = - cr p q q' := by unfold cr; ring
        linarith
      have e1 := dist_sq p q
      have e2 := dist_sq p q'
      have e3 := dist_sq q q'
      rw [hxd] at e1
      rw [hyd] at e2
      have hle : dist q q' ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ dist_nonneg (hmax q hq q' hq') 2
      rw [e3] at hle
      unfold cr at c0
      obtain ⟨h0, h1⟩ := algebra_near (pow_pos hΔ 2) e1.symm e2.symm
        (by nlinarith) c0
      have : q = q' := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
      rw [this]
  have hM : (E.filter R).card ≤ (E.filter fun x => ¬ R x).card := by
    refine card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
    rintro ⟨p, q⟩ hx
    obtain ⟨hxE, r, hr, hrd, hrc⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hxA, hxd⟩ := mem_filter.1 hxE
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hxA
    simp only at hrd hrc hxd hp hq hne
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨hq, hp, hne.symm⟩, ?_⟩, ?_⟩)
    · simpa [dist_comm] using hxd
    · rintro ⟨s, hs, hsd, hsc⟩
      exact absurd (hmax r hr s hs) (not_le.2 (far_apart hΔ hxd hrd hsd hrc hsc))
  have hsplit : (E.filter R).card + (E.filter fun x => ¬ R x).card = E.card :=
    card_filter_add_card_filter_not _
  have : mult A Δ = E.card := rfl
  omega

/-! ### Consequences -/

/-- The realization criterion (a Galois-type idea): if for every distance `d` there is another
injective realization of the set in the plane in which the pairs at distance `d` reach the maximum distance,
then the bound is true. Nothing is required about collinearity. -/
theorem realization_criterion (A : Finset Plane)
    (h : ∀ d ∈ distances A, ∃ f : Plane → Plane, Set.InjOn f A ∧ ∃ Δ : ℝ, 0 < Δ ∧
      (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ Δ) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q = d → dist (f p) (f q) = Δ) :
    A.card / 2 ≤ numDistances A := by
  classical
  have hm : ∀ d ∈ distances A, mult A d ≤ 2 * A.card := by
    intro d hd
    obtain ⟨f, hf, Δ, hΔ, hmax, hcls⟩ := h d hd
    have h1 : mult (A.image f) Δ ≤ 2 * (A.image f).card := by
      refine hopf_pannwitz _ Δ hΔ fun p hp q hq => ?_
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      exact hmax p' hp' q' hq'
    rw [card_image_of_injOn hf] at h1
    refine le_trans ?_ h1
    refine card_le_card_of_injOn (Prod.map f f) ?_ ?_
    · rintro ⟨p, q⟩ hx
      obtain ⟨hxA, hxd⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hxA
      simp only at hp hq hne hxd
      exact mem_coe.2 (mem_filter.2 ⟨mem_offDiag.2 ⟨mem_image_of_mem f hp, mem_image_of_mem f hq,
        fun e => hne (hf hp hq e)⟩, hcls p hp q hq hxd⟩)
    · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy hxy
      obtain ⟨hp, hq, -⟩ := mem_offDiag.1 (mem_filter.1 (mem_coe.1 hx)).1
      obtain ⟨hp', hq', -⟩ := mem_offDiag.1 (mem_filter.1 (mem_coe.1 hy)).1
      simp only [Prod.map_apply, Prod.mk.injEq] at hxy
      exact Prod.ext (hf hp hp' hxy.1) (hf hq hq' hxy.2)
  rcases A.card.eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have hs : A.card * (A.card - 1) ≤ A.card * (2 * numDistances A) := by
    calc A.card * (A.card - 1) = ∑ d ∈ distances A, mult A d := (sum_mult A).symm
      _ ≤ ∑ _d ∈ distances A, 2 * A.card := sum_le_sum hm
      _ = A.card * (2 * numDistances A) := by
          rw [sum_const, smul_eq_mul]; unfold numDistances; ring
  have := Nat.le_of_mul_le_mul_left hs hpos
  omega

/-- In a counterexample, some distance occurs more than `n` times (ordered pairs: `> 2n`). -/
theorem counterexample_frequent_distance (A : Finset Plane) (hA : numDistances A < A.card / 2) :
    ∃ d ∈ distances A, 2 * A.card < mult A d := by
  by_contra hc
  push Not at hc
  have hpos : 0 < A.card := by omega
  have hs : A.card * (A.card - 1) ≤ A.card * (2 * numDistances A) := by
    calc A.card * (A.card - 1) = ∑ d ∈ distances A, mult A d := (sum_mult A).symm
      _ ≤ ∑ _d ∈ distances A, 2 * A.card := sum_le_sum hc
      _ = A.card * (2 * numDistances A) := by
          rw [sum_const, smul_eq_mul]; unfold numDistances; ring
  have := Nat.le_of_mul_le_mul_left hs hpos
  omega

/-- The extension of the Erdős–Lovász–Vesztergombi conjecture from convex polygons to sets with no three
collinear points: any `k` largest distances occur in total at most `kn` times. This is only a
STATEMENT, not a theorem. -/
def ExtendedELV : Prop := ∀ A : Finset Plane, NoThreeCollinear A → ∀ S ⊆ distances A,
  (∀ d ∈ S, ∀ d' ∈ distances A, d ≤ d' → d' ∈ S) → ∑ d ∈ S, mult A d ≤ 2 * (S.card * A.card)

theorem elv_implies_question1 (h : ExtendedELV) : Question1 := by
  intro A hA
  rcases A.card.eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have h1 := h A hA (distances A) subset_rfl fun _ _ d' hd' _ => hd'
  rw [sum_mult] at h1
  have h2 : A.card * (A.card - 1) ≤ A.card * (2 * numDistances A) :=
    h1.trans_eq (by unfold numDistances; ring)
  have := Nat.le_of_mul_le_mul_left h2 hpos
  omega

/-- In a counterexample with the minimum number of points, no distance disappears by deleting two points. -/
theorem minimal_counterexample (A : Finset Plane) (hA : NoThreeCollinear A)
    (hlt : numDistances A < A.card / 2)
    (hmin : ∀ B : Finset Plane, B.card < A.card → NoThreeCollinear B → B.card / 2 ≤ numDistances B)
    (d : ℝ) (hd : d ∈ distances A) (x y : Plane) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = d ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y := by
  classical
  by_contra hc
  push Not at hc
  set B := (A.erase x).erase y with hB
  have hBA : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hsub : distances B ⊆ (distances A).erase d := by
    intro r hr
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hr
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    simp only at hp hq hne
    refine mem_erase.2 ⟨fun e => ?_, dist_mem (hBA hp) (hBA hq) hne⟩
    simp only [hB, mem_erase] at hp hq
    exact hq.1 (hc p hp.2.2 q hq.2.2 e hp.2.1 hp.1 hq.2.1)
  have h1 : numDistances B ≤ numDistances A - 1 := by
    have := card_le_card hsub
    rwa [card_erase_of_mem hd] at this
  have hD : 0 < numDistances A := card_pos.2 ⟨d, hd⟩
  have h2 : A.card ≤ B.card + 2 := by
    have a1 := pred_card_le_card_erase (s := A) (a := x)
    have a2 : (A.erase x).card - 1 ≤ B.card := pred_card_le_card_erase
    omega
  rcases (card_le_card hBA).lt_or_eq with h3 | h3
  · have := hmin B h3 fun a ha b hb c hc' => hA a (hBA ha) b (hBA hb) c (hBA hc')
    omega
  · have hBeq : B = A := eq_of_subset_of_card_le hBA h3.ge
    rw [hBeq] at h1
    omega

/-! ### `n ≤ 3D` -/

/-- A finer version of the counting at a point, with the diameter treated separately. -/
theorem equidistant_pairs_diameter (A : Finset Plane) (p : Plane) (hp : p ∈ A) (Δ : ℝ)
    (hΔ : Δ ∈ distances A) :
    6 * (A.card - 1) + 8 ≤
      (A.offDiag.filter fun q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2).card
        + 12 * numDistances A + 3 * ((A.erase p).filter fun q => dist p q = Δ).card := by
  classical
  set B := A.erase p with hB
  set F : ℝ → Finset Plane := fun r => B.filter fun q => dist p q = r with hF
  have hBc : B.card = A.card - 1 := card_erase_of_mem hp
  have hsum : B.card = ∑ r ∈ distances A, (F r).card :=
    card_eq_sum_card_fiberwise fun q hq =>
      dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
  have hunion : ∑ r ∈ distances A, (F r).offDiag.card ≤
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
  have hsq : ∀ m : ℕ, (m * m - m : ℕ) + m = m * m := fun m => Nat.sub_add_cancel (Nat.le_mul_self m)
  have hterm : ∀ r, 6 * (F r).card ≤ (F r).offDiag.card + 12 := by
    intro r
    rw [offDiag_card]
    generalize (F r).card = m
    have h := hsq m
    rcases le_or_gt m 3 with hm | hm
    · interval_cases m <;> omega
    · nlinarith
  have htermΔ : 3 * (F Δ).card ≤ (F Δ).offDiag.card + 4 := by
    rw [offDiag_card]
    generalize (F Δ).card = m
    have h := hsq m
    rcases le_or_gt m 2 with hm | hm
    · interval_cases m <;> omega
    · nlinarith
  have hD : ((distances A).erase Δ).card + 1 = numDistances A := card_erase_add_one hΔ
  have hrest : 6 * ∑ r ∈ (distances A).erase Δ, (F r).card ≤
      ∑ r ∈ (distances A).erase Δ, (F r).offDiag.card + 12 * ((distances A).erase Δ).card := by
    rw [mul_sum]
    calc _ ≤ ∑ r ∈ (distances A).erase Δ, ((F r).offDiag.card + 12) := sum_le_sum fun r _ => hterm r
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 12]
  rw [← add_sum_erase _ _ hΔ] at hsum hunion
  have hFΔ : (B.filter fun q => dist p q = Δ).card = (F Δ).card := rfl
  rw [hFΔ]
  omega

/-- With no three collinear points and at least two points: `n ≤ 3D`. -/
theorem bound_n_le_3D (A : Finset Plane) (h : NoThreeCollinear A) (h2 : 2 ≤ A.card) :
    A.card ≤ 3 * numDistances A := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (show 1 < A.card by omega)
  have hne : (distances A).Nonempty := ⟨_, dist_mem ha hb hab⟩
  set Δ := (distances A).max' hne with hΔdef
  have hΔ : Δ ∈ distances A := max'_mem _ _
  have hΔpos : 0 < Δ := (dist_pos.2 hab).trans_le (le_max' _ _ (dist_mem ha hb hab))
  have hmax : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Δ := by
    intro p hp q hq
    rcases eq_or_ne p q with rfl | hpq
    · rw [dist_self]; exact hΔpos.le
    · exact le_max' _ _ (dist_mem hp hq hpq)
  have hHP := hopf_pannwitz A Δ hΔpos hmax
  have hdeg : ∑ p ∈ A, ((A.erase p).filter fun q => dist p q = Δ).card = mult A Δ := by
    rw [← card_sigma]
    refine card_bij' (fun x _ => (x.1, x.2)) (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hx
      simp only [mem_sigma, mem_filter, mem_erase, mem_offDiag] at hx ⊢
      exact ⟨⟨hx.1, hx.2.1.2, hx.2.1.1.symm⟩, hx.2.2⟩
    · rintro ⟨p, q⟩ hx
      simp only [mem_sigma, mem_filter, mem_erase, mem_offDiag] at hx ⊢
      exact ⟨hx.1.1, ⟨hx.1.2.2.symm, hx.1.2.1⟩, hx.2⟩
    · rintro ⟨p, q⟩ _; rfl
    · rintro ⟨p, q⟩ _; rfl
  set R : Plane → Plane × Plane → Prop := fun p q => p ≠ q.1 ∧ p ≠ q.2 ∧ dist p q.1 = dist p q.2
  have h1 : A.card * (6 * (A.card - 1) + 8) ≤
      ∑ p ∈ A, (A.offDiag.filter (R p)).card + A.card * (12 * numDistances A) + 3 * mult A Δ := by
    calc A.card * (6 * (A.card - 1) + 8) = ∑ _p ∈ A, (6 * (A.card - 1) + 8) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ A, ((A.offDiag.filter (R p)).card + 12 * numDistances A
            + 3 * ((A.erase p).filter fun q => dist p q = Δ).card) :=
          sum_le_sum fun p hp => equidistant_pairs_diameter A p hp Δ hΔ
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hdeg]
  have h2' : ∑ p ∈ A, (A.offDiag.filter (R p)).card =
      ∑ q ∈ A.offDiag, (A.filter fun p => R p q).card :=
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
  have h5 : A.card * (6 * (A.card - 1) + 8) ≤
      A.card * ((A.card - 1) * 2 + 12 * numDistances A + 6) := by
    calc _ ≤ _ := h1
      _ ≤ A.card * (A.card - 1) * 2 + A.card * (12 * numDistances A) + 3 * (2 * A.card) := by
          rw [h2', ← h4]; omega
      _ = _ := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
  omega

/-- Question (i) is true for `n ≤ 5` and for `n = 7`. -/
theorem small_cases (A : Finset Plane) (h : NoThreeCollinear A) (hn : A.card ≤ 5 ∨ A.card = 7) :
    A.card / 2 ≤ numDistances A := by
  rcases lt_or_ge A.card 2 with h2 | h2
  · omega
  · have := bound_n_le_3D A h h2
    omega

end Erdos1082
