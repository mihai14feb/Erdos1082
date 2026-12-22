import Erdos1082.TwoParts

/-!
# The lattices `x² + d·y²` with `d ≡ 1` or `2 (mod 4)`

The points `(x, y·√d)` with `x`, `y` integers have squared distance `(Δx)² + d·(Δy)²`.

* `lattice_bipartition`: every finite set of at least two such points splits into two nonempty
  parts such that no distance occurs both between the parts and inside a part.
* `lattice_bound`: with no three collinear points, `n` such points determine at least `⌊n/2⌋`
  distinct distances.

For `d = 1` this is the case of points with integer coordinates (Wu–Peng). The proof uses only
parity: after dividing the differences by the largest common power of 2, the form `X² + d·Y²`
is congruent modulo 2 to `X + d·Y`, and when all these values are even, it is `0` or `2`
modulo 4 according to the parity of `Y`.
-/

open Finset

namespace Erdos1082

/-- The point `(x, y·√d)` of the lattice. -/
noncomputable def latticePoint (d : ℕ) (u : ℤ × ℤ) : Plane :=
  !₂[(u.1 : ℝ), Real.sqrt d * (u.2 : ℝ)]

/-- The squared distance between two points of the lattice. -/
def sqForm (d : ℕ) (u w : ℤ × ℤ) : ℤ := (u.1 - w.1) ^ 2 + d * (u.2 - w.2) ^ 2

theorem dist_latticePoint (d : ℕ) (u w : ℤ × ℤ) :
    dist (latticePoint d u) (latticePoint d w) ^ 2 = (sqForm d u w : ℝ) := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  rw [dist_sq]
  simp only [latticePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sqForm]
  push_cast
  linear_combination ((w.2 : ℝ) - u.2) ^ 2 * hs

theorem latticePoint_injective {d : ℕ} (hd : 0 < d) : Function.Injective (latticePoint d) := by
  intro u w h
  have h0 : (sqForm d u w : ℝ) = 0 := by
    rw [← dist_latticePoint, h, dist_self]; norm_num
  have h1 : sqForm d u w = 0 := by exact_mod_cast h0
  unfold sqForm at h1
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have ha := sq_nonneg (u.1 - w.1)
  have hb := sq_nonneg (u.2 - w.2)
  have hc : 0 ≤ ((d : ℤ) - 1) * (u.2 - w.2) ^ 2 := mul_nonneg (by linarith) hb
  have e1 : (u.1 - w.1) ^ 2 = 0 := by nlinarith
  have e2 : (u.2 - w.2) ^ 2 = 0 := by nlinarith
  have f1 : u.1 - w.1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e1
  have f2 : u.2 - w.2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e2
  exact Prod.ext (by omega) (by omega)

/-- Modulo 2, `p² + d·q²` has the parity of `p + d·q`. -/
theorem even_sqForm (d p q : ℤ) : Even (p ^ 2 + d * q ^ 2) ↔ Even (p + d * q) := by
  simp [Int.even_add, Int.even_mul, Int.even_pow]

/-- If `p + d·q` is even and `d ≡ 1, 2 (mod 4)`, then `p² + d·q²` is `0` or `2` modulo 4,
according to the parity of `q`. -/
theorem sqForm_mod4 (d p q : ℤ) (hd : d % 4 = 1 ∨ d % 4 = 2) (h : Even (p + d * q)) :
    (Even q → (p ^ 2 + d * q ^ 2) % 4 = 0) ∧ (¬ Even q → (p ^ 2 + d * q ^ 2) % 4 = 2) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨s, hs⟩ := hq
    have hp : p = 2 * (m - d * s) := by rw [hs] at hm; linarith
    have e : p ^ 2 + d * q ^ 2 = 4 * ((m - d * s) ^ 2 + d * s ^ 2) := by rw [hp, hs]; ring
    rw [e]; exact Int.mul_emod_right 4 _
  · obtain ⟨s, hs⟩ := Int.not_even_iff_odd.1 hq
    have hp : p = 2 * (m - d * s) - d := by rw [hs] at hm; linarith
    have e : p ^ 2 + d * q ^ 2 =
        4 * ((m - d * s) ^ 2 - (m - d * s) * d + d * s ^ 2 + d * s) + (d ^ 2 + d) := by
      rw [hp, hs]; ring
    have h2 : (d ^ 2 + d) % 4 = 2 := by
      rcases hd with hd | hd
      · obtain ⟨e', he'⟩ : ∃ e' : ℤ, d = 4 * e' + 1 := ⟨d / 4, by omega⟩
        have : d ^ 2 + d = 4 * (4 * e' ^ 2 + 3 * e') + 2 := by rw [he']; ring
        omega
      · obtain ⟨e', he'⟩ : ∃ e' : ℤ, d = 4 * e' + 2 := ⟨d / 4, by omega⟩
        have : d ^ 2 + d = 4 * (4 * e' ^ 2 + 5 * e' + 1) + 2 := by rw [he']; ring
        omega
    rw [e]; omega

/-- The bipartition: a coloring of the lattice points in which pairs of different colors and pairs of
the same color never have the same squared distance. -/
theorem lattice_bipartition (d : ℕ) (hd : d % 4 = 1 ∨ d % 4 = 2) (L : Finset (ℤ × ℤ))
    (hL : 2 ≤ L.card) :
    ∃ χ : ℤ × ℤ → Prop, (∃ a ∈ L, χ a) ∧ (∃ b ∈ L, ¬ χ b) ∧
      ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ e ∈ L, χ a → ¬ χ b → (χ c ↔ χ e) →
        sqForm d a b ≠ sqForm d c e := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := one_lt_card.1 (by omega : 1 < L.card)
  -- at a sufficiently large level `t`, two points get separated
  have hex : ∃ t : ℕ, ∃ u ∈ L, ∃ w ∈ L,
      ¬ ((2 : ℤ) ^ (t + 1) ∣ u.1 - w.1 ∧ (2 : ℤ) ^ (t + 1) ∣ u.2 - w.2) := by
    have key : ∀ z : ℤ, z ≠ 0 → ¬ (2 : ℤ) ^ (z.natAbs + 1) ∣ z := by
      intro z hz hdvd
      have h1 : (2 : ℤ) ^ (z.natAbs + 1) ≤ |z| :=
        Int.le_of_dvd (abs_pos.2 hz) ((dvd_abs _ _).2 hdvd)
      have h3 : z.natAbs + 1 < 2 ^ (z.natAbs + 1) := Nat.lt_two_pow_self
      have h2 : (z.natAbs : ℤ) < 2 ^ (z.natAbs + 1) := by
        exact_mod_cast (by omega : z.natAbs < 2 ^ (z.natAbs + 1))
      rw [Int.abs_eq_natAbs] at h1
      omega
    by_cases h1 : a₀.1 - b₀.1 = 0
    · have h2 : a₀.2 - b₀.2 ≠ 0 := fun h2 => hab (Prod.ext (by omega) (by omega))
      exact ⟨_, a₀, ha₀, b₀, hb₀, fun h => key _ h2 h.2⟩
    · exact ⟨_, a₀, ha₀, b₀, hb₀, fun h => key _ h1 h.1⟩
  obtain ⟨t, ⟨u₀, hu₀, w₀, hw₀, hbad⟩, hmin⟩ : ∃ t : ℕ,
      (∃ u ∈ L, ∃ w ∈ L, ¬ ((2 : ℤ) ^ (t + 1) ∣ u.1 - w.1 ∧ (2 : ℤ) ^ (t + 1) ∣ u.2 - w.2)) ∧
      ∀ s < t, ¬ ∃ u ∈ L, ∃ w ∈ L,
        ¬ ((2 : ℤ) ^ (s + 1) ∣ u.1 - w.1 ∧ (2 : ℤ) ^ (s + 1) ∣ u.2 - w.2) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  -- all differences are divisible by `2^t`
  have hall : ∀ u ∈ L, ∀ w ∈ L, (2 : ℤ) ^ t ∣ u.1 - w.1 ∧ (2 : ℤ) ^ t ∣ u.2 - w.2 := by
    intro u hu w hw
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      by_contra hcon
      exact hmin s (Nat.lt_succ_self s) ⟨u, hu, w, hw, hcon⟩
  have h2t : (2 : ℤ) ^ t ≠ 0 := by positivity
  obtain ⟨X, hXe⟩ : ∃ X : ℤ × ℤ → ℤ, ∀ u ∈ L, u.1 - u₀.1 = 2 ^ t * X u :=
    ⟨fun u => (u.1 - u₀.1) / 2 ^ t,
      fun u hu => (Int.mul_ediv_cancel' (hall u hu u₀ hu₀).1).symm⟩
  obtain ⟨Y, hYe⟩ : ∃ Y : ℤ × ℤ → ℤ, ∀ u ∈ L, u.2 - u₀.2 = 2 ^ t * Y u :=
    ⟨fun u => (u.2 - u₀.2) / 2 ^ t,
      fun u hu => (Int.mul_ediv_cancel' (hall u hu u₀ hu₀).2).symm⟩
  have hX0 : X u₀ = 0 := by
    have := hXe u₀ hu₀
    rw [sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h2t
  have hY0 : Y u₀ = 0 := by
    have := hYe u₀ hu₀
    rw [sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h2t
  have hform : ∀ u ∈ L, ∀ w ∈ L, sqForm d u w =
      (2 ^ t) ^ 2 * ((X u - X w) ^ 2 + d * (Y u - Y w) ^ 2) := by
    intro u hu w hw
    have e1 : u.1 - w.1 = 2 ^ t * (X u - X w) := by
      have := hXe u hu; have := hXe w hw; linarith
    have e2 : u.2 - w.2 = 2 ^ t * (Y u - Y w) := by
      have := hYe u hu; have := hYe w hw; linarith
    unfold sqForm
    rw [e1, e2]; ring
  have hw0 : ¬ (Even (X w₀) ∧ Even (Y w₀)) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine hbad ⟨⟨-x, ?_⟩, ⟨-y, ?_⟩⟩
    · have := hXe w₀ hw₀
      rw [hx] at this
      rw [pow_succ]; linarith
    · have := hYe w₀ hw₀
      rw [hy] at this
      rw [pow_succ]; linarith
  have h2 : ((2 : ℤ) ^ t) ^ 2 ≠ 0 := by positivity
  have hdif : ∀ u w : ℤ × ℤ, X u - X w + d * (Y u - Y w) =
      (X u + d * Y u) - (X w + d * Y w) := fun u w => by ring
  by_cases hI : ∃ u ∈ L, ¬ Even (X u + d * Y u)
  · -- case I: the color is the parity of `X + d·Y`
    refine ⟨fun u => ¬ Even (X u + d * Y u), hI, ⟨u₀, hu₀, ?_⟩, ?_⟩
    · simp [hX0, hY0]
    intro a ha b hb c hc e he hχa hχb hce heq
    have hχa' : ¬ Even (X a + d * Y a) := hχa
    have hχb' : Even (X b + d * Y b) := not_not.1 hχb
    have hce' : ¬ Even (X c + d * Y c) ↔ ¬ Even (X e + d * Y e) := hce
    rw [hform a ha b hb, hform c hc e he] at heq
    have heq' := mul_left_cancel₀ h2 heq
    have hcross : ¬ Even ((X a - X b) ^ 2 + d * (Y a - Y b) ^ 2) := by
      rw [even_sqForm, hdif, Int.even_sub]
      exact fun h => hχa' (h.2 hχb')
    have hwithin : Even ((X c - X e) ^ 2 + d * (Y c - Y e) ^ 2) := by
      rw [even_sqForm, hdif, Int.even_sub]
      exact not_iff_not.1 hce'
    exact hcross (by rw [heq']; exact hwithin)
  · -- case II: all values `X + d·Y` are even; the color is the parity of `Y`
    push Not at hI
    have hYw : ¬ Even (Y w₀) := by
      intro hY'
      refine hw0 ⟨?_, hY'⟩
      have h1 := hI w₀ hw₀
      have h3 : Even ((d : ℤ) * Y w₀) := hY'.mul_left _
      exact (Int.even_add.1 h1).2 h3
    refine ⟨fun u => ¬ Even (Y u), ⟨w₀, hw₀, hYw⟩, ⟨u₀, hu₀, ?_⟩, ?_⟩
    · simp [hY0]
    intro a ha b hb c hc e he hχa hχb hce heq
    have hχa' : ¬ Even (Y a) := hχa
    have hχb' : Even (Y b) := not_not.1 hχb
    have hce' : ¬ Even (Y c) ↔ ¬ Even (Y e) := hce
    rw [hform a ha b hb, hform c hc e he] at heq
    have heq' := mul_left_cancel₀ h2 heq
    have hd' : (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 2 := by omega
    have ev : ∀ u ∈ L, ∀ w ∈ L, Even (X u - X w + d * (Y u - Y w)) := by
      intro u hu w hw
      rw [hdif]; exact (hI u hu).sub (hI w hw)
    have hq1 : ¬ Even (Y a - Y b) := by
      rw [Int.even_sub]; exact fun h => hχa' (h.2 hχb')
    have hq2 : Even (Y c - Y e) := by
      rw [Int.even_sub]; exact not_iff_not.1 hce'
    have hcross := (sqForm_mod4 (d : ℤ) (X a - X b) (Y a - Y b) hd' (ev a ha b hb)).2 hq1
    have hwithin := (sqForm_mod4 (d : ℤ) (X c - X e) (Y c - Y e) hd' (ev c hc e he)).1 hq2
    rw [heq'] at hcross
    omega

/-- **The `n/2` bound for the lattices `x² + d·y²`, `d ≡ 1, 2 (mod 4)`.** -/
theorem lattice_bound (d : ℕ) (hd : d % 4 = 1 ∨ d % 4 = 2) (L : Finset (ℤ × ℤ))
    (hc : NoThreeCollinear (L.image (latticePoint d))) :
    L.card / 2 ≤ numDistances (L.image (latticePoint d)) := by
  classical
  have hd0 : 0 < d := by omega
  have hinj := latticePoint_injective hd0
  have hC : ∀ Q : Finset Plane, (∃ M : Finset (ℤ × ℤ), Q = M.image (latticePoint d)) →
      NoThreeCollinear Q → Q.card / 2 ≤ numDistances Q := by
    apply bound_from_bipartitions (fun Q => ∃ M : Finset (ℤ × ℤ), Q = M.image (latticePoint d))
    · -- hereditary
      rintro Q ⟨M, rfl⟩ S hS
      refine ⟨M.filter fun u => latticePoint d u ∈ S, ?_⟩
      ext p
      simp only [mem_image, mem_filter]
      constructor
      · intro hp
        obtain ⟨u, hu, rfl⟩ := mem_image.1 (hS hp)
        exact ⟨u, ⟨hu, hp⟩, rfl⟩
      · rintro ⟨u, ⟨_, hu⟩, rfl⟩
        exact hu
    · -- splitting
      rintro Q ⟨M, rfl⟩ h2
      have hM : 2 ≤ M.card := h2.trans card_image_le
      obtain ⟨χ, ⟨a, ha, hχa⟩, ⟨b, hb, hχb⟩, hsep⟩ := lattice_bipartition d hd M hM
      refine ⟨(M.filter χ).image (latticePoint d), (M.filter fun u => ¬ χ u).image (latticePoint d),
        ?_, ?_, ?_, ?_, ?_⟩
      · refine disjoint_left.2 fun p hp hq => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
        obtain ⟨w, hw, huw⟩ := mem_image.1 hq
        have huw' := hinj huw
        subst huw'
        exact (mem_filter.1 hw).2 (mem_filter.1 hu).2
      · rw [← image_union]
        congr 1
        ext u
        simp only [mem_union, mem_filter]
        tauto
      · exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨ha, hχa⟩)⟩
      · exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨hb, hχb⟩)⟩
      · refine disjoint_left.2 fun r hr hr' => ?_
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hr
        obtain ⟨hp, hq⟩ := mem_product.1 hpq
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
        have fin : ∀ c ∈ M, ∀ e ∈ M, (χ c ↔ χ e) →
            dist (latticePoint d u) (latticePoint d w) = dist (latticePoint d c) (latticePoint d e) →
            False := by
          intro c hc' e he hce hdist
          have h3 : (sqForm d u w : ℝ) = sqForm d c e := by
            rw [← dist_latticePoint, ← dist_latticePoint, hdist]
          exact hsep u (mem_filter.1 hu).1 w (mem_filter.1 hw).1 c hc' e he (mem_filter.1 hu).2
            (mem_filter.1 hw).2 hce (by exact_mod_cast h3)
        rcases mem_union.1 hr' with h | h
        · obtain ⟨⟨p', q'⟩, hpq', heq⟩ := mem_image.1 h
          obtain ⟨hp', hq', -⟩ := mem_offDiag.1 hpq'
          obtain ⟨c, hc', rfl⟩ := mem_image.1 hp'
          obtain ⟨e, he, rfl⟩ := mem_image.1 hq'
          exact fin c (mem_filter.1 hc').1 e (mem_filter.1 he).1
            (iff_of_true (mem_filter.1 hc').2 (mem_filter.1 he).2) heq.symm
        · obtain ⟨⟨p', q'⟩, hpq', heq⟩ := mem_image.1 h
          obtain ⟨hp', hq', -⟩ := mem_offDiag.1 hpq'
          obtain ⟨c, hc', rfl⟩ := mem_image.1 hp'
          obtain ⟨e, he, rfl⟩ := mem_image.1 hq'
          exact fin c (mem_filter.1 hc').1 e (mem_filter.1 he).1
            (iff_of_false (mem_filter.1 hc').2 (mem_filter.1 he).2) heq.symm
  have key := hC _ ⟨L, rfl⟩ hc
  rwa [card_image_of_injective _ hinj] at key

end Erdos1082
