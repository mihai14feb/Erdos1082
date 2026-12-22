import Erdos1082.ThreeClasses

/-!
# The triangular lattice: `12·D ≥ 5n − 3`

The points `x + y·ζ`, `ζ = e^{iπ/3}`, with `x`, `y` integers, have squared distance
`(Δx)² + Δx·Δy + (Δy)²`. Modulo 3 this form is `(Δx − Δy)²`, so, after dividing the
differences by the common power of 3, the residue of `x − y` modulo 3 splits the points into at most
three classes that respect the distances. If all these residues coincide, one uses the residue of
`x` and the form modulo 9.

* `tri_coloring`: existence of the split into classes.
* `triangular_lattice`: `n ≥ 2` lattice points, no three collinear, determine `D` distances
  with `5n ≤ 12·D + 3`.
-/

open Finset

namespace Erdos1082

/-- The point `x + y·ζ` of the triangular lattice, `ζ = e^{iπ/3}`. -/
noncomputable def triPoint (u : ℤ × ℤ) : Plane :=
  !₂[(u.1 : ℝ) + (u.2 : ℝ) / 2, Real.sqrt 3 / 2 * (u.2 : ℝ)]

/-- The squared distance between two points of the triangular lattice. -/
def triForm (u w : ℤ × ℤ) : ℤ :=
  (u.1 - w.1) ^ 2 + (u.1 - w.1) * (u.2 - w.2) + (u.2 - w.2) ^ 2

theorem dist_triPoint (u w : ℤ × ℤ) :
    dist (triPoint u) (triPoint w) ^ 2 = (triForm u w : ℝ) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq]
  simp only [triPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, triForm]
  push_cast
  linear_combination ((w.2 : ℝ) - u.2) ^ 2 / 4 * hs

theorem triPoint_injective : Function.Injective triPoint := by
  intro u w h
  have h0 : (triForm u w : ℝ) = 0 := by
    rw [← dist_triPoint, h, dist_self]; norm_num
  have h1 : triForm u w = 0 := by exact_mod_cast h0
  unfold triForm at h1
  have e2 : (u.2 - w.2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * (u.1 - w.1) + (u.2 - w.2)), sq_nonneg (u.2 - w.2)]
  have f2 : u.2 - w.2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e2
  have e1 : (u.1 - w.1) ^ 2 = 0 := by
    rw [f2] at h1
    nlinarith [sq_nonneg (u.1 - w.1)]
  have f1 : u.1 - w.1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 e1
  exact Prod.ext (by omega) (by omega)

/-- Modulo 3, the form `p² + pq + q²` is `0` or `1` according to whether `3` divides `p − q` or not. -/
theorem tri_mod3 (p q : ℤ) : (3 ∣ p - q → (p ^ 2 + p * q + q ^ 2) % 3 = 0) ∧
    (¬ 3 ∣ p - q → (p ^ 2 + p * q + q ^ 2) % 3 = 1) := by
  constructor
  · rintro ⟨m, hm⟩
    have hp : p = q + 3 * m := by linarith
    have : p ^ 2 + p * q + q ^ 2 = 3 * (q ^ 2 + 3 * m * q + 3 * m ^ 2) := by rw [hp]; ring
    omega
  · intro h
    have hd : (p - q) % 3 = 1 ∨ (p - q) % 3 = 2 := by omega
    rcases hd with hd | hd
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, p = q + 3 * m + 1 := ⟨(p - q) / 3, by omega⟩
      have : p ^ 2 + p * q + q ^ 2 =
          3 * (q ^ 2 + 3 * m * q + q + 3 * m ^ 2 + 2 * m) + 1 := by rw [hm]; ring
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, p = q + 3 * m + 2 := ⟨(p - q) / 3, by omega⟩
      have : p ^ 2 + p * q + q ^ 2 =
          3 * (q ^ 2 + 3 * m * q + 2 * q + 3 * m ^ 2 + 4 * m + 1) + 1 := by rw [hm]; ring
      omega

/-- If `3 ∣ p − q`, modulo 9 the form is `0` or `3` according to whether `3` divides `p` or not. -/
theorem tri_mod9 (p q : ℤ) (h : 3 ∣ p - q) : (3 ∣ p → (p ^ 2 + p * q + q ^ 2) % 9 = 0) ∧
    (¬ 3 ∣ p → (p ^ 2 + p * q + q ^ 2) % 9 = 3) := by
  obtain ⟨m, hm⟩ := h
  have hq : q = p - 3 * m := by linarith
  constructor
  · rintro ⟨j, hj⟩
    have : p ^ 2 + p * q + q ^ 2 = 9 * (3 * j ^ 2 - 3 * m * j + m ^ 2) := by
      rw [hq, hj]; ring
    omega
  · intro hp
    have hd : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hd with hd | hd
    · obtain ⟨j, hj⟩ : ∃ j : ℤ, p = 3 * j + 1 := ⟨p / 3, by omega⟩
      have : p ^ 2 + p * q + q ^ 2 =
          9 * (3 * j ^ 2 + 2 * j - 3 * m * j - m + m ^ 2) + 3 := by rw [hq, hj]; ring
      omega
    · obtain ⟨j, hj⟩ : ∃ j : ℤ, p = 3 * j + 2 := ⟨p / 3, by omega⟩
      have : p ^ 2 + p * q + q ^ 2 =
          9 * (3 * j ^ 2 + 4 * j - 3 * m * j - 2 * m + m ^ 2 + 1) + 3 := by rw [hq, hj]; ring
      omega

/-- The split into classes: an integer-valued function `r` whose residue modulo 3 gives the class. Pairs
from different classes and pairs from the same class never have the same squared distance. -/
theorem tri_coloring (L : Finset (ℤ × ℤ)) (hL : 2 ≤ L.card) :
    ∃ r : ℤ × ℤ → ℤ, (∃ a ∈ L, ∃ b ∈ L, r a % 3 ≠ r b % 3) ∧
      ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ e ∈ L, r a % 3 ≠ r b % 3 → r c % 3 = r e % 3 →
        triForm a b ≠ triForm c e := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := one_lt_card.1 (by omega : 1 < L.card)
  have hex : ∃ t : ℕ, ∃ u ∈ L, ∃ w ∈ L,
      ¬ ((3 : ℤ) ^ (t + 1) ∣ u.1 - w.1 ∧ (3 : ℤ) ^ (t + 1) ∣ u.2 - w.2) := by
    have key : ∀ z : ℤ, z ≠ 0 → ¬ (3 : ℤ) ^ (z.natAbs + 1) ∣ z := by
      intro z hz hdvd
      have h1 : (3 : ℤ) ^ (z.natAbs + 1) ≤ |z| :=
        Int.le_of_dvd (abs_pos.2 hz) ((dvd_abs _ _).2 hdvd)
      have h3 : z.natAbs + 1 < 3 ^ (z.natAbs + 1) :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) _)
      have h2 : (z.natAbs : ℤ) < 3 ^ (z.natAbs + 1) := by
        exact_mod_cast (by omega : z.natAbs < 3 ^ (z.natAbs + 1))
      rw [Int.abs_eq_natAbs] at h1
      omega
    by_cases h1 : a₀.1 - b₀.1 = 0
    · have h2 : a₀.2 - b₀.2 ≠ 0 := fun h2 => hab (Prod.ext (by omega) (by omega))
      exact ⟨_, a₀, ha₀, b₀, hb₀, fun h => key _ h2 h.2⟩
    · exact ⟨_, a₀, ha₀, b₀, hb₀, fun h => key _ h1 h.1⟩
  obtain ⟨t, ⟨u₀, hu₀, w₀, hw₀, hbad⟩, hmin⟩ : ∃ t : ℕ,
      (∃ u ∈ L, ∃ w ∈ L, ¬ ((3 : ℤ) ^ (t + 1) ∣ u.1 - w.1 ∧ (3 : ℤ) ^ (t + 1) ∣ u.2 - w.2)) ∧
      ∀ s < t, ¬ ∃ u ∈ L, ∃ w ∈ L,
        ¬ ((3 : ℤ) ^ (s + 1) ∣ u.1 - w.1 ∧ (3 : ℤ) ^ (s + 1) ∣ u.2 - w.2) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have hall : ∀ u ∈ L, ∀ w ∈ L, (3 : ℤ) ^ t ∣ u.1 - w.1 ∧ (3 : ℤ) ^ t ∣ u.2 - w.2 := by
    intro u hu w hw
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      by_contra hcon
      exact hmin s (Nat.lt_succ_self s) ⟨u, hu, w, hw, hcon⟩
  have h3t : (3 : ℤ) ^ t ≠ 0 := by positivity
  obtain ⟨X, hXe⟩ : ∃ X : ℤ × ℤ → ℤ, ∀ u ∈ L, u.1 - u₀.1 = 3 ^ t * X u :=
    ⟨fun u => (u.1 - u₀.1) / 3 ^ t,
      fun u hu => (Int.mul_ediv_cancel' (hall u hu u₀ hu₀).1).symm⟩
  obtain ⟨Y, hYe⟩ : ∃ Y : ℤ × ℤ → ℤ, ∀ u ∈ L, u.2 - u₀.2 = 3 ^ t * Y u :=
    ⟨fun u => (u.2 - u₀.2) / 3 ^ t,
      fun u hu => (Int.mul_ediv_cancel' (hall u hu u₀ hu₀).2).symm⟩
  have hX0 : X u₀ = 0 := by
    have := hXe u₀ hu₀
    rw [sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h3t
  have hY0 : Y u₀ = 0 := by
    have := hYe u₀ hu₀
    rw [sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h3t
  have hform : ∀ u ∈ L, ∀ w ∈ L, triForm u w = (3 ^ t) ^ 2 *
      ((X u - X w) ^ 2 + (X u - X w) * (Y u - Y w) + (Y u - Y w) ^ 2) := by
    intro u hu w hw
    have e1 : u.1 - w.1 = 3 ^ t * (X u - X w) := by
      have := hXe u hu; have := hXe w hw; linarith
    have e2 : u.2 - w.2 = 3 ^ t * (Y u - Y w) := by
      have := hYe u hu; have := hYe w hw; linarith
    unfold triForm
    rw [e1, e2]; ring
  have hw0 : ¬ (3 ∣ X w₀ ∧ 3 ∣ Y w₀) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine hbad ⟨⟨-x, ?_⟩, ⟨-y, ?_⟩⟩
    · have := hXe w₀ hw₀
      rw [hx] at this
      rw [pow_succ]; linarith
    · have := hYe w₀ hw₀
      rw [hy] at this
      rw [pow_succ]; linarith
  have h9 : ((3 : ℤ) ^ t) ^ 2 ≠ 0 := by positivity
  by_cases hI : ∃ u ∈ L, ¬ 3 ∣ X u - Y u
  · -- case I: the class is the residue of `X − Y`
    refine ⟨fun u => X u - Y u, ?_, ?_⟩
    · obtain ⟨u, hu, hu3⟩ := hI
      refine ⟨u, hu, u₀, hu₀, ?_⟩
      show (X u - Y u) % 3 ≠ (X u₀ - Y u₀) % 3
      rw [hX0, hY0]; omega
    · intro a ha b hb c hc e he hab' hce heq
      have hab'' : (X a - Y a) % 3 ≠ (X b - Y b) % 3 := hab'
      have hce' : (X c - Y c) % 3 = (X e - Y e) % 3 := hce
      rw [hform a ha b hb, hform c hc e he] at heq
      have heq' := mul_left_cancel₀ h9 heq
      have d1 : ¬ 3 ∣ (X a - X b) - (Y a - Y b) := by omega
      have d2 : 3 ∣ (X c - X e) - (Y c - Y e) := by omega
      have hcross := (tri_mod3 (X a - X b) (Y a - Y b)).2 d1
      have hwithin := (tri_mod3 (X c - X e) (Y c - Y e)).1 d2
      rw [heq'] at hcross
      omega
  · -- case II: all values `X − Y` are divisible by 3; the class is the residue of `X`
    push Not at hI
    have hXw : ¬ 3 ∣ X w₀ := by
      intro h
      have := hI w₀ hw₀
      exact hw0 ⟨h, by omega⟩
    refine ⟨X, ⟨w₀, hw₀, u₀, hu₀, by rw [hX0]; omega⟩, ?_⟩
    intro a ha b hb c hc e he hab' hce heq
    rw [hform a ha b hb, hform c hc e he] at heq
    have heq' := mul_left_cancel₀ h9 heq
    have ia := hI a ha
    have ib := hI b hb
    have ic := hI c hc
    have ie := hI e he
    have d1 : 3 ∣ (X a - X b) - (Y a - Y b) := by omega
    have d2 : 3 ∣ (X c - X e) - (Y c - Y e) := by omega
    have n1 : ¬ 3 ∣ X a - X b := by omega
    have n2 : 3 ∣ X c - X e := by omega
    have hcross := (tri_mod9 (X a - X b) (Y a - Y b) d1).2 n1
    have hwithin := (tri_mod9 (X c - X e) (Y c - Y e) d2).1 n2
    rw [heq'] at hcross
    omega

theorem fin3_residue (z : ℤ) : ∃ m : Fin 3, z % 3 = (m.val : ℤ) := by
  have h : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by simpa using h⟩

/-- **The triangular lattice.** `n ≥ 2` points `x + y·ζ` (`x`, `y` integers), no three collinear,
determine `D` distinct distances with `5n ≤ 12·D + 3`. -/
theorem triangular_lattice (L : Finset (ℤ × ℤ)) (hc : NoThreeCollinear (L.image triPoint))
    (hL : 2 ≤ L.card) : 5 * L.card ≤ 12 * numDistances (L.image triPoint) + 3 := by
  classical
  have hinj := triPoint_injective
  have hC : ∀ Q : Finset Plane, (∃ M : Finset (ℤ × ℤ), Q = M.image triPoint) →
      NoThreeCollinear Q → 2 ≤ Q.card → 5 * Q.card ≤ 12 * numDistances Q + 3 := by
    apply three_classes_bound (fun Q => ∃ M : Finset (ℤ × ℤ), Q = M.image triPoint)
    · -- hereditary
      rintro Q ⟨M, rfl⟩ S hS
      refine ⟨M.filter fun u => triPoint u ∈ S, ?_⟩
      ext p
      simp only [mem_image, mem_filter]
      constructor
      · intro hp
        obtain ⟨u, hu, rfl⟩ := mem_image.1 (hS hp)
        exact ⟨u, ⟨hu, hp⟩, rfl⟩
      · rintro ⟨u, ⟨_, hu⟩, rfl⟩
        exact hu
    · -- the split into classes
      rintro Q ⟨M, rfl⟩ h2
      have hM : 2 ≤ M.card := h2.trans card_image_le
      obtain ⟨r, ⟨a, ha, b, hb, hab⟩, hsep⟩ := tri_coloring M hM
      refine ⟨fun m => (M.filter fun u => r u % 3 = (m.val : ℤ)).image triPoint, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        refine disjoint_left.2 fun p hp hq => hij ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
        obtain ⟨w, hw, huw⟩ := mem_image.1 hq
        have huw' := hinj huw
        subst huw'
        have h1 := (mem_filter.1 hu).2
        have h2' := (mem_filter.1 hw).2
        have h3 : (i.val : ℤ) = (j.val : ℤ) := h2'.symm.trans h1 |>.symm
        exact Fin.ext (by exact_mod_cast h3)
      · ext p
        simp only [mem_image, mem_union, mem_filter]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have h : r u % 3 = 0 ∨ r u % 3 = 1 ∨ r u % 3 = 2 := by omega
          rcases h with h | h | h
          · exact Or.inl (Or.inl ⟨u, ⟨hu, by simpa using h⟩, rfl⟩)
          · exact Or.inl (Or.inr ⟨u, ⟨hu, by simpa using h⟩, rfl⟩)
          · exact Or.inr ⟨u, ⟨hu, by simpa using h⟩, rfl⟩
        · rintro ((⟨u, ⟨hu, -⟩, rfl⟩ | ⟨u, ⟨hu, -⟩, rfl⟩) | ⟨u, ⟨hu, -⟩, rfl⟩) <;>
            exact ⟨u, hu, rfl⟩
      · obtain ⟨i, hi⟩ := fin3_residue (r a)
        obtain ⟨j, hj⟩ := fin3_residue (r b)
        exact ⟨i, j, fun e => hab (by rw [hi, hj, e]),
          ⟨triPoint a, mem_image_of_mem _ (mem_filter.2 ⟨ha, hi⟩)⟩,
          ⟨triPoint b, mem_image_of_mem _ (mem_filter.2 ⟨hb, hj⟩)⟩⟩
      · refine disjoint_left.2 fun d hd1 hd2 => ?_
        obtain ⟨m, -, hm⟩ := mem_biUnion.1 hd1
        obtain ⟨z, hz, hz'⟩ := mem_biUnion.1 hd2
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hm
        obtain ⟨hp, hq, -⟩ := mem_offDiag.1 hpq
        obtain ⟨c, hc', rfl⟩ := mem_image.1 hp
        obtain ⟨e, he, rfl⟩ := mem_image.1 hq
        obtain ⟨⟨p', q'⟩, hpq', heq⟩ := mem_image.1 hz'
        obtain ⟨hp', hq'⟩ := mem_product.1 hpq'
        obtain ⟨a', ha', rfl⟩ := mem_image.1 hp'
        obtain ⟨b', hb', rfl⟩ := mem_image.1 hq'
        have h3 : (triForm a' b' : ℝ) = triForm c e := by
          rw [← dist_triPoint, ← dist_triPoint]
          exact congrArg (· ^ 2) heq
        refine hsep a' (mem_filter.1 ha').1 b' (mem_filter.1 hb').1 c (mem_filter.1 hc').1 e
          (mem_filter.1 he).1 ?_ ?_ (by exact_mod_cast h3)
        · intro hcon
          apply (mem_filter.1 hz).2
          have h4 : (z.1.val : ℤ) = (z.2.val : ℤ) :=
            ((mem_filter.1 ha').2.symm.trans hcon).trans (mem_filter.1 hb').2
          exact Fin.ext (by exact_mod_cast h4)
        · exact (mem_filter.1 hc').2.trans (mem_filter.1 he).2.symm
  have key := hC _ ⟨L, rfl⟩ hc (by rwa [card_image_of_injective _ hinj])
  rwa [card_image_of_injective _ hinj] at key

end Erdos1082
