import Erdos1082.Polygons

/-!
# Two concentric regular polygons of different sizes

A `p`-gon and a `q`-gon, concentric, without common vertices, have at least `lcm(p,q)/2` distances
between them: the angle differences run through all `lcm(p,q)` classes, and the cosine merges at most two.
So a counterexample with `n` points cannot contain two such polygons with `n ≤ lcm(p,q) + 1`.
(The observation was proposed by Astra; the formal proof is here.)
-/

open Finset ComplexConjugate

namespace Erdos1082

/-- The regular polygon with `p` vertices (`p ∣ L`), written with a primitive root `ζ` of order `L`. -/
noncomputable def regPolygon (L p : ℕ) (ζ a : ℂ) : Finset ℂ := by
  classical
  exact (range p).image fun j => a * ζ ^ (L / p * j)

theorem mem_regPolygon {L p : ℕ} (hp : 0 < p) (hpL : p ∣ L) {ζ : ℂ} (hζ : ζ ^ L = 1) (a : ℂ) (m : ℕ) :
    a * ζ ^ (L / p * m) ∈ regPolygon L p ζ a := by
  classical
  refine mem_image.2 ⟨m % p, mem_range.2 (Nat.mod_lt _ hp), ?_⟩
  have h : ζ ^ (L / p * (m % p)) = ζ ^ (L / p * m) := by
    conv_rhs => rw [← Nat.mod_add_div m p, mul_add, pow_add, ← mul_assoc, Nat.div_mul_cancel hpL,
      pow_mul ζ L, hζ, one_pow, mul_one]
  simp only [h]

/-- `lcm/p` and `lcm/q` are coprime. -/
theorem coprime_lcm_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Nat.Coprime (Nat.lcm p q / p) (Nat.lcm p q / q) := by
  obtain ⟨p', q', hco, h1, h2⟩ := Nat.exists_coprime p q
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left _ hp
  set g := Nat.gcd p q with hgdef
  have hL : Nat.lcm p q = p' * q' * g := by
    have h := Nat.gcd_mul_lcm p q
    rw [← hgdef] at h
    refine Nat.eq_of_mul_eq_mul_left hg ?_
    rw [h]
    calc p * q = (p' * g) * (q' * g) := by rw [← h1, ← h2]
      _ = g * (p' * q' * g) := by ring
  have e1 : Nat.lcm p q / p = q' :=
    Nat.div_eq_of_eq_mul_left hp (by rw [hL]; conv_rhs => rw [h1]
                                     ring)
  have e2 : Nat.lcm p q / q = p' :=
    Nat.div_eq_of_eq_mul_left hq (by rw [hL]; conv_rhs => rw [h2]
                                     ring)
  rw [e1, e2]
  exact hco.symm

/-- Every `k` is a difference `Q·j - P·i`, if `P` and `Q` are coprime. -/
theorem exists_difference {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (h : Nat.Coprime P Q) (k : ℕ) :
    ∃ i j : ℕ, Q * j = P * i + k := by
  obtain ⟨x, hx0, hxk⟩ := Nat.chineseRemainder h.symm 0 k
  obtain ⟨j, rfl⟩ := (Nat.modEq_zero_iff_dvd).1 hx0
  have hle : k ≤ Q * (j + P * k) := by
    have : 1 * k ≤ Q * P * k := Nat.mul_le_mul_right _ (Nat.mul_pos hQ hP)
    nlinarith
  have hmod : k ≡ Q * (j + P * k) [MOD P] := by
    refine hxk.symm.trans ?_
    have : Q * (j + P * k) = Q * j + P * (Q * k) := by ring
    rw [this]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 ⟨Q * k, by omega⟩
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
  exact ⟨i, j + P * k, by omega⟩

/-- Two concentric regular polygons, without common vertices, give at least `lcm(p,q)/2` distances. -/
theorem lcm_two_polygons {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ζ a b : ℂ}
    (hζ : IsPrimitiveRoot ζ (Nat.lcm p q)) (ha : a ≠ 0) (hb : b ≠ 0) (A : Finset ℂ)
    (h1 : regPolygon (Nat.lcm p q) p ζ a ⊆ A) (h2 : regPolygon (Nat.lcm p q) q ζ b ⊆ A)
    (hd : ∀ x ∈ regPolygon (Nat.lcm p q) p ζ a, ∀ y ∈ regPolygon (Nat.lcm p q) q ζ b, x ≠ y) :
    Nat.lcm p q ≤ 2 * numDistances A := by
  classical
  set L := Nat.lcm p q with hLdef
  have hL : 0 < L := Nat.lcm_pos hp hq
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hL.ne'
  have hz : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hzk : ∀ k : ℕ, Complex.normSq (ζ ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have hu : conj a * b ≠ 0 := mul_ne_zero ((map_ne_zero _).2 ha) hb
  have key : ∀ j k : ℕ, dist a (b * ζ ^ j) = dist a (b * ζ ^ k) →
      conj a * b * ζ ^ j = conj a * b * ζ ^ k ∨ conj a * b * ζ ^ j = conj (conj a * b * ζ ^ k) := by
    intro j k hjk
    have hsq : Complex.normSq (a - b * ζ ^ j) = Complex.normSq (a - b * ζ ^ k) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, hjk]
    rw [normSq_sub_eq, normSq_sub_eq] at hsq
    simp only [Complex.normSq_mul, hzk] at hsq
    refine eq_or_eq_conj ?_ ?_
    · rw [Complex.normSq_mul, Complex.normSq_mul _ (ζ ^ k), hzk, hzk]
    · rw [mul_assoc, mul_assoc]; linarith
  have hinj : ∀ j ∈ range L, ∀ k ∈ range L, conj a * b * ζ ^ j = conj a * b * ζ ^ k → j = k :=
    fun j hj k hk h => hζ.pow_inj (mem_range.1 hj) (mem_range.1 hk) (mul_left_cancel₀ hu h)
  have hc : (range L).card ≤ 2 * ((range L).image fun k => dist a (b * ζ ^ k)).card := by
    refine card_le_mul_card_image _ _ fun r _ => ?_
    by_contra hcon
    obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := two_lt_card_iff.1 (not_le.1 hcon)
    simp only [mem_filter] at hj hk hl
    rcases key j k (hj.2.trans hk.2.symm) with e | e
    · exact hjk (hinj j hj.1 k hk.1 e)
    rcases key j l (hj.2.trans hl.2.symm) with e' | e'
    · exact hjl (hinj j hj.1 l hl.1 e')
    exact hkl (hinj k hk.1 l hl.1 ((starRingEnd ℂ).injective (e.symm.trans e')))
  rw [card_range] at hc
  refine hc.trans (Nat.mul_le_mul_left 2 (card_le_card fun r hr => ?_))
  obtain ⟨k, -, rfl⟩ := mem_image.1 hr
  have hP : 0 < L / p := Nat.div_pos (Nat.le_of_dvd hL (Nat.dvd_lcm_left p q)) hp
  have hQ : 0 < L / q := Nat.div_pos (Nat.le_of_dvd hL (Nat.dvd_lcm_right p q)) hq
  obtain ⟨i, j, hij⟩ := exists_difference hP hQ (coprime_lcm_div hp hq) k
  have hx := mem_regPolygon hp (Nat.dvd_lcm_left p q) hζ.pow_eq_one a i
  have hy := mem_regPolygon hq (Nat.dvd_lcm_right p q) hζ.pow_eq_one b j
  have he : dist (a * ζ ^ (L / p * i)) (b * ζ ^ (L / q * j)) = dist a (b * ζ ^ k) := by
    have : a * ζ ^ (L / p * i) - b * ζ ^ (L / q * j) = ζ ^ (L / p * i) * (a - b * ζ ^ k) := by
      rw [hij, pow_add]; ring
    rw [dist_eq_norm, this, norm_mul, norm_pow, hnorm, one_pow, one_mul, dist_eq_norm]
  rw [← he]
  exact dist_mem (h1 hx) (h2 hy) (hd _ hx _ hy)

/-- The reduction used in the search: if `n ≤ lcm(p,q) + 1`, the set is not a counterexample. -/
theorem lcm_not_counterexample {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ζ a b : ℂ}
    (hζ : IsPrimitiveRoot ζ (Nat.lcm p q)) (ha : a ≠ 0) (hb : b ≠ 0) (A : Finset ℂ)
    (h1 : regPolygon (Nat.lcm p q) p ζ a ⊆ A) (h2 : regPolygon (Nat.lcm p q) q ζ b ⊆ A)
    (hd : ∀ x ∈ regPolygon (Nat.lcm p q) p ζ a, ∀ y ∈ regPolygon (Nat.lcm p q) q ζ b, x ≠ y)
    (hn : A.card ≤ Nat.lcm p q + 1) : A.card / 2 ≤ numDistances A := by
  have := lcm_two_polygons hp hq hζ ha hb A h1 h2 hd
  omega

/-- If neither of the two sizes divides the other, the two polygons (plus at most one more point,
for example the center) do not give a counterexample. -/
theorem two_polygons_non_divisible {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : ¬ p ∣ q) (hqp : ¬ q ∣ p)
    {ζ a b : ℂ} (hζ : IsPrimitiveRoot ζ (Nat.lcm p q)) (ha : a ≠ 0) (hb : b ≠ 0) (A : Finset ℂ)
    (h1 : regPolygon (Nat.lcm p q) p ζ a ⊆ A) (h2 : regPolygon (Nat.lcm p q) q ζ b ⊆ A)
    (hd : ∀ x ∈ regPolygon (Nat.lcm p q) p ζ a, ∀ y ∈ regPolygon (Nat.lcm p q) q ζ b, x ≠ y)
    (hn : A.card ≤ p + q + 1) : A.card / 2 ≤ numDistances A := by
  refine lcm_not_counterexample hp hq hζ ha hb A h1 h2 hd (hn.trans ?_)
  have hL : 0 < Nat.lcm p q := Nat.lcm_pos hp hq
  have two : ∀ {m L : ℕ}, m ∣ L → 0 < L → L ≠ m → 2 * m ≤ L := by
    rintro m L ⟨t, rfl⟩ h0 hne
    have ht : 2 ≤ t := by
      rcases t with _ | _ | t
      · simp at h0
      · simp at hne
      · omega
    calc 2 * m ≤ t * m := Nat.mul_le_mul_right _ ht
      _ = m * t := Nat.mul_comm _ _
  have e1 := two (Nat.dvd_lcm_left p q) hL fun h => hqp (by
    have := Nat.dvd_lcm_right p q; rwa [h] at this)
  have e2 := two (Nat.dvd_lcm_right p q) hL fun h => hpq (by
    have := Nat.dvd_lcm_left p q; rwa [h] at this)
  omega

end Erdos1082
