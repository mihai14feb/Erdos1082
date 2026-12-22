import Erdos1082.Basic

/-!
# Two concentric regular polygons with generic phase

We work in `ℂ` (the Euclidean plane with the same distance). The first polygon is `a·ζ^j`, the second `b·ζ^j`,
with `ζ` a primitive root of order `N`. The phase is “generic” if the polygons have no common axis of
symmetry, that is, `conj(u) ≠ u·ζ^i` for `u = conj(a)·b` and every `i`.
Then the distances between the rings alone are already `N`, as many as half the number of points.
-/

open Finset ComplexConjugate

namespace Erdos1082

/-- The union of two concentric regular polygons with `N` vertices. -/
noncomputable def twoPolygons (N : ℕ) (ζ a b : ℂ) : Finset ℂ := by
  classical
  exact (range N).image (fun j => a * ζ ^ j) ∪ (range N).image (fun j => b * ζ ^ j)

theorem card_twoPolygons_le (N : ℕ) (ζ a b : ℂ) : (twoPolygons N ζ a b).card ≤ 2 * N := by
  classical
  unfold twoPolygons
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := range N) (f := fun j => a * ζ ^ j)
  have h2 := card_image_le (s := range N) (f := fun j => b * ζ ^ j)
  rw [card_range] at h1 h2
  omega

/-- Two complex numbers with the same modulus and the same real part are equal or conjugate. -/
theorem eq_or_eq_conj {z w : ℂ} (hn : Complex.normSq z = Complex.normSq w) (hr : z.re = w.re) :
    z = w ∨ z = conj w := by
  rw [Complex.normSq_apply, Complex.normSq_apply, hr] at hn
  have h : (z.im - w.im) * (z.im + w.im) = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (Complex.ext hr (sub_eq_zero.1 h))
  · refine Or.inr (Complex.ext (by simpa using hr) ?_)
    simpa using eq_neg_of_add_eq_zero_left h

theorem normSq_sub_eq (a z : ℂ) :
    Complex.normSq (a - z) = Complex.normSq a + Complex.normSq z - 2 * (conj a * z).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Generic phase: at least `N` distinct distances. -/
theorem two_polygons_generic (N : ℕ) (hN : 0 < N) (ζ a b : ℂ) (hζ : IsPrimitiveRoot ζ N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : ∀ i : ℕ, conj (conj a * b) ≠ conj a * b * ζ ^ i) :
    N ≤ numDistances (twoPolygons N ζ a b) := by
  classical
  have hz : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hN.ne', one_pow]
  have hzc : conj ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hz]; simp
  have hzk : ∀ k : ℕ, Complex.normSq (ζ ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have hu : conj a * b ≠ 0 := mul_ne_zero ((map_ne_zero _).2 ha) hb
  have hinj : Set.InjOn (fun j : ℕ => dist a (b * ζ ^ j)) (range N : Set ℕ) := by
    intro j hj k hk hjk
    have hsq : Complex.normSq (a - b * ζ ^ j) = Complex.normSq (a - b * ζ ^ k) := by
      have : dist a (b * ζ ^ j) = dist a (b * ζ ^ k) := hjk
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, this]
    rw [normSq_sub_eq, normSq_sub_eq] at hsq
    simp only [Complex.normSq_mul, hzk] at hsq
    have hre : (conj a * b * ζ ^ j).re = (conj a * b * ζ ^ k).re := by
      rw [mul_assoc, mul_assoc]; linarith
    have hns : Complex.normSq (conj a * b * ζ ^ j) = Complex.normSq (conj a * b * ζ ^ k) := by
      rw [Complex.normSq_mul, Complex.normSq_mul _ (ζ ^ k), hzk, hzk]
    rcases eq_or_eq_conj hns hre with h | h
    · exact hζ.pow_inj (by simpa using hj) (by simpa using hk) (mul_left_cancel₀ hu h)
    · exfalso
      refine hgen (j + k) ?_
      have hk1 : conj ζ ^ k * ζ ^ k = 1 := by rw [← mul_pow, hzc, one_pow]
      calc conj (conj a * b) = conj (conj a * b) * (conj ζ ^ k * ζ ^ k) := by rw [hk1, mul_one]
        _ = conj (conj a * b * ζ ^ k) * ζ ^ k := by rw [map_mul _ (conj a * b), map_pow]; ring
        _ = conj a * b * ζ ^ (j + k) := by rw [← h, pow_add]; ring
  calc N = ((range N).image fun j : ℕ => dist a (b * ζ ^ j)).card := by
        rw [card_image_of_injOn hinj, card_range]
    _ ≤ numDistances (twoPolygons N ζ a b) := by
        refine card_le_card fun r hr => ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
        refine dist_mem ?_ ?_ ?_
        · exact mem_union_left _ (mem_image.2 ⟨0, mem_range.2 hN, by simp⟩)
        · exact mem_union_right _ (mem_image.2 ⟨j, hj, rfl⟩)
        · intro h
          refine hgen (2 * j) ?_
          have hj1 : conj ζ ^ j * ζ ^ j = 1 := by rw [← mul_pow, hzc, one_pow]
          have hreal : conj a * b * ζ ^ j = conj (conj a * b * ζ ^ j) := by
            rw [mul_assoc, ← h, map_mul, Complex.conj_conj, mul_comm]
          calc conj (conj a * b) = conj (conj a * b) * (conj ζ ^ j * ζ ^ j) := by rw [hj1, mul_one]
            _ = conj (conj a * b * ζ ^ j) * ζ ^ j := by rw [map_mul _ (conj a * b), map_pow]; ring
            _ = conj a * b * ζ ^ (2 * j) := by rw [← hreal, two_mul, pow_add]; ring

/-- So two concentric regular polygons with generic phase do not give a counterexample. -/
theorem two_polygons_not_counterexample (N : ℕ) (hN : 0 < N) (ζ a b : ℂ) (hζ : IsPrimitiveRoot ζ N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hgen : ∀ i : ℕ, conj (conj a * b) ≠ conj a * b * ζ ^ i) :
    (twoPolygons N ζ a b).card / 2 ≤ numDistances (twoPolygons N ζ a b) := by
  have h1 := card_twoPolygons_le N ζ a b
  have h2 := two_polygons_generic N hN ζ a b hζ ha hb hgen
  omega

end Erdos1082
