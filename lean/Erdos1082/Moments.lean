import Erdos1082.LinearA

/-!
# The moments lemma (Astra): the final arithmetic part

This is the last step of the moment lemma proposed by Astra (see `docs/NOTES.md`, section 8). Notation, after normalization: the two concentric circles have
squared radii `1 - v` and `1 + v`; `m` and `w` are the means of `‖y‖²` and `‖y‖⁴`.

ONLY the last step is formalized here: the relations obtained from the moments and the diameter are
incompatible for `n ≥ 24`. The rest of the lemma (the moments, the Bézout step, concentricity) is
checked by hand and in exact arithmetic (`code/audit_moments.py`), not in Lean.
-/

open Finset

namespace Erdos1082

/-- The final contradiction: `htp` is `t₊ ≤ Δ² ≤ 4(1+v)`, `h1` is relation (1) between the moments, and
`hw1`, `hw2` are the bounds for the variance of the radii. -/
theorem moments_final {n v m w : ℝ} (hn : 24 ≤ n) (hv : 0 < v)
    (htp : 1 + 2 * m + n * v ≤ 4 * (1 + v))
    (h1 : (n ^ 2 - 1) * v ^ 2 = 6 * m - 12 * m ^ 2 + 9 * w)
    (hw1 : m ^ 2 ≤ w) (hw2 : m ≤ 19 / 20 → m ^ 2 + 2 * (19 / 20 - m) ^ 2 ≤ w) : False := by
  have h2 : (n - 4) * v ≤ 3 - 2 * m := by nlinarith
  have h3 : 0 < (n - 4) * v := mul_pos (by linarith) hv
  have h4 : ((n - 4) * v) ^ 2 ≤ (3 - 2 * m) ^ 2 := pow_le_pow_left₀ h3.le h2 2
  have h5 : (69 / 100 : ℝ) * (n ^ 2 - 1) ≤ (n - 4) ^ 2 := by nlinarith [sq_nonneg (n - 24)]
  have h6 : (69 / 100 : ℝ) * ((n ^ 2 - 1) * v ^ 2) ≤ ((n - 4) * v) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg v)]
  rw [h1] at h6
  have h7 : (69 / 100 : ℝ) * (6 * m - 12 * m ^ 2 + 9 * w) ≤ (3 - 2 * m) ^ 2 := h6.trans h4
  rcases le_or_gt m (19 / 20) with hc | hc
  · have := hw2 hc
    nlinarith [sq_nonneg (m - 3729 / 6350)]
  · have hm2 : m < 3 / 2 := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 19 / 20)
      (by linarith : (0 : ℝ) ≤ 3 / 2 - m)]

/-- The variance bound between two groups: if a fraction `f ≥ 2/3` of the values has mean
`mG ≥ 19/20`, and the total mean is `m ≤ 19/20`, then the variance is at least `2(19/20 - m)²`.
Here `mc` is the mean of the other values, and `q ≥ f·mG² + (1-f)·mc²` is the mean of the squares. -/
theorem two_group_variance {f mG mc m q : ℝ} (hf : 2 / 3 ≤ f) (hf1 : f < 1)
    (hm : m = f * mG + (1 - f) * mc) (hq : f * mG ^ 2 + (1 - f) * mc ^ 2 ≤ q)
    (hG : 19 / 20 ≤ mG) (hm' : m ≤ 19 / 20) : m ^ 2 + 2 * (19 / 20 - m) ^ 2 ≤ q := by
  have h1 : 0 < 1 - f := by linarith
  -- (1 - f)·(mc - m) = -f·(mG - m)
  have e1 : (1 - f) * (mc - m) = -(f * (mG - m)) := by rw [hm]; ring
  have e2 : f * mG ^ 2 + (1 - f) * mc ^ 2 - m ^ 2 = f * (mG - m) ^ 2 + (1 - f) * (mc - m) ^ 2 := by
    rw [hm]; ring
  have e3 : (1 - f) * ((1 - f) * (mc - m) ^ 2) = f ^ 2 * (mG - m) ^ 2 := by
    have : ((1 - f) * (mc - m)) ^ 2 = (f * (mG - m)) ^ 2 := by rw [e1]; ring
    nlinarith
  have h2 : 0 ≤ mG - m := by linarith
  have h3 : (19 / 20 - m) ^ 2 ≤ (mG - m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- (1-f)·variance ≥ f·(mG-m)², and f ≥ 2(1-f)
  have h4 : (1 - f) * (f * (mG - m) ^ 2 + (1 - f) * (mc - m) ^ 2) = f * (mG - m) ^ 2 := by
    nlinarith
  have h5 : 2 * (1 - f) * (mG - m) ^ 2 ≤ f * (mG - m) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h6 : 2 * (mG - m) ^ 2 ≤ f * (mG - m) ^ 2 + (1 - f) * (mc - m) ^ 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon h1]
  nlinarith

/-! ### Moments of the distances at a point with profile `(3, 2, …, 2)` -/

/-- If from `p` the distance `d₀` is seen three times and all the others twice, then for
any function `f`, the sum of the values `f (dist p q)` is `f 0 + 2·∑_d f d + f d₀`. -/
theorem sum_profile {P : Finset Plane} {p : Plane} (hp : p ∈ P) {d₀ : ℝ} (hd₀ : d₀ ∈ distances P)
    (h3 : delta P p d₀ = 3) (h2 : ∀ d ∈ distances P, d ≠ d₀ → delta P p d = 2) (f : ℝ → ℝ) :
    ∑ q ∈ P, f (dist p q) = f 0 + 2 * ∑ d ∈ distances P, f d + f d₀ := by
  classical
  have h := sum_distClasses hp fun q => f (dist p q)
  rw [dist_self] at h
  have e1 : ∀ d ∈ distances P, ∑ q ∈ distClass P p d, f (dist p q) = (delta P p d : ℝ) * f d := by
    intro d _
    rw [← sum_distClass_const]
    exact sum_congr rfl fun q hq => by rw [(mem_distClass.1 hq).2.2]
  have e2 : ∀ d ∈ distances P, (delta P p d : ℝ) * f d = 2 * f d + if d = d₀ then f d else 0 := by
    intro d hd
    by_cases hdd : d = d₀
    · rw [hdd, h3, if_pos rfl]; push_cast; ring
    · rw [h2 d hd hdd, if_neg hdd]; push_cast; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos hd₀] at h
  linarith

/-- The moments: `∑_q dist(p,q)^(2j) − 2·∑_d d^(2j) = d₀^(2j)` for `j ≥ 1`. -/
theorem moment_profile {P : Finset Plane} {p : Plane} (hp : p ∈ P) {d₀ : ℝ} (hd₀ : d₀ ∈ distances P)
    (h3 : delta P p d₀ = 3) (h2 : ∀ d ∈ distances P, d ≠ d₀ → delta P p d = 2) {j : ℕ}
    (hj : 1 ≤ j) :
    ∑ q ∈ P, dist p q ^ (2 * j) - 2 * ∑ d ∈ distances P, d ^ (2 * j) = d₀ ^ (2 * j) := by
  have h := sum_profile hp hd₀ h3 h2 fun x => x ^ (2 * j)
  rw [h, zero_pow (by omega)]
  ring

/-- The sum of the squared distances from `p`, relative to the center of mass `g`. -/
theorem sum_sq_dist_centroid (A : Finset Plane) (hA : 0 < A.card) (p : Plane) :
    ∑ q ∈ A, dist p q ^ 2 = A.card * dist p ((A.card : ℝ)⁻¹ • ∑ q ∈ A, q) ^ 2 +
      ∑ q ∈ A, ‖q - (A.card : ℝ)⁻¹ • ∑ q ∈ A, q‖ ^ 2 := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA
  set g : Plane := (A.card : ℝ)⁻¹ • ∑ q ∈ A, q with hg
  have hsum : ∑ q ∈ A, (q - g) = 0 := by
    rw [sum_sub_distrib, sum_const, hg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul, sub_self]
  have e2 : ∀ q ∈ A, dist p q ^ 2 =
      ‖p - g‖ ^ 2 - 2 * inner ℝ (p - g) (q - g) + ‖q - g‖ ^ 2 := by
    intro q _
    rw [dist_eq_norm, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  rw [sum_congr rfl e2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, hsum,
    inner_zero_right, sum_const, nsmul_eq_mul, dist_eq_norm]
  ring

/-- At a point with profile `(3, 2, …, 2)`, the square of the triple distance is an affine function of
the squared distance to the center of mass: `d₀² = n·‖p − g‖² + c`. -/
theorem triple_distance {P : Finset Plane} {p : Plane} (hp : p ∈ P) {d₀ : ℝ}
    (hd₀ : d₀ ∈ distances P) (h3 : delta P p d₀ = 3)
    (h2 : ∀ d ∈ distances P, d ≠ d₀ → delta P p d = 2) :
    d₀ ^ 2 = P.card * dist p ((P.card : ℝ)⁻¹ • ∑ q ∈ P, q) ^ 2 +
      (∑ q ∈ P, ‖q - (P.card : ℝ)⁻¹ • ∑ q ∈ P, q‖ ^ 2 - 2 * ∑ d ∈ distances P, d ^ 2) := by
  have h1 := moment_profile hp hd₀ h3 h2 (j := 1) le_rfl
  have h4 := sum_sq_dist_centroid P (card_pos.2 ⟨p, hp⟩) p
  simp only [mul_one] at h1
  linarith

end Erdos1082
