import Erdos1082.PerfectCircle
import Mathlib.Tactic.ComputeDegree

/-!
# Second-order rigidity of deletions

Notation: for finite `S`, `centroidCoord S i` is coordinate `i` of the centroid, and `S` is
*isotropic* if the inertia tensor with respect to the centroid is a multiple of the identity:
`∑ (b₀² − b₁²) = 0` and `∑ b₀ b₁ = 0`, where `b = y − centroid`.

The results (all without `sorry`):

* `circle_five`: if at least five distinct points on a circle give the same value to the form
  `2α(a₀² − a₁²) + 8β a₀a₁ − 4(a₀L₀ + a₁L₁)`, then `α = β = L₀ = L₁ = 0`
  (a nonzero complex polynomial of degree at most 4 has at most 4 roots).
* `five_isotropic`: if five points have the same sums `∑_{y∈S} |x−y|²` and `∑_{y∈S} |x−y|⁴`,
  then `S` is isotropic (and the moment `∑ |b|² b` vanishes).
* `at_most_two_isotropic`: for EVERY finite set `P`, at most two of the deletions
  `P ∖ {q}` are isotropic.
* `deletions_five_perfect`: at most two deletions `P ∖ {q}` are configurations with `2D+1` points
  and `D` distances that have at least five perfect points.
* `isotropy_implies_question1`, `five_profile_implies_question1`,
  `five_perfect_implies_question1`: three explicit hypotheses, each sufficient for (i).
-/

open Finset Polynomial
open scoped Classical

namespace Erdos1082

/-! ### Algebra: at most four roots -/

/-- A complex polynomial `A₄X⁴ + A₃X³ + A₂X² + A₁X + A₀` with `A₄ ≠ 0` or `A₃ ≠ 0` has at most four
roots. -/
theorem card_roots_le_four (Z : Finset ℂ) (A4 A3 A2 A1 A0 : ℂ) (hA : A4 ≠ 0 ∨ A3 ≠ 0)
    (hZ : ∀ z ∈ Z, A4 * z ^ 4 + A3 * z ^ 3 + A2 * z ^ 2 + A1 * z + A0 = 0) : Z.card ≤ 4 := by
  classical
  set Q : ℂ[X] := C A4 * X ^ 4 + C A3 * X ^ 3 + C A2 * X ^ 2 + C A1 * X + C A0 with hQ
  have h4 : Q.coeff 4 = A4 := by simp [hQ]
  have h3 : Q.coeff 3 = A3 := by simp [hQ]
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at h4 h3
    rcases hA with h' | h'
    · exact h' h4.symm
    · exact h' h3.symm
  have hdeg : Q.natDegree ≤ 4 := by
    rw [hQ]
    compute_degree
  have hsub : Z ⊆ Q.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def]
    simpa [hQ] using hZ z hz
  calc Z.card ≤ Q.roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q
    _ ≤ 4 := hdeg

/-- The identity that passes from the circle to a complex polynomial: for `w = a + bi` with `a² + b² = r`,
`Γ̄w⁴ − 4Λ̄w³ − 2κw² − 4Λrw + Γr² = w²·(2V − 2κ)`, where `V` is the form on the circle. -/
theorem circle_identity (a b r κ α β L0 L1 : ℝ) (hr : a ^ 2 + b ^ 2 = r)
    (hV : 2 * α * (a ^ 2 - b ^ 2) + 8 * β * (a * b) - 4 * (a * L0 + b * L1) = κ) :
    (starRingEnd ℂ) ⟨2 * α, 4 * β⟩ * (⟨a, b⟩ : ℂ) ^ 4 +
        (-4 * (starRingEnd ℂ) ⟨L0, L1⟩) * (⟨a, b⟩ : ℂ) ^ 3 +
        (-2 * (κ : ℂ)) * (⟨a, b⟩ : ℂ) ^ 2 + (-4 * ⟨L0, L1⟩ * (r : ℂ)) * (⟨a, b⟩ : ℂ) +
        (⟨2 * α, 4 * β⟩ : ℂ) * (r : ℂ) ^ 2 = 0 := by
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re]
    norm_num
    linear_combination (2 * (a ^ 2 - b ^ 2)) * hV -
      (2 * α * (a ^ 2 + b ^ 2 + r) - 4 * (L0 * a - L1 * b)) * hr
  · simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im]
    norm_num
    linear_combination (4 * (a * b)) * hV -
      (4 * β * (a ^ 2 + b ^ 2 + r) - 4 * (L0 * b + L1 * a)) * hr

/-- **Five points on a circle.** If at least five distinct points `(a₀, a₁)` with
`a₀² + a₁² = r` give the same value to the form `2α(a₀² − a₁²) + 8β a₀a₁ − 4(a₀L₀ + a₁L₁)`, then
`α = β = L₀ = L₁ = 0`. -/
theorem circle_five {ι : Type*} (X : Finset ι) (a0 a1 : ι → ℝ)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, a0 x = a0 y → a1 x = a1 y → x = y) (r κ α β L0 L1 : ℝ)
    (hr : ∀ x ∈ X, a0 x ^ 2 + a1 x ^ 2 = r)
    (hV : ∀ x ∈ X,
      2 * α * (a0 x ^ 2 - a1 x ^ 2) + 8 * β * (a0 x * a1 x) - 4 * (a0 x * L0 + a1 x * L1) = κ)
    (h5 : 5 ≤ X.card) : α = 0 ∧ β = 0 ∧ L0 = 0 ∧ L1 = 0 := by
  classical
  by_contra hne
  let z : ι → ℂ := fun x => ⟨a0 x, a1 x⟩
  have hzinj : Set.InjOn z X := by
    intro x hx y hy hxy
    have h := Complex.ext_iff.1 hxy
    exact hinj x hx y hy h.1 h.2
  have hA : (starRingEnd ℂ) ⟨2 * α, 4 * β⟩ ≠ 0 ∨ -4 * (starRingEnd ℂ) ⟨L0, L1⟩ ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [map_eq_zero] at h1
    have h2' : (starRingEnd ℂ) ⟨L0, L1⟩ = 0 := by
      have := h2
      rcases mul_eq_zero.1 this with h | h
      · norm_num at h
      · exact h
    rw [map_eq_zero] at h2'
    have e1 := Complex.ext_iff.1 h1
    have e2 := Complex.ext_iff.1 h2'
    simp only [Complex.zero_re, Complex.zero_im] at e1 e2
    exact hne ⟨by linarith [e1.1], by linarith [e1.2], e2.1, e2.2⟩
  have hroots : ∀ w ∈ X.image z,
      (starRingEnd ℂ) ⟨2 * α, 4 * β⟩ * w ^ 4 + (-4 * (starRingEnd ℂ) ⟨L0, L1⟩) * w ^ 3 +
        (-2 * (κ : ℂ)) * w ^ 2 + (-4 * ⟨L0, L1⟩ * (r : ℂ)) * w +
        (⟨2 * α, 4 * β⟩ : ℂ) * (r : ℂ) ^ 2 = 0 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    exact circle_identity (a0 x) (a1 x) r κ α β L0 L1 (hr x hx) (hV x hx)
  have hc := card_roots_le_four (X.image z) _ _ _ _ _ hA hroots
  rw [card_image_of_injOn hzinj] at hc
  omega

/-! ### The centroid and the moments of order two, three and four -/

/-- Coordinate `i` of the centroid. -/
noncomputable def centroidCoord (S : Finset Plane) (i : Fin 2) : ℝ := (∑ y ∈ S, y i) / S.card

/-- `S` is isotropic: the inertia tensor with respect to the centroid is a multiple of the identity. -/
def Isotropic (S : Finset Plane) : Prop :=
  ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 - (y 1 - centroidCoord S 1) ^ 2) = 0 ∧
    ∑ y ∈ S, (y 0 - centroidCoord S 0) * (y 1 - centroidCoord S 1) = 0

theorem plane_ext {a b : Plane} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b :=
  PiLp.ext fun i => by fin_cases i; exacts [h0, h1]

theorem sum_centered {S : Finset Plane} (hS : S.Nonempty) (i : Fin 2) :
    ∑ y ∈ S, (y i - centroidCoord S i) = 0 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hS).ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, centroidCoord]
  field_simp
  ring

theorem dist_sq_centered (S : Finset Plane) (x y : Plane) :
    dist x y ^ 2 = ((x 0 - centroidCoord S 0) - (y 0 - centroidCoord S 0)) ^ 2 +
      ((x 1 - centroidCoord S 1) - (y 1 - centroidCoord S 1)) ^ 2 := by
  rw [dist_sq]
  ring

/-- `∑_y |x − y|² = N·|x − g|² + ∑_y |y − g|²`. -/
theorem sum_dist_sq (S : Finset Plane) (hS : S.Nonempty) (x : Plane) :
    ∑ y ∈ S, dist x y ^ 2 = S.card * ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) +
      ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) := by
  have h0 := sum_centered hS 0
  have h1 := sum_centered hS 1
  have e : ∀ y ∈ S, dist x y ^ 2 = ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) -
      2 * (x 0 - centroidCoord S 0) * (y 0 - centroidCoord S 0) - 2 * (x 1 - centroidCoord S 1) * (y 1 - centroidCoord S 1) +
      ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) := by
    intro y _
    rw [dist_sq_centered S x y]
    ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, h0, h1]
  ring

/-- Expansion of `∑_y |x − y|⁴` in terms of the centered moments of `S`. -/
theorem sum_dist_pow_four (S : Finset Plane) (hS : S.Nonempty) (x : Plane) :
    ∑ y ∈ S, dist x y ^ 4 =
      S.card * ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) ^ 2 +
      4 * (x 0 - centroidCoord S 0) ^ 2 * ∑ y ∈ S, (y 0 - centroidCoord S 0) ^ 2 +
      8 * (x 0 - centroidCoord S 0) * (x 1 - centroidCoord S 1) * ∑ y ∈ S, (y 0 - centroidCoord S 0) * (y 1 - centroidCoord S 1) +
      4 * (x 1 - centroidCoord S 1) ^ 2 * ∑ y ∈ S, (y 1 - centroidCoord S 1) ^ 2 +
      ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) ^ 2 +
      2 * ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) *
        ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) -
      4 * (x 0 - centroidCoord S 0) * ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 0 - centroidCoord S 0) -
      4 * (x 1 - centroidCoord S 1) * ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 1 - centroidCoord S 1) := by
  have h0 := sum_centered hS 0
  have h1 := sum_centered hS 1
  have e : ∀ y ∈ S, dist x y ^ 4 =
      ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) ^ 2 +
      4 * (x 0 - centroidCoord S 0) ^ 2 * (y 0 - centroidCoord S 0) ^ 2 +
      8 * (x 0 - centroidCoord S 0) * (x 1 - centroidCoord S 1) * ((y 0 - centroidCoord S 0) * (y 1 - centroidCoord S 1)) +
      4 * (x 1 - centroidCoord S 1) ^ 2 * (y 1 - centroidCoord S 1) ^ 2 +
      ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) ^ 2 -
      4 * ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) * (x 0 - centroidCoord S 0) * (y 0 - centroidCoord S 0) -
      4 * ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) * (x 1 - centroidCoord S 1) * (y 1 - centroidCoord S 1) +
      2 * ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2) *
        ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) -
      4 * (x 0 - centroidCoord S 0) * (((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 0 - centroidCoord S 0)) -
      4 * (x 1 - centroidCoord S 1) * (((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 1 - centroidCoord S 1)) := by
    intro y _
    have : dist x y ^ 4 = (dist x y ^ 2) ^ 2 := by ring
    rw [this, dist_sq_centered S x y]
    ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have k0 : ∑ y ∈ S, y 0 - (S.card : ℝ) * centroidCoord S 0 = 0 := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]; exact h0
  have k1 : ∑ y ∈ S, y 1 - (S.card : ℝ) * centroidCoord S 1 = 0 := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]; exact h1
  rw [k0, k1]
  ring

/-- **Rigidity.** If five distinct points `x` have the same sums `∑_{y∈S} |x−y|²` and
`∑_{y∈S} |x−y|⁴`, then `S` is isotropic and `∑ |y − g|²(y − g) = 0`. -/
theorem five_isotropic (S X : Finset Plane) (hS : S.Nonempty) (c2 c4 : ℝ)
    (h2 : ∀ x ∈ X, ∑ y ∈ S, dist x y ^ 2 = c2) (h4 : ∀ x ∈ X, ∑ y ∈ S, dist x y ^ 4 = c4)
    (h5 : 5 ≤ X.card) :
    Isotropic S ∧
      ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 0 - centroidCoord S 0) = 0 ∧
      ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 1 - centroidCoord S 1) = 0 := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hS
  have e2 := sum_dist_sq S hS
  have e4 := sum_dist_pow_four S hS
  unfold Isotropic
  rw [sum_sub_distrib]
  generalize hI00 : ∑ y ∈ S, (y 0 - centroidCoord S 0) ^ 2 = I00 at e4 ⊢
  generalize hI11 : ∑ y ∈ S, (y 1 - centroidCoord S 1) ^ 2 = I11 at e4 ⊢
  generalize hI01 : ∑ y ∈ S, (y 0 - centroidCoord S 0) * (y 1 - centroidCoord S 1) = I01 at e4 ⊢
  generalize hM2 : ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) = M2 at e2 e4 ⊢
  generalize hM4 : ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) ^ 2 = M4 at e4 ⊢
  generalize hL0 : ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 0 - centroidCoord S 0) = L0
    at e4 ⊢
  generalize hL1 : ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 + (y 1 - centroidCoord S 1) ^ 2) * (y 1 - centroidCoord S 1) = L1
    at e4 ⊢
  set r : ℝ := (c2 - M2) / S.card with hr_def
  have hr : ∀ x ∈ X, (x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2 = r := by
    intro x hx
    have h := e2 x
    rw [h2 x hx] at h
    rw [hr_def, eq_div_iff hn.ne']
    linarith
  have hV : ∀ x ∈ X,
      2 * (I00 - I11) * ((x 0 - centroidCoord S 0) ^ 2 - (x 1 - centroidCoord S 1) ^ 2) +
        8 * I01 * ((x 0 - centroidCoord S 0) * (x 1 - centroidCoord S 1)) -
        4 * ((x 0 - centroidCoord S 0) * L0 + (x 1 - centroidCoord S 1) * L1) =
      c4 - S.card * r ^ 2 - M4 - 2 * r * M2 - 2 * r * (I00 + I11) := by
    intro x hx
    have hE := e4 x
    rw [h4 x hx] at hE
    have hrx := hr x hx
    linear_combination (-1 : ℝ) * hE -
      (2 * (I00 + I11) + S.card * (r + ((x 0 - centroidCoord S 0) ^ 2 + (x 1 - centroidCoord S 1) ^ 2)) + 2 * M2) * hrx
  have hinj : ∀ x ∈ X, ∀ y ∈ X, x 0 - centroidCoord S 0 = y 0 - centroidCoord S 0 → x 1 - centroidCoord S 1 = y 1 - centroidCoord S 1 →
      x = y := fun x _ y _ h0 h1 => plane_ext (by linarith) (by linarith)
  obtain ⟨hα, hβ, hl0, hl1⟩ := circle_five X (fun x => x 0 - centroidCoord S 0) (fun x => x 1 - centroidCoord S 1)
    hinj r _ (I00 - I11) I01 L0 L1 hr hV h5
  exact ⟨⟨by linarith, hβ⟩, hl0, hl1⟩

/-! ### Same profile ⇒ same moments -/

/-- `∑_q f(|p q|) = f 0 + ∑_d δ(p,d)·f d`. -/
theorem sum_by_profile {S : Finset Plane} {p : Plane} (hp : p ∈ S) (f : ℝ → ℝ) :
    ∑ q ∈ S, f (dist p q) = f 0 + ∑ d ∈ distances S, (delta S p d : ℝ) * f d := by
  classical
  have h := sum_distClasses hp fun q => f (dist p q)
  rw [dist_self] at h
  have e1 : ∀ d ∈ distances S, ∑ q ∈ distClass S p d, f (dist p q) = (delta S p d : ℝ) * f d := by
    intro d _
    rw [← sum_distClass_const]
    exact sum_congr rfl fun q hq => by rw [(mem_distClass.1 hq).2.2]
  rw [sum_congr rfl e1] at h
  linarith

/-- **Rigidity for profile classes.** If at least five points of `S` see every distance
the same number of times, then `S` is isotropic. -/
theorem five_profile_isotropic {S X : Finset Plane} (hXS : X ⊆ S) {x₀ : Plane} (hx₀ : x₀ ∈ X)
    (hprof : ∀ x ∈ X, ∀ d ∈ distances S, delta S x d = delta S x₀ d) (h5 : 5 ≤ X.card) :
    Isotropic S := by
  have hS : S.Nonempty := ⟨x₀, hXS hx₀⟩
  have key : ∀ (f : ℝ → ℝ), ∀ x ∈ X, ∑ y ∈ S, f (dist x y) = ∑ y ∈ S, f (dist x₀ y) := by
    intro f x hx
    rw [sum_by_profile (hXS hx), sum_by_profile (hXS hx₀)]
    congr 1
    exact sum_congr rfl fun d hd => by rw [hprof x hx d hd]
  exact (five_isotropic S X hS _ _ (key fun t => t ^ 2) (key fun t => t ^ 4) h5).1

/-- **Five perfect points.** In a configuration with `2D+1` points and `D` distances, five perfect
points force isotropy. -/

theorem five_perfect_isotropic {S : Finset Plane} (hcard : S.card = 2 * numDistances S + 1)
    (h5 : 5 ≤ (S.filter fun p => Perfect S p).card) : Isotropic S := by
  classical
  obtain ⟨x₀, hx₀⟩ : (S.filter fun p => Perfect S p).Nonempty := card_pos.1 (by omega)
  refine five_profile_isotropic (filter_subset _ _) hx₀ (fun x hx d hd => ?_) h5
  have hx := mem_filter.1 hx
  have hx₀' := mem_filter.1 hx₀
  rw [perfect_delta hx.1 hx.2 hcard d hd, perfect_delta hx₀'.1 hx₀'.2 hcard d hd]

/-! ### At most two isotropic deletions -/

/-- The "uncentered" form of the two isotropy conditions. -/
theorem isotropic_uncentered {S : Finset Plane} (hS : S.Nonempty) :
    (S.card : ℝ) * ∑ y ∈ S, ((y 0 - centroidCoord S 0) ^ 2 - (y 1 - centroidCoord S 1) ^ 2) =
        S.card * ∑ y ∈ S, (y 0 ^ 2 - y 1 ^ 2) - ((∑ y ∈ S, y 0) ^ 2 - (∑ y ∈ S, y 1) ^ 2) ∧
      (S.card : ℝ) * ∑ y ∈ S, (y 0 - centroidCoord S 0) * (y 1 - centroidCoord S 1) =
        S.card * ∑ y ∈ S, y 0 * y 1 - (∑ y ∈ S, y 0) * (∑ y ∈ S, y 1) := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hS).ne'
  have e1 : ∀ y ∈ S, (y 0 - centroidCoord S 0) ^ 2 - (y 1 - centroidCoord S 1) ^ 2 =
      (y 0 ^ 2 - y 1 ^ 2) - 2 * centroidCoord S 0 * y 0 + 2 * centroidCoord S 1 * y 1 + (centroidCoord S 0 ^ 2 - centroidCoord S 1 ^ 2) := by
    intro y _; ring
  have e2 : ∀ y ∈ S, (y 0 - centroidCoord S 0) * (y 1 - centroidCoord S 1) =
      y 0 * y 1 - centroidCoord S 1 * y 0 - centroidCoord S 0 * y 1 + centroidCoord S 0 * centroidCoord S 1 := by
    intro y _; ring
  rw [sum_congr rfl e1, sum_congr rfl e2]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  unfold centroidCoord
  constructor <;> field_simp <;> ring

/-- Three roots of a polynomial of degree two: two of them coincide. -/
theorem three_roots {N s K Q1 Q2 Q3 : ℂ} (hN : N ≠ 0) (h1 : N * Q1 ^ 2 - 2 * s * Q1 + K = 0)
    (h2 : N * Q2 ^ 2 - 2 * s * Q2 + K = 0) (h3 : N * Q3 ^ 2 - 2 * s * Q3 + K = 0)
    (h12 : Q1 ≠ Q2) (h13 : Q1 ≠ Q3) : Q2 = Q3 := by
  have e2 : (Q1 - Q2) * (N * (Q1 + Q2) - 2 * s) = 0 := by linear_combination h1 - h2
  have e3 : (Q1 - Q3) * (N * (Q1 + Q3) - 2 * s) = 0 := by linear_combination h1 - h3
  have f2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 h12)
  have f3 := (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 h13)
  have e : N * (Q2 - Q3) = 0 := by linear_combination f2 - f3
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hN)

/-- If `P ∖ {q}` is isotropic, then `Q = q₀ + i q₁` is a root of the polynomial
`N·Q² − 2σQ + σ² − (N−1)·C`, with `σ = ∑ y` and `C = ∑ y²` (in complex numbers), which does not depend on `q`. -/
theorem isotropic_deletion_equation (P : Finset Plane) (hP : 2 ≤ P.card) {q : Plane} (hq : q ∈ P)
    (hiz : Isotropic (P.erase q)) :
    (P.card : ℂ) * (⟨q 0, q 1⟩ : ℂ) ^ 2 -
        2 * (⟨∑ y ∈ P, y 0, ∑ y ∈ P, y 1⟩ : ℂ) * ⟨q 0, q 1⟩ +
      ((⟨∑ y ∈ P, y 0, ∑ y ∈ P, y 1⟩ : ℂ) ^ 2 -
        ((P.card : ℂ) - 1) * ⟨∑ y ∈ P, (y 0 ^ 2 - y 1 ^ 2), 2 * ∑ y ∈ P, y 0 * y 1⟩) = 0 := by
  have hS : (P.erase q).Nonempty := by
    rw [← card_pos, card_erase_of_mem hq]
    omega
  obtain ⟨E1, E2⟩ := isotropic_uncentered hS
  rw [hiz.1, mul_zero] at E1
  rw [hiz.2, mul_zero] at E2
  have hc : ((P.erase q).card : ℝ) = P.card - 1 := by
    rw [card_erase_of_mem hq, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc, sum_erase_eq_sub hq, sum_erase_eq_sub hq, sum_erase_eq_sub hq] at E1
  rw [hc, sum_erase_eq_sub hq, sum_erase_eq_sub hq, sum_erase_eq_sub hq] at E2
  generalize ∑ y ∈ P, (y 0 ^ 2 - y 1 ^ 2) = A at E1 ⊢
  generalize ∑ y ∈ P, y 0 * y 1 = B at E2 ⊢
  generalize ∑ y ∈ P, y 0 = s0 at E1 E2 ⊢
  generalize ∑ y ∈ P, y 1 = s1 at E1 E2 ⊢
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.sub_im,
      Complex.zero_re]
    norm_num
    linear_combination E1
  · simp only [pow_two, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.sub_im,
      Complex.zero_im]
    norm_num
    linear_combination 2 * E2

/-- **At most two isotropic deletions.** For every finite set `P` in the plane, at most two
of the sets `P ∖ {q}` are isotropic. -/
theorem at_most_two_isotropic (P : Finset Plane) :
    (P.filter fun q => Isotropic (P.erase q)).card ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 hcon
  rw [mem_filter] at ha hb hc
  have hP : 2 ≤ P.card := one_lt_card.2 ⟨a, ha.1, b, hb.1, hab⟩
  have hN : (P.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ea := isotropic_deletion_equation P hP ha.1 ha.2
  have eb := isotropic_deletion_equation P hP hb.1 hb.2
  have ec := isotropic_deletion_equation P hP hc.1 hc.2
  have hne : ∀ u v : Plane, u ≠ v → (⟨u 0, u 1⟩ : ℂ) ≠ ⟨v 0, v 1⟩ := by
    intro u v huv h
    have h' := Complex.ext_iff.1 h
    exact huv (plane_ext h'.1 h'.2)
  have e := three_roots hN ea eb ec (hne a b hab) (hne a c hac)
  have e' := Complex.ext_iff.1 e
  exact hbc (plane_ext e'.1 e'.2)

/-- **Deletions with at least five perfect points.** For every finite set `P`, at most
two deletions `P ∖ {q}` are configurations with `2D+1` points and `D` distances that have at least five
perfect points. -/

theorem deletions_five_perfect (P : Finset Plane) :
    (P.filter fun q => (P.erase q).card = 2 * numDistances (P.erase q) + 1 ∧
      5 ≤ ((P.erase q).filter fun p => Perfect (P.erase q) p).card).card ≤ 2 := by
  classical
  refine le_trans (card_le_card fun q hq => ?_) (at_most_two_isotropic P)
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, five_perfect_isotropic hq.2.1 hq.2.2⟩

/-- More generally: at most two deletions `P ∖ {q}` have five points with the same profile. -/
theorem deletions_five_profile (P : Finset Plane) :
    (P.filter fun q => ∃ X ⊆ P.erase q, 5 ≤ X.card ∧ ∃ x₀ ∈ X, ∀ x ∈ X,
      ∀ d ∈ distances (P.erase q), delta (P.erase q) x d = delta (P.erase q) x₀ d).card ≤ 2 := by
  classical
  refine le_trans (card_le_card fun q hq => ?_) (at_most_two_isotropic P)
  rw [mem_filter] at hq ⊢
  obtain ⟨X, hXS, h5, x₀, hx₀, hprof⟩ := hq.2
  exact ⟨hq.1, five_profile_isotropic hXS hx₀ hprof h5⟩

/-! ### Three hypotheses sufficient for question (i) -/

/-- The isotropy hypothesis (NOT proved): every configuration with `2D+1 ≥ 3` points, `D` distances
and no three collinear points is isotropic. Regular polygons satisfy it. -/
def IsotropyHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 3 ≤ S.card → S.card = 2 * numDistances S + 1 → Isotropic S

/-- The hypothesis of five equal profiles (NOT proved): every configuration with `2D+1 ≥ 5`
points, `D` distances and no three collinear points has five points with the same profile. -/
def FiveProfileHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 5 ≤ S.card → S.card = 2 * numDistances S + 1 →
    ∃ X ⊆ S, 5 ≤ X.card ∧ ∃ x₀ ∈ X, ∀ x ∈ X, ∀ d ∈ distances S, delta S x d = delta S x₀ d

/-- The hypothesis of five perfect points (NOT proved). -/

def FivePerfectHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 5 ≤ S.card → S.card = 2 * numDistances S + 1 →
    5 ≤ (S.filter fun p => Perfect S p).card

/-- A counterexample with the minimum number of points: `n = 2D + 2`, every deletion has `2D+1` points and
`D` distances and has no three collinear points; moreover `n ≥ 6`. -/
theorem minimal_counterexample_deletions (hcon : ¬ Question1) :
    ∃ P : Finset Plane, 6 ≤ P.card ∧ ∀ q ∈ P, NoThreeCollinear (P.erase q) ∧
      (P.erase q).card = 2 * numDistances (P.erase q) + 1 := by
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
  have hsmall : 6 ≤ P.card := by
    by_contra h6
    have := small_cases P hP (by omega)
    omega
  refine ⟨P, hsmall, fun q hq => ⟨hsubc _ (erase_subset _ _), ?_⟩⟩
  have h1 : (P.erase q).card + 1 = P.card := card_erase_add_one hq
  have h2 := hmin (P.erase q) (by omega) (hsubc _ (erase_subset _ _))
  have h3 : numDistances (P.erase q) ≤ numDistances P :=
    card_le_card (distances_mono (erase_subset _ _))
  omega

/-- **Reduction.** The isotropy hypothesis implies question (i). -/
theorem isotropy_implies_question1 (H : IsotropyHypothesis) : Question1 := by
  classical
  by_contra hcon
  obtain ⟨P, h6, hdel⟩ := minimal_counterexample_deletions hcon
  have hall : P.filter (fun q => Isotropic (P.erase q)) = P := by
    refine filter_true_of_mem fun q hq => ?_
    obtain ⟨hc, hcard⟩ := hdel q hq
    have h1 : (P.erase q).card + 1 = P.card := card_erase_add_one hq
    exact H _ hc (by omega) hcard
  have := at_most_two_isotropic P
  rw [hall] at this
  omega

/-- **Reduction.** The hypothesis of five equal profiles implies question (i). -/
theorem five_profile_implies_question1 (H : FiveProfileHypothesis) : Question1 := by
  classical
  by_contra hcon
  obtain ⟨P, h6, hdel⟩ := minimal_counterexample_deletions hcon
  have hall : P.filter (fun q => Isotropic (P.erase q)) = P := by
    refine filter_true_of_mem fun q hq => ?_
    obtain ⟨hc, hcard⟩ := hdel q hq
    have h1 : (P.erase q).card + 1 = P.card := card_erase_add_one hq
    obtain ⟨X, hXS, h5, x₀, hx₀, hprof⟩ := H _ hc (by omega) hcard
    exact five_profile_isotropic hXS hx₀ hprof h5
  have := at_most_two_isotropic P
  rw [hall] at this
  omega

/-- **Reduction.** The hypothesis of five perfect points implies question (i), without diameters. -/
theorem five_perfect_implies_question1 (H : FivePerfectHypothesis) : Question1 := by
  classical
  refine five_profile_implies_question1 fun S hS h5 hcard => ?_
  obtain ⟨x₀, hx₀⟩ : (S.filter fun p => Perfect S p).Nonempty :=
    card_pos.1 (by have := H S hS h5 hcard; omega)
  refine ⟨S.filter fun p => Perfect S p, filter_subset _ _, H S hS h5 hcard, x₀, hx₀,
    fun x hx d hd => ?_⟩
  have hx' := mem_filter.1 hx
  have hx₀' := mem_filter.1 hx₀
  rw [perfect_delta hx'.1 hx'.2 hcard d hd, perfect_delta hx₀'.1 hx₀'.2 hcard d hd]

end Erdos1082
