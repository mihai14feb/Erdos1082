import Erdos1082.Deletions
import Erdos1082.Moments

/-!
# Perfect points lie on a circle centered at the center of mass

Let `S` have `2D+1` points and `D` distances. A perfect point sees each distance exactly twice
(`perfect_delta`), so the sum of the squared distances from it is the same for all perfect
points. Since this sum is `N·‖p − g‖² + const` (`sum_sq_dist_centroid`), all perfect points
are at the same distance from the center of mass `g` (`perfect_concyclic`).
-/

open Finset

namespace Erdos1082

/-- In a configuration with `2D+1` points and `D` distances, a perfect point sees each distance
exactly twice. -/
theorem perfect_delta {S : Finset Plane} {p : Plane} (hp : p ∈ S) (hperf : Perfect S p)
    (hcard : S.card = 2 * numDistances S + 1) : ∀ d ∈ distances S, delta S p d = 2 := by
  classical
  have hle : ∀ d ∈ distances S, delta S p d ≤ 2 := by
    intro d _
    by_contra hgt
    rw [not_le, ← card_distClass] at hgt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 hgt
    have ha' := mem_distClass.1 ha
    have hb' := mem_distClass.1 hb
    have hc' := mem_distClass.1 hc
    rcases hperf a ha'.2.1 b hb'.2.1 c hc'.2.1 ha'.1 hb'.1 hc'.1 (by rw [ha'.2.2, hb'.2.2])
      (by rw [ha'.2.2, hc'.2.2]) with h | h | h
    · exact hab h
    · exact hac h
    · exact hbc h
  have hsum : ∑ d ∈ distances S, delta S p d = 2 * numDistances S := by
    have h := sum_distClasses hp fun _ => (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_distClass] at h
    have hc : (S.card : ℝ) = 2 * (numDistances S : ℝ) + 1 := by exact_mod_cast hcard
    have h' : ((∑ d ∈ distances S, delta S p d : ℕ) : ℝ) = ((2 * numDistances S : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  intro d hd
  by_contra hne
  have hlt : delta S p d < 2 := lt_of_le_of_ne (hle d hd) hne
  have hs : ∑ d ∈ distances S, delta S p d < ∑ _d ∈ distances S, 2 := sum_lt_sum hle ⟨d, hd, hlt⟩
  rw [sum_const, smul_eq_mul, hsum] at hs
  unfold numDistances at hs
  omega

/-- If from `p` each distance is seen exactly twice, then for any function `f`
the sum of the values `f (dist p q)` is `f 0 + 2·∑_d f d`. -/
theorem sum_profile_perfect {S : Finset Plane} {p : Plane} (hp : p ∈ S)
    (h2 : ∀ d ∈ distances S, delta S p d = 2) (f : ℝ → ℝ) :
    ∑ q ∈ S, f (dist p q) = f 0 + 2 * ∑ d ∈ distances S, f d := by
  classical
  have h := sum_distClasses hp fun q => f (dist p q)
  rw [dist_self] at h
  have e1 : ∀ d ∈ distances S, ∑ q ∈ distClass S p d, f (dist p q) = 2 * f d := by
    intro d hd
    have e : ∑ q ∈ distClass S p d, f (dist p q) = ∑ _q ∈ distClass S p d, f d :=
      sum_congr rfl fun q hq => by rw [(mem_distClass.1 hq).2.2]
    rw [e, sum_distClass_const, h2 d hd]
    norm_num
  rw [sum_congr rfl e1, ← mul_sum] at h
  linarith

/-- A point that sees each distance exactly twice lies on the circle centered at the center of mass
`g`, with `N·‖p − g‖² = 2·∑ d² − ∑ ‖q − g‖²`. The right-hand side does not depend on `p`. -/
theorem perfect_on_circle {S : Finset Plane} {p : Plane} (hp : p ∈ S)
    (h2 : ∀ d ∈ distances S, delta S p d = 2) :
    S.card * dist p ((S.card : ℝ)⁻¹ • ∑ q ∈ S, q) ^ 2 =
      2 * ∑ d ∈ distances S, d ^ 2 - ∑ q ∈ S, ‖q - (S.card : ℝ)⁻¹ • ∑ q ∈ S, q‖ ^ 2 := by
  have h1 := sum_profile_perfect hp h2 fun x => x ^ 2
  have h4 := sum_sq_dist_centroid S (card_pos.2 ⟨p, hp⟩) p
  rw [zero_pow two_ne_zero, zero_add] at h1
  linarith

/-- In a configuration with `2D+1` points and `D` distances, all perfect points are at the same
distance from the center of mass. -/
theorem perfect_concyclic {S : Finset Plane} (hcard : S.card = 2 * numDistances S + 1)
    {p p' : Plane} (hp : p ∈ S) (hp' : p' ∈ S) (hperf : Perfect S p) (hperf' : Perfect S p') :
    dist p ((S.card : ℝ)⁻¹ • ∑ q ∈ S, q) = dist p' ((S.card : ℝ)⁻¹ • ∑ q ∈ S, q) := by
  have h := perfect_on_circle hp (perfect_delta hp hperf hcard)
  have h' := perfect_on_circle hp' (perfect_delta hp' hperf' hcard)
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 ⟨p, hp⟩
  have hsq : dist p ((S.card : ℝ)⁻¹ • ∑ q ∈ S, q) ^ 2 =
      dist p' ((S.card : ℝ)⁻¹ • ∑ q ∈ S, q) ^ 2 := mul_left_cancel₀ hn.ne' (h.trans h'.symm)
  have h3 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h3

end Erdos1082
