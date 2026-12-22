import Erdos1082.Isosceles
import Erdos1082.LinearD

/-!
# Constraints on a counterexample

* `counterexample_excess`: a counterexample has `2T ≥ n(n-1) + 2n + ∑(δ-2)²`.
* `regular_concyclic`: if each distance occurs the same number of times from every point, all
  points are on a circle centered at the center of gravity.
* `regular_not_counterexample`, `counterexample_irregular`: hence a counterexample has a distance that occurs
  a different number of times from two points.
* The quantitative version, `n²·∑r² ≤ ∑(δ-m)² · ∑λ²`, is `Normalized.radialDev_le`.
-/

open Finset

namespace Erdos1082

theorem counterexample_excess (A : Finset Plane) (h : numDistances A < A.card / 2) :
    (A.card : ℝ) * ((A.card : ℝ) - 1) + 2 * A.card + deviation A 2 ≤ isoDouble A := by
  have h1 : 2 * numDistances A + 2 ≤ A.card := by omega
  have h2 : 2 * (numDistances A : ℝ) + 2 ≤ A.card := by exact_mod_cast h1
  have h3 := deviation_identity A 2
  have h4 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  nlinarith

/-- On ordered pairs: the pairs with two witnesses exceed those without witnesses by at least `2n`. -/
theorem counterexample_witnesses (A : Finset Plane) (hA : NoThreeCollinear A)
    (h : numDistances A < A.card / 2) : by
    classical exact ((A.offDiag.filter fun q => witnessCount A q.1 q.2 = 0).card + 2 * A.card : ℝ) ≤
      (A.offDiag.filter fun q => witnessCount A q.1 q.2 = 2).card := by
  classical
  have h1 := counterexample_excess A h
  have h2 := excess_eq A hA
  have h3 := deviation_nonneg A 2
  linarith

theorem regular_concyclic (A : Finset Plane)
    (hreg : ∀ p ∈ A, ∀ q ∈ A, ∀ d ∈ distances A, delta A p d = delta A q d) :
    ∃ o : Plane, ∃ r : ℝ, ∀ p ∈ A, dist p o = r := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, 0, by simp⟩
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 ⟨a, ha⟩
  set g : Plane := (A.card : ℝ)⁻¹ • ∑ p ∈ A, p with hg
  have hsum : ∑ q ∈ A, (q - g) = 0 := by
    rw [sum_sub_distrib, sum_const, hg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul, sub_self]
  have key : ∀ p ∈ A, ∑ d ∈ distances A, (delta A p d : ℝ) * d ^ 2 =
      A.card * dist p g ^ 2 + ∑ q ∈ A, ‖q - g‖ ^ 2 := by
    intro p hp
    have e1 : ∑ d ∈ distances A, (delta A p d : ℝ) * d ^ 2 =
        ∑ d ∈ distances A, ∑ q ∈ distClass A p d, dist p q ^ 2 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_distClass_const]
      exact sum_congr rfl fun q hq => by rw [(mem_distClass.1 hq).2.2]
    have e2 : ∀ q ∈ A, dist p q ^ 2 =
        ‖p - g‖ ^ 2 - 2 * inner ℝ (p - g) (q - g) + ‖q - g‖ ^ 2 := by
      intro q _
      rw [dist_eq_norm, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
    rw [e1, sum_distClasses hp, dist_self, sum_congr rfl e2, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← inner_sum, hsum, inner_zero_right, sum_const, nsmul_eq_mul, dist_eq_norm]
    ring
  refine ⟨g, dist a g, fun p hp => ?_⟩
  have h1 : (A.card : ℝ) * dist p g ^ 2 = A.card * dist a g ^ 2 := by
    have h2 := key p hp
    have h3 := key a ha
    have h4 : ∑ d ∈ distances A, (delta A p d : ℝ) * d ^ 2 =
        ∑ d ∈ distances A, (delta A a d : ℝ) * d ^ 2 :=
      sum_congr rfl fun d hd => by rw [hreg p hp a ha d hd]
    linarith
  have h5 := mul_left_cancel₀ hn.ne' h1
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h5

theorem regular_not_counterexample (A : Finset Plane)
    (hreg : ∀ p ∈ A, ∀ q ∈ A, ∀ d ∈ distances A, delta A p d = delta A q d) :
    A.card / 2 ≤ numDistances A := by
  obtain ⟨o, r, h⟩ := regular_concyclic A hreg
  exact concyclic_bound A o r h

theorem counterexample_irregular (A : Finset Plane) (h : numDistances A < A.card / 2) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ d ∈ distances A, delta A p d ≠ delta A q d := by
  by_contra hc
  push Not at hc
  exact absurd (regular_not_counterexample A hc) (not_le.2 h)

end Erdos1082
