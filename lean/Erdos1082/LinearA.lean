import Erdos1082.Identity

/-!
# Linear bound above `n/3`, part A: identities for a normalized set

Method: Y. Zhou (Puniru), “Explicit bounds”, Theorem 1 (the variant here: fixed AM-GM constants, without Altman and
without diameters). The set `Q` is brought to have its centroid at the origin and mean of squared norms 1.
`r p = ‖x p‖² - 1`, `lam d = d²/σ - 2`, `a(p,d) = delta Q p d`.
-/

open Finset

namespace Erdos1082

/-- The points of `Q` at distance `d` from `p`. -/
noncomputable def distClass (Q : Finset Plane) (p : Plane) (d : ℝ) : Finset Plane := by
  classical
  exact (Q.erase p).filter fun q => dist p q = d

theorem card_distClass (Q : Finset Plane) (p : Plane) (d : ℝ) : (distClass Q p d).card = delta Q p d := rfl

theorem mem_distClass {Q : Finset Plane} {p q : Plane} {d : ℝ} :
    q ∈ distClass Q p d ↔ q ≠ p ∧ q ∈ Q ∧ dist p q = d := by
  classical
  unfold distClass
  rw [mem_filter, mem_erase, and_assoc]

theorem sum_distClasses {Q : Finset Plane} {p : Plane} (hp : p ∈ Q) (F : Plane → ℝ) :
    ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, F q = ∑ q ∈ Q, F q - F p := by
  classical
  unfold distClass
  rw [sum_fiberwise_of_maps_to (fun q hq => dist_mem hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm),
    ← add_sum_erase Q F hp]
  ring

theorem sum_distClass_const (Q : Finset Plane) (p : Plane) (d c : ℝ) :
    ∑ _q ∈ distClass Q p d, c = delta Q p d * c := by
  rw [sum_const, card_distClass, nsmul_eq_mul]

theorem sum_distClass_swap (Q : Finset Plane) (d : ℝ) (F : Plane → Plane → ℝ) :
    ∑ p ∈ Q, ∑ q ∈ distClass Q p d, F p q = ∑ p ∈ Q, ∑ q ∈ distClass Q p d, F q p := by
  refine sum_comm' fun p q => ?_
  rw [mem_distClass, mem_distClass, dist_comm]
  exact ⟨fun h => ⟨⟨h.2.1.symm, h.1, h.2.2.2⟩, h.2.2.1⟩, fun h => ⟨h.1.2.1, h.1.1.symm, h.2, h.1.2.2⟩⟩

/-- `Q` normalized: centroid 0, mean of squared norms 1. -/
structure Normalized (Q : Finset Plane) (x : Plane → Plane) (lam : ℝ → ℝ) : Prop where
  sum_x : ∑ p ∈ Q, x p = 0
  sum_sq : ∑ p ∈ Q, ‖x p‖ ^ 2 = Q.card
  dist_sq : ∀ p ∈ Q, ∀ q ∈ Q, ‖x p - x q‖ ^ 2 = lam (dist p q) + 2

/-- The radial deviation. -/
noncomputable def radialDev (x : Plane → Plane) (p : Plane) : ℝ := ‖x p‖ ^ 2 - 1

/-- The inner product. -/
noncomputable def scalarProd (x : Plane → Plane) (p q : Plane) : ℝ := inner ℝ (x p) (x q)

/-- The mean degree of the distance `d`. -/
noncomputable def meanDeg (Q : Finset Plane) (d : ℝ) : ℝ := (∑ p ∈ Q, (delta Q p d : ℝ)) / Q.card

namespace Normalized
variable {Q : Finset Plane} {x : Plane → Plane} {lam : ℝ → ℝ} (h : Normalized Q x lam)
include h

theorem sum_radialDev : ∑ p ∈ Q, radialDev x p = 0 := by
  unfold radialDev
  rw [sum_sub_distrib, h.sum_sq, sum_const, nsmul_eq_mul]; ring

omit h in
theorem scalarProd_comm (p q : Plane) : scalarProd x p q = scalarProd x q p := real_inner_comm _ _

omit h in
theorem scalarProd_self (p : Plane) : scalarProd x p p = radialDev x p + 1 := by
  unfold scalarProd radialDev; rw [real_inner_self_eq_norm_sq]; ring

theorem sum_scalarProd (p : Plane) : ∑ q ∈ Q, scalarProd x p q = 0 := by
  unfold scalarProd; rw [← inner_sum, h.sum_x, inner_zero_right]

theorem sum_scalarProd' (q : Plane) : ∑ p ∈ Q, scalarProd x p q = 0 := by
  rw [← h.sum_scalarProd q]; exact sum_congr rfl fun p _ => scalarProd_comm p q

theorem lam_eq {p q : Plane} (hp : p ∈ Q) (hq : q ∈ Q) :
    lam (dist p q) = radialDev x p + radialDev x q - 2 * scalarProd x p q := by
  have e := h.dist_sq p hp q hq
  rw [norm_sub_sq_real] at e
  unfold radialDev scalarProd; linarith

/-- The row sum: `∑_d a(p,d) λ_d = n r_p + 2`. -/
theorem sum_lam {p : Plane} (hp : p ∈ Q) :
    ∑ d ∈ distances Q, (delta Q p d : ℝ) * lam d = Q.card * radialDev x p + 2 := by
  have e1 : ∑ d ∈ distances Q, (delta Q p d : ℝ) * lam d =
      ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, (radialDev x p + radialDev x q - 2 * scalarProd x p q) := by
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_distClass_const]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨-, hq, hd⟩ := mem_distClass.1 hq
    rw [← h.lam_eq hp hq, hd]
  rw [e1, sum_distClasses hp, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.sum_scalarProd, h.sum_radialDev, sum_const,
    nsmul_eq_mul, scalarProd_self]
  ring

/-- The second moment: `∑_p ∑_d a(p,d) λ_d² = 2n∑r² + 4∑⟨x,y⟩² - 4n`. -/
theorem sum_lam_sq :
    ∑ p ∈ Q, ∑ d ∈ distances Q, (delta Q p d : ℝ) * lam d ^ 2 =
      2 * Q.card * ∑ p ∈ Q, radialDev x p ^ 2 + 4 * ∑ p ∈ Q, ∑ q ∈ Q, scalarProd x p q ^ 2 - 4 * Q.card := by
  have e1 : ∀ p ∈ Q, ∑ d ∈ distances Q, (delta Q p d : ℝ) * lam d ^ 2 =
      Q.card * radialDev x p ^ 2 + ∑ q ∈ Q, radialDev x q ^ 2 + 4 * ∑ q ∈ Q, scalarProd x p q ^ 2
        - 4 * ∑ q ∈ Q, radialDev x q * scalarProd x p q - 4 := by
    intro p hp
    have e2 : ∑ d ∈ distances Q, (delta Q p d : ℝ) * lam d ^ 2 =
        ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, (radialDev x p + radialDev x q - 2 * scalarProd x p q) ^ 2 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_distClass_const]
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨-, hq, hd⟩ := mem_distClass.1 hq
      rw [← h.lam_eq hp hq, hd]
    have e3 : ∀ q ∈ Q, (radialDev x p + radialDev x q - 2 * scalarProd x p q) ^ 2 =
        radialDev x p ^ 2 + radialDev x q ^ 2 + 4 * scalarProd x p q ^ 2 - 4 * (radialDev x q * scalarProd x p q)
          + 2 * radialDev x p * radialDev x q - 4 * radialDev x p * scalarProd x p q := fun q _ => by ring
    rw [e2, sum_distClasses hp, sum_congr rfl e3, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, h.sum_scalarProd, h.sum_radialDev,
      sum_const, nsmul_eq_mul, scalarProd_self]
    ring
  rw [sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, sum_comm (f := fun p q => radialDev x q * scalarProd x p q)]
  have e4 : ∑ q ∈ Q, ∑ p ∈ Q, radialDev x q * scalarProd x p q = 0 :=
    sum_eq_zero fun q _ => by rw [← mul_sum, h.sum_scalarProd', mul_zero]
  rw [e4, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- In the plane, `∑⟨x,y⟩² ≥ n²/2`. -/
theorem sum_scalarProd_sq : (Q.card : ℝ) ^ 2 ≤ 2 * ∑ p ∈ Q, ∑ q ∈ Q, scalarProd x p q ^ 2 := by
  set A := ∑ p ∈ Q, x p 0 ^ 2 with hA
  set B := ∑ p ∈ Q, x p 1 ^ 2 with hB
  set C := ∑ p ∈ Q, x p 0 * x p 1 with hC
  have e1 : A + B = Q.card := by
    rw [← h.sum_sq, hA, hB, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have e2 : ∑ p ∈ Q, ∑ q ∈ Q, scalarProd x p q ^ 2 = A ^ 2 + B ^ 2 + 2 * C ^ 2 := by
    have e3 : ∀ p ∈ Q, ∑ q ∈ Q, scalarProd x p q ^ 2 =
        x p 0 ^ 2 * A + x p 1 ^ 2 * B + 2 * (x p 0 * x p 1) * C := by
      intro p _
      rw [hA, hB, hC, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      have : scalarProd x p q = x p 0 * x q 0 + x p 1 * x q 1 := by
        unfold scalarProd
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [mul_comm]
      rw [this]; ring
    rw [sum_congr rfl e3, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum]
    ring
  rw [e2, ← e1]
  nlinarith [sq_nonneg (A - B), sq_nonneg C]

end Normalized

/-! ### The column deviation -/

theorem sum_meanDeg (Q : Finset Plane) (hQ : 0 < Q.card) :
    ∑ d ∈ distances Q, meanDeg Q d = (Q.card : ℝ) - 1 := by
  have hn : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold meanDeg
  rw [← sum_div, sum_comm, sum_congr rfl fun p hp => sum_delta Q p hp, sum_const, nsmul_eq_mul]
  field_simp

theorem card_mul_meanDeg (Q : Finset Plane) (hQ : 0 < Q.card) (d : ℝ) :
    ∑ p ∈ Q, (delta Q p d : ℝ) = Q.card * meanDeg Q d := by
  have hn : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold meanDeg; field_simp

/-- Decomposition of the deviation from 3 into the variation along columns and the deviation of the means. -/
theorem deviation_split (Q : Finset Plane) (hQ : 0 < Q.card) :
    deviation Q 3 = ∑ p ∈ Q, ∑ d ∈ distances Q, ((delta Q p d : ℝ) - meanDeg Q d) ^ 2
      + Q.card * ∑ d ∈ distances Q, (meanDeg Q d - 3) ^ 2 := by
  unfold deviation
  rw [sum_comm, sum_comm (f := fun p d => ((delta Q p d : ℝ) - meanDeg Q d) ^ 2), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have e : ∀ p ∈ Q, ((delta Q p d : ℝ) - 3) ^ 2 = ((delta Q p d : ℝ) - meanDeg Q d) ^ 2
      + 2 * (meanDeg Q d - 3) * (delta Q p d : ℝ) + ((meanDeg Q d - 3) ^ 2 - 2 * (meanDeg Q d - 3) * meanDeg Q d) :=
    fun p _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, card_mul_meanDeg Q hQ, sum_const,
    nsmul_eq_mul]
  ring

namespace Normalized
variable {Q : Finset Plane} {x : Plane → Plane} {lam : ℝ → ℝ} (h : Normalized Q x lam)
include h

theorem sum_meanDeg_lam (hQ : 0 < Q.card) : ∑ d ∈ distances Q, meanDeg Q d * lam d = 2 := by
  have hn : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : (Q.card : ℝ) * ∑ d ∈ distances Q, meanDeg Q d * lam d = Q.card * 2 := by
    calc (Q.card : ℝ) * ∑ d ∈ distances Q, meanDeg Q d * lam d
        = ∑ d ∈ distances Q, ∑ p ∈ Q, (delta Q p d : ℝ) * lam d := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [← sum_mul, card_mul_meanDeg Q hQ]; ring
      _ = ∑ p ∈ Q, ((Q.card : ℝ) * radialDev x p + 2) := by
          rw [sum_comm]; exact sum_congr rfl fun p hp => h.sum_lam hp
      _ = Q.card * 2 := by
          rw [sum_add_distrib, ← mul_sum, h.sum_radialDev, sum_const, nsmul_eq_mul]; ring
  exact mul_left_cancel₀ hn e

/-- `n² ∑ r² ≤ H₀ Λ₀`. -/
theorem radialDev_le (hQ : 0 < Q.card) : (Q.card : ℝ) ^ 2 * ∑ p ∈ Q, radialDev x p ^ 2 ≤
    (∑ p ∈ Q, ∑ d ∈ distances Q, ((delta Q p d : ℝ) - meanDeg Q d) ^ 2) * ∑ d ∈ distances Q, lam d ^ 2 := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have e : (Q.card : ℝ) * radialDev x p = ∑ d ∈ distances Q, ((delta Q p d : ℝ) - meanDeg Q d) * lam d := by
    simp only [sub_mul, sum_sub_distrib]
    rw [h.sum_lam hp, h.sum_meanDeg_lam hQ]; ring
  rw [← mul_pow, e]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- `∑ B₀² ≤ H₀ ∑ r²`, where `B₀(d) = ∑_p a(p,d) r_p`. -/
theorem sum_B_sq_le : ∑ d ∈ distances Q, (∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p) ^ 2 ≤
    (∑ p ∈ Q, ∑ d ∈ distances Q, ((delta Q p d : ℝ) - meanDeg Q d) ^ 2) * ∑ p ∈ Q, radialDev x p ^ 2 := by
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun d _ => ?_
  have e : ∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p = ∑ p ∈ Q, ((delta Q p d : ℝ) - meanDeg Q d) * radialDev x p := by
    simp only [sub_mul, sum_sub_distrib]
    rw [← mul_sum, h.sum_radialDev]; ring
  rw [e]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end Normalized
end Erdos1082
