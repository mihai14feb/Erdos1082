import Erdos1082.LinearA

/-!
# Linear bound above `n/3`, part B: the energy of sums on layers
-/

open Finset

namespace Erdos1082

/-- The number of witnesses of the pair `(q,r)`: points of `Q`, different from both, equidistant from them. -/
noncomputable def witnessCount (Q : Finset Plane) (q r : Plane) : ℕ := by
  classical
  exact (Q.filter fun p => q ≠ p ∧ r ≠ p ∧ dist p q = dist p r).card

theorem witnessCount_le_two {Q : Finset Plane} (h : NoThreeCollinear Q) {q r : Plane} (hqr : q ≠ r) :
    witnessCount Q q r ≤ 2 := by
  classical
  unfold witnessCount
  by_contra hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hc)
  simp only [mem_filter] at ha hb hc'
  exact h a ha.1 b hb.1 c hc'.1 hab hac hbc
    (collinear_on_perpBisectors hqr ha.2.2.2 hb.2.2.2 hc'.2.2.2)

theorem witnessCount_self {Q : Finset Plane} {q : Plane} (hq : q ∈ Q) : (witnessCount Q q q : ℝ) = Q.card - 1 := by
  classical
  have e : (Q.filter fun p => q ≠ p ∧ q ≠ p ∧ dist p q = dist p q) = Q.erase q := by
    ext p
    rw [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.1.symm, h.1⟩, fun h => ⟨h.2, h.1.symm, h.1.symm, rfl⟩⟩
  have h2 : (Q.erase q).card + 1 = Q.card := card_erase_add_one hq
  have h3 : ((Q.erase q).card : ℝ) + 1 = Q.card := by exact_mod_cast h2
  unfold witnessCount
  rw [e]; linarith

/-- Change of summation order: pairs in the same layer ↔ witnesses. -/
theorem sum_witnesses (Q : Finset Plane) (F : Plane → Plane → ℝ) :
    ∑ p ∈ Q, ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, ∑ r ∈ distClass Q p d, F q r =
      ∑ q ∈ Q, ∑ r ∈ Q, (witnessCount Q q r : ℝ) * F q r := by
  classical
  have e1 : ∀ p ∈ Q, ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, ∑ r ∈ distClass Q p d, F q r =
      ∑ q ∈ Q, ∑ r ∈ Q, if q ≠ p ∧ r ≠ p ∧ dist p q = dist p r then F q r else 0 := by
    intro p hp
    have e2 : ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, ∑ r ∈ distClass Q p d, F q r =
        ∑ d ∈ distances Q, ∑ q ∈ distClass Q p d, ∑ r ∈ distClass Q p (dist p q), F q r := by
      refine sum_congr rfl fun d _ => sum_congr rfl fun q hq => ?_
      rw [(mem_distClass.1 hq).2.2]
    have e3 : ∑ r ∈ distClass Q p (dist p p), F p r = 0 := by
      refine sum_eq_zero fun r hr => ?_
      obtain ⟨h1, -, h3⟩ := mem_distClass.1 hr
      rw [dist_self] at h3
      exact absurd (dist_eq_zero.1 h3).symm h1
    rw [e2, sum_distClasses hp (fun q => ∑ r ∈ distClass Q p (dist p q), F q r), e3, sub_zero]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    rw [mem_distClass, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, ?_, h1, h3.symm⟩
      rintro rfl
      rw [dist_self] at h3
      exact h1 (dist_eq_zero.1 h3).symm
    · rintro ⟨h2, -, h1, h3⟩
      exact ⟨h1, h2, h3.symm⟩
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-- The total deficit of witnesses from 2 per ordered pair. -/
noncomputable def deficit (Q : Finset Plane) : ℝ := by
  classical
  exact ∑ q ∈ Q, ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ))

theorem sum_erase_const {Q : Finset Plane} (c : ℝ) :
    (by classical exact ∑ q ∈ Q, ∑ _r ∈ Q.erase q, c) = Q.card * ((Q.card : ℝ) - 1) * c := by
  classical
  have : ∀ q ∈ Q, ∑ _r ∈ Q.erase q, c = ((Q.card : ℝ) - 1) * c := by
    intro q hq
    have h2 : (Q.erase q).card + 1 = Q.card := card_erase_add_one hq
    have h3 : ((Q.erase q).card : ℝ) + 1 = Q.card := by exact_mod_cast h2
    rw [sum_const, nsmul_eq_mul, ← h3]; ring
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring

/-- The budget: `∑(a-3)² + deficit = 9nk - 3n(n-1)`. -/
theorem budget_identity (Q : Finset Plane) :
    deviation Q 3 + deficit Q = 9 * (Q.card * numDistances Q) - 3 * (Q.card * ((Q.card : ℝ) - 1)) := by
  classical
  have h1 := sum_witnesses Q fun _ _ => 1
  have h2 : ∑ p ∈ Q, ∑ d ∈ distances Q, ∑ _q ∈ distClass Q p d, ∑ _r ∈ distClass Q p d, (1 : ℝ) =
      isoDouble Q + Q.card * ((Q.card : ℝ) - 1) := by
    have : ∀ p ∈ Q, ∑ d ∈ distances Q, ∑ _q ∈ distClass Q p d, ∑ _r ∈ distClass Q p d, (1 : ℝ) =
        ∑ d ∈ distances Q, (delta Q p d : ℝ) * ((delta Q p d : ℝ) - 1) + ((Q.card : ℝ) - 1) := by
      intro p hp
      rw [← sum_delta Q p hp, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_distClass_const, sum_distClass_const]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
    rfl
  have h3 : ∑ q ∈ Q, ∑ r ∈ Q, (witnessCount Q q r : ℝ) * 1 =
      Q.card * ((Q.card : ℝ) - 1) * 2 - deficit Q + Q.card * ((Q.card : ℝ) - 1) := by
    have : ∀ q ∈ Q, ∑ r ∈ Q, (witnessCount Q q r : ℝ) * 1 =
        ∑ _r ∈ Q.erase q, (2 : ℝ) - ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) + ((Q.card : ℝ) - 1) := by
      intro q hq
      rw [← add_sum_erase Q _ hq, witnessCount_self hq, ← sum_sub_distrib, add_comm, mul_one]
      congr 1
      exact sum_congr rfl fun r _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 2
    exact sum_erase_const 2
  have h4 := deviation_identity Q 3
  linarith

theorem deficit_nonneg {Q : Finset Plane} (h : NoThreeCollinear Q) : 0 ≤ deficit Q := by
  classical
  refine sum_nonneg fun q _ => sum_nonneg fun r hr => ?_
  have h1 : (witnessCount Q q r : ℝ) ≤ 2 := by exact_mod_cast witnessCount_le_two h (ne_of_mem_erase hr).symm
  linarith

theorem pair_aux {θ t s a b : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hs : -s ≤ 1 + (a + b) / 2) : t * (-s) ≤ t * (1 + θ) + (a ^ 2 + b ^ 2) / (4 * θ) := by
  have key : ∀ y : ℝ, t * y / 2 ≤ θ * t / 2 + y ^ 2 / (4 * θ) := by
    intro y
    have e : y ^ 2 / (4 * θ) - t * y / 2 + θ * t ^ 2 / 4 = (y - θ * t) ^ 2 / (4 * θ) := by
      field_simp; ring
    have h1 : 0 ≤ (y - θ * t) ^ 2 / (4 * θ) := by positivity
    have h2 : 0 ≤ θ * (t * (2 - t)) := mul_nonneg hθ.le (mul_nonneg ht (by linarith))
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hs ht
  have h2 := key a
  have h3 := key b
  rw [add_div]
  linarith

namespace Normalized
variable {Q : Finset Plane} {x : Plane → Plane} {lam : ℝ → ℝ} (h : Normalized Q x lam)
include h

omit h in
theorem neg_scalarProd_le (p q : Plane) : -scalarProd x p q ≤ 1 + (radialDev x p + radialDev x q) / 2 := by
  have h1 : 0 ≤ ‖x p + x q‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h1
  unfold scalarProd radialDev; linarith

omit h in
theorem scalarProd_le (p q : Plane) : scalarProd x p q ≤ 1 + (radialDev x p + radialDev x q) / 2 := by
  have h1 : 0 ≤ ‖x p - x q‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h1
  unfold scalarProd radialDev; linarith

/-- The upper bound for the energy. -/
theorem energy_upper (hc : NoThreeCollinear Q) {θ : ℝ} (hθ : 0 < θ) :
    ∑ p ∈ Q, ∑ d ∈ distances Q, ‖∑ q ∈ distClass Q p d, x q‖ ^ 2 ≤
      (Q.card : ℝ) ^ 2 - 3 * Q.card + (1 + θ) * deficit Q
        + Q.card * (∑ p ∈ Q, radialDev x p ^ 2) / (2 * θ) := by
  classical
  have e1 : ∑ p ∈ Q, ∑ d ∈ distances Q, ‖∑ q ∈ distClass Q p d, x q‖ ^ 2 =
      ∑ q ∈ Q, ∑ r ∈ Q, (witnessCount Q q r : ℝ) * scalarProd x q r := by
    rw [← sum_witnesses]
    refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => ?_
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_congr rfl fun q _ => by rw [inner_sum]; rfl
  have e2 : ∀ q ∈ Q, ∑ r ∈ Q, (witnessCount Q q r : ℝ) * scalarProd x q r =
      ((Q.card : ℝ) - 3) * (radialDev x q + 1) + ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) * (-scalarProd x q r) := by
    intro q hq
    have e3 : ∑ r ∈ Q.erase q, scalarProd x q r = -(radialDev x q + 1) := by
      have := add_sum_erase Q (fun r => scalarProd x q r) hq
      rw [h.sum_scalarProd, scalarProd_self] at this
      linarith
    have e4 : ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) * (-scalarProd x q r) =
        ∑ r ∈ Q.erase q, (witnessCount Q q r : ℝ) * scalarProd x q r - 2 * ∑ r ∈ Q.erase q, scalarProd x q r := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [← add_sum_erase Q _ hq, witnessCount_self hq, scalarProd_self, e4, e3]
    ring
  have e5 : ∀ q ∈ Q, ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) * (-scalarProd x q r) ≤
      ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) * (1 + θ)
        + ∑ r ∈ Q, (radialDev x q ^ 2 + radialDev x r ^ 2) / (4 * θ) := by
    intro q hq
    have e6 : ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) * (-scalarProd x q r) ≤
        ∑ r ∈ Q.erase q, ((2 - (witnessCount Q q r : ℝ)) * (1 + θ) + (radialDev x q ^ 2 + radialDev x r ^ 2) / (4 * θ)) := by
      refine sum_le_sum fun r hr => ?_
      have h1 : (witnessCount Q q r : ℝ) ≤ 2 := by exact_mod_cast witnessCount_le_two hc (ne_of_mem_erase hr).symm
      have h2 : (0 : ℝ) ≤ witnessCount Q q r := Nat.cast_nonneg _
      exact pair_aux hθ (by linarith) (by linarith) (neg_scalarProd_le q r)
    refine e6.trans ?_
    rw [sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => ?_)
    positivity
  have e7 : ∑ q ∈ Q, ∑ r ∈ Q, (radialDev x q ^ 2 + radialDev x r ^ 2) / (4 * θ) =
      Q.card * (∑ p ∈ Q, radialDev x p ^ 2) / (2 * θ) := by
    simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    field_simp; ring
  have e8 : ∑ q ∈ Q, ((Q.card : ℝ) - 3) * (radialDev x q + 1) = ((Q.card : ℝ) - 3) * Q.card := by
    rw [← mul_sum, sum_add_distrib, h.sum_radialDev, sum_const, nsmul_eq_mul]; ring
  have e9 : ∑ q ∈ Q, ∑ r ∈ Q.erase q, (2 - (witnessCount Q q r : ℝ)) * (1 + θ) = (1 + θ) * deficit Q := by
    unfold deficit
    simp only [← sum_mul]; ring
  rw [e1, sum_congr rfl e2, sum_add_distrib, e8]
  have := sum_le_sum e5
  rw [sum_add_distrib, e7, e9] at this
  linarith

/-- The average of the inner products on the distance class of `d`. -/
theorem sum_scalarProd_distClass (hQ : 0 < Q.card) (d : ℝ) : ∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q =
    ∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p - Q.card * meanDeg Q d * lam d / 2 := by
  have e1 : ∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q =
      ∑ p ∈ Q, ∑ q ∈ distClass Q p d, (radialDev x p / 2 + radialDev x q / 2 - lam d / 2) := by
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    obtain ⟨-, hq, hd⟩ := mem_distClass.1 hq
    have := h.lam_eq hp hq
    rw [hd] at this; linarith
  have e2 : ∑ p ∈ Q, ∑ q ∈ distClass Q p d, radialDev x q / 2 = ∑ p ∈ Q, ∑ q ∈ distClass Q p d, radialDev x p / 2 :=
    sum_distClass_swap Q d fun _ q => radialDev x q / 2
  rw [e1]
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [e2]
  simp only [sum_distClass_const]
  rw [← sum_mul, card_mul_meanDeg Q hQ, ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun p _ => by ring
  · ring

theorem abs_sum_scalarProd (hQ : 0 < Q.card) (d : ℝ) : |∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q| ≤
    Q.card * meanDeg Q d + ∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p := by
  have e2 : ∑ p ∈ Q, ∑ q ∈ distClass Q p d, radialDev x q / 2 = ∑ p ∈ Q, ∑ q ∈ distClass Q p d, radialDev x p / 2 :=
    sum_distClass_swap Q d fun _ q => radialDev x q / 2
  have e3 : ∑ p ∈ Q, ∑ q ∈ distClass Q p d, (1 + (radialDev x p + radialDev x q) / 2) =
      Q.card * meanDeg Q d + ∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p := by
    simp only [add_div, sum_add_distrib]
    rw [e2]
    simp only [sum_distClass_const, mul_one]
    rw [card_mul_meanDeg Q hQ, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun p _ => by ring
  rw [← e3, abs_le]
  constructor
  · rw [neg_le, ← sum_neg_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← sum_neg_distrib]
    exact sum_le_sum fun q _ => neg_scalarProd_le p q
  · exact sum_le_sum fun p _ => sum_le_sum fun q _ => scalarProd_le p q

/-- The lower bound for the energy via Cauchy–Schwarz. -/
theorem energy_lower : ∑ d ∈ distances Q, (∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q) ^ 2 ≤
    Q.card * ∑ p ∈ Q, ∑ d ∈ distances Q, ‖∑ q ∈ distClass Q p d, x q‖ ^ 2 := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← h.sum_sq]
  have e1 : |∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q| ≤ ∑ p ∈ Q, ‖x p‖ * ‖∑ q ∈ distClass Q p d, x q‖ := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    have : ∑ q ∈ distClass Q p d, scalarProd x p q = inner ℝ (x p) (∑ q ∈ distClass Q p d, x q) := by
      rw [inner_sum]; rfl
    rw [this]
    exact abs_real_inner_le_norm _ _
  calc (∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q) ^ 2
      = |∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ p ∈ Q, ‖x p‖ * ‖∑ q ∈ distClass Q p d, x q‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e1 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

end Normalized
end Erdos1082
