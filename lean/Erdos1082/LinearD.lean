import Erdos1082.LinearB
import Erdos1082.LinearC

/-!
# Linear bound above `n/3`, part D: the theorem

`linear_bound`: for every finite set of the plane with no three collinear points,
`31 (n-1) ≤ 90 D`, that is, `D ≥ 0.3444 (n-1)`.
-/

open Finset

namespace Erdos1082

/-- Every set with at least two points can be normalized. -/
theorem exists_normalized (Q : Finset Plane) (hQ : 2 ≤ Q.card) : ∃ x lam, Normalized Q x lam := by
  classical
  have hn : (0 : ℝ) < Q.card := by exact_mod_cast (by omega : 0 < Q.card)
  set g : Plane := (Q.card : ℝ)⁻¹ • ∑ p ∈ Q, p with hg
  set σ : ℝ := (∑ p ∈ Q, ‖p - g‖ ^ 2) / Q.card with hσ
  have hσ0 : 0 < σ := by
    refine div_pos (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_) hn
    have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
    have h2 : ∀ p ∈ Q, p = g := fun p hp => by
      have := h1 p hp
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
      exact this
    have h3 : Q.card ≤ 1 := card_le_one.2 fun a ha b hb => (h2 a ha).trans (h2 b hb).symm
    omega
  have hs : ∀ v : Plane, ‖(Real.sqrt σ)⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / σ := by
    intro v
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hσ0.le]
    field_simp
  refine ⟨fun p => (Real.sqrt σ)⁻¹ • (p - g), fun d => d ^ 2 / σ - 2, ?_, ?_, ?_⟩
  · rw [← smul_sum, sum_sub_distrib, sum_const, hg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul, sub_self, smul_zero]
  · simp only [hs]
    rw [← sum_div, hσ]
    have h1 : ∑ p ∈ Q, ‖p - g‖ ^ 2 ≠ 0 := by
      intro h0; rw [hσ, h0, zero_div] at hσ0; exact lt_irrefl _ hσ0
    field_simp
  · intro p _ q _
    rw [← smul_sub, hs, sub_sub_sub_cancel_right, ← dist_eq_norm]
    ring

theorem final_contradiction_real {e h U D v L G En Λ u : ℝ} (hh : 0 ≤ h) (hU : 0 ≤ U) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (ha : h + U + D = 3 * e) (he : e < 1 / 30) (hb : v ≤ h * Λ)
    (hc : 3 * Λ ≤ 2 * v + 2 * L - 4 * u + 4 * G + 32 * U + 155 / 9 * v)
    (hd : 2 * G ≤ e + 2 * U + (1 + e - u) / 24) (hL : 1 ≤ L)
    (hlow : 3 / 2 * v + 3 / 2 * L - 3 * u - 3 * v - 3 * G - 3 / 4 * U - 4 / 3 * (h * v) ≤ En)
    (hup : En ≤ 1 - 3 * u + 7 / 2 * D + v / 5) : False := by
  have hW : 0 ≤ 1 / 10 - h - U := by linarith
  have hG : G ≤ 11 / 288 + U := by linarith
  have h1 : v * (3 - 173 / 9 * h) ≤ h * (2 * L + 11 / 72 + 36 * U) := by
    have : h * (3 * Λ) ≤ h * (173 / 9 * v + (2 * L + 11 / 72 + 36 * U)) :=
      mul_le_mul_of_nonneg_left (by linarith) hh
    linarith
  have hA : 0 < 3 - 173 / 9 * h := by linarith
  have hw : 0 ≤ 17 / 10 + 4 / 3 * h := by linarith
  have hX : 3 / 2 * L - 1 - 11 / 96 - 7 / 20 + 7 / 2 * h - 1 / 4 * U ≤ v * (17 / 10 + 4 / 3 * h) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left hX hA.le
  have h3 := mul_le_mul_of_nonneg_right h1 hw
  have h4 : 0 ≤ (L - 1) * (3 / 2 * (3 - 173 / 9 * h) - 2 * h * (17 / 10 + 4 / 3 * h)) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_nonneg hh hW, mul_nonneg hh hU]
  have h5 : 0 < (3 - 173 / 9 * h) * (1 / 2 - 11 / 96 - 7 / 20 + 7 / 2 * h - 1 / 4 * U)
      - h * (2 + 11 / 72 + 36 * U) * (17 / 10 + 4 / 3 * h) := by
    linarith [mul_nonneg (mul_nonneg hh hh) hh, mul_nonneg (mul_nonneg hh hh) hU,
      mul_nonneg (mul_nonneg hh hh) hW, mul_nonneg (mul_nonneg hh hU) hU,
      mul_nonneg (mul_nonneg hh hU) hW, mul_nonneg (mul_nonneg hh hW) hW,
      mul_nonneg (mul_nonneg hU hU) hU, mul_nonneg (mul_nonneg hU hU) hW,
      mul_nonneg (mul_nonneg hU hW) hW, mul_nonneg (mul_nonneg hW hW) hW]
  linarith

theorem final_contradiction_raw {n k H U D V Λ G Sm Sb Sbb Sf En P : ℝ} (hn : 0 < n) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hD : 0 ≤ D) (hV : 0 ≤ V)
    (h1 : H + n * U + D = 9 * (n * k) - 3 * (n * (n - 1))) (hk : 90 * k < 31 * (n - 1))
    (h2 : n ^ 2 * V ≤ H * Λ) (h3 : 2 * G ≤ 3 * k - (n - 1) + 2 * U + k / 8)
    (h4 : 3 * Λ ≤ Sm + 4 * G + 8 * 4 * U + (3 + 1 / (2 * 4)) * (16 * (31 / 90) * V))
    (h5 : n * Sm = 2 * n * V + 4 * P - 4 * n)
    (h6 : 3 / 4 * Sm - 3 * Sb - 3 * G - 3 / 4 * U - Sbb / (3 / 4) ≤ Sf) (h7 : n * Sb = n * V)
    (h8 : n ^ 2 * Sbb ≤ H * V) (h9 : n ^ 2 * Sf ≤ n * En)
    (h10 : En ≤ n ^ 2 - 3 * n + (1 + 5 / 2) * D + n * V / (2 * (5 / 2))) (h11 : n ^ 2 ≤ 2 * P) :
    False := by
  have hn' := hn.ne'
  have n2 : 0 < n ^ 2 := by positivity
  have n3 : 0 < n ^ 3 := by positivity
  have hSb : Sb = V := mul_left_cancel₀ hn' h7
  subst hSb
  have hSm : Sm = 2 * Sb + 4 * P / n - 4 := by field_simp; linarith
  have hSf : Sf ≤ En / n := by
    rw [le_div_iff₀ hn]; nlinarith
  have hSbb : Sbb ≤ H * Sb / n ^ 2 := by rw [le_div_iff₀ n2]; linarith
  refine final_contradiction_real (e := (3 * k - (n - 1)) / n) (h := H / n ^ 2) (U := U / n) (D := D / n ^ 2)
    (v := Sb / n) (L := 2 * P / n ^ 2) (G := G / n) (En := En / n ^ 2) (Λ := Λ / n) (u := 1 / n)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · field_simp; linarith
  · rw [div_lt_iff₀ hn]; linarith
  · rw [div_mul_div_comm, div_le_div_iff₀ hn (by positivity)]
    nlinarith
  · have e : 2 * (Sb / n) + 2 * (2 * P / n ^ 2) - 4 * (1 / n) + 4 * (G / n) + 32 * (U / n)
        + 155 / 9 * (Sb / n) = (Sm + 4 * G + 32 * U + 155 / 9 * Sb) / n := by
      rw [hSm]; field_simp; ring
    rw [e, ← mul_div_assoc, div_le_div_iff_of_pos_right hn]
    linarith
  · have e : (3 * k - (n - 1)) / n + 2 * (U / n) + (1 + (3 * k - (n - 1)) / n - 1 / n) / 24 =
        (3 * k - (n - 1) + 2 * U + k / 8) / n := by field_simp; ring
    rw [e, ← mul_div_assoc, div_le_div_iff_of_pos_right hn]
    exact h3
  · rw [le_div_iff₀ n2]; linarith
  · have e : 3 / 2 * (Sb / n) + 3 / 2 * (2 * P / n ^ 2) - 3 * (1 / n) - 3 * (Sb / n) - 3 * (G / n)
        - 3 / 4 * (U / n) - 4 / 3 * (H / n ^ 2 * (Sb / n)) =
        (3 / 4 * Sm - 3 * Sb - 3 * G - 3 / 4 * U - H * Sb / n ^ 2 / (3 / 4)) / n := by
      rw [hSm]; field_simp; ring
    have e2 : En / n ^ 2 = En / n / n := by field_simp
    rw [e, e2, div_le_div_iff_of_pos_right hn]
    have : Sbb / (3 / 4) ≤ H * Sb / n ^ 2 / (3 / 4) :=
      div_le_div_of_nonneg_right hSbb (by norm_num)
    linarith
  · have e : 1 - 3 * (1 / n) + 7 / 2 * (D / n ^ 2) + Sb / n / 5 =
        (n ^ 2 - 3 * n + (1 + 5 / 2) * D + n * Sb / (2 * (5 / 2))) / n ^ 2 := by field_simp; ring
    rw [e, div_le_div_iff_of_pos_right n2]
    exact h10

/-- **Theorem.** With no three collinear points, `D ≥ 31(n-1)/90`. -/
theorem linear_bound (Q : Finset Plane) (hc : NoThreeCollinear Q) :
    31 * ((Q.card : ℝ) - 1) ≤ 90 * numDistances Q := by
  classical
  induction Q using Finset.strongInduction with
  | H Q ih =>
  by_contra hcon
  have hk : 90 * (numDistances Q : ℝ) < 31 * ((Q.card : ℝ) - 1) := not_le.1 hcon
  have hk0 : (0 : ℝ) ≤ numDistances Q := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) < Q.card := by linarith
  have hQ2 : 2 ≤ Q.card := by exact_mod_cast hn1
  have hQ : 0 < Q.card := by omega
  have hn : (0 : ℝ) < Q.card := by linarith
  obtain ⟨x, lam, h⟩ := exists_normalized Q hQ2
  have htail := h.long_tail_bound (c := 31 / 90) fun S hS R hR h1 h2 => by
    have h3 : (Q.card : ℝ) ≤ R.card + S.card := by
      have : Q ⊆ R ∪ S := fun p hp => by
        by_cases hpS : p ∈ S
        · exact mem_union_right _ hpS
        · exact mem_union_left _ (h1 p hp hpS)
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    rcases hR.eq_or_ssubset with rfl | hR'
    · have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      linarith
    · have h4 := ih R hR' fun a ha b hb c hc' => hc a (hR ha) b (hR hb) c (hR hc')
      linarith
  have hmeanpos : ∀ d ∈ distances Q, 0 < meanDeg Q d := by
    intro d hd
    refine div_pos ?_ hn
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hd
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    refine sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨p, hp, ?_⟩
    rw [← card_distClass]
    exact_mod_cast card_pos.2 ⟨q, mem_distClass.2 ⟨hne.symm, hq, rfl⟩⟩
  have hlam : ∀ d ∈ distances Q, -2 ≤ lam d := by
    intro d hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hd
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    have := h.dist_sq p hp q hq
    have := sq_nonneg ‖x p - x q‖
    simp only
    linarith
  set B : ℝ → ℝ := fun d => (∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p) / Q.card with hB
  have hPhi : ∀ d, ∑ p ∈ Q, ∑ q ∈ distClass Q p d, scalarProd x p q =
      Q.card * (B d - meanDeg Q d * lam d / 2) := by
    intro d
    rw [h.sum_scalarProd_distClass hQ, hB]; field_simp
  have hmeansum := sum_meanDeg Q hQ
  refine final_contradiction_raw (n := Q.card) (k := numDistances Q)
    (H := ∑ p ∈ Q, ∑ d ∈ distances Q, ((delta Q p d : ℝ) - meanDeg Q d) ^ 2)
    (U := ∑ d ∈ distances Q, (meanDeg Q d - 3) ^ 2) (D := deficit Q) (V := ∑ p ∈ Q, radialDev x p ^ 2)
    (Λ := ∑ d ∈ distances Q, lam d ^ 2) (G := ∑ d ∈ distances Q, max (3 - meanDeg Q d) 0)
    (Sm := ∑ d ∈ distances Q, meanDeg Q d * lam d ^ 2) (Sb := ∑ d ∈ distances Q, B d * lam d)
    (Sbb := ∑ d ∈ distances Q, B d ^ 2) (Sf := ∑ d ∈ distances Q, (B d - meanDeg Q d * lam d / 2) ^ 2)
    (En := ∑ p ∈ Q, ∑ d ∈ distances Q, ‖∑ q ∈ distClass Q p d, x q‖ ^ 2)
    (P := ∑ p ∈ Q, ∑ q ∈ Q, scalarProd x p q ^ 2) hn (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (deficit_nonneg hc) (sum_nonneg fun _ _ => sq_nonneg _)
    ?_ hk (h.radialDev_le hQ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h.energy_upper hc (by norm_num)) h.sum_scalarProd_sq
  · rw [← budget_identity, deviation_split Q hQ]
  · have e : ∀ d ∈ distances Q, 2 * max (3 - meanDeg Q d) 0 ≤
        (3 - meanDeg Q d) + 2 * (meanDeg Q d - 3) ^ 2 + 1 / 8 := by
      intro d _
      rcases max_cases (3 - meanDeg Q d) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · nlinarith [sq_nonneg (4 * (3 - meanDeg Q d) - 1)]
      · nlinarith [sq_nonneg (4 * (3 - meanDeg Q d) + 1)]
    have e2 := sum_le_sum e
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmeansum, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul] at e2
    unfold numDistances
    linarith
  · have e := sum_le_sum fun d hd =>
      pointwise_bound_lam (m := meanDeg Q d) (l := lam d) (ψ := 4) (hmeanpos d hd).le (by norm_num) (hlam d hd)
    simp only [sum_add_distrib, ← mul_sum] at e
    have := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 3 + 1 / (2 * 4))
    linarith
  · rw [← h.sum_lam_sq, sum_comm, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_mul, card_mul_meanDeg Q hQ]; ring
  · have e := sum_le_sum fun d hd =>
      pointwise_bound (m := meanDeg Q d) (b := B d) (l := lam d) (φ := 3 / 4) (hmeanpos d hd) (by norm_num) (by
        have h1 := h.abs_sum_scalarProd hQ d
        have h2 : ∑ p ∈ Q, (delta Q p d : ℝ) * radialDev x p = Q.card * B d := by rw [hB]; field_simp
        rw [hPhi, abs_mul, abs_of_pos hn, h2, ← mul_add] at h1
        exact le_of_mul_le_mul_left h1 hn)
    simp only [sum_sub_distrib, ← mul_sum, ← sum_div] at e
    exact e
  · have e : (Q.card : ℝ) * ∑ d ∈ distances Q, B d * lam d =
        ∑ p ∈ Q, radialDev x p * (Q.card * radialDev x p + 2) := by
      have e1 : ∀ p ∈ Q, radialDev x p * (Q.card * radialDev x p + 2) =
          ∑ d ∈ distances Q, (delta Q p d : ℝ) * radialDev x p * lam d := by
        intro p hp
        rw [← h.sum_lam hp, mul_sum]
        exact sum_congr rfl fun d _ => by ring
      rw [sum_congr rfl e1, sum_comm, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_mul, hB]; field_simp
    rw [e]
    have e2 : ∀ p ∈ Q, radialDev x p * (Q.card * radialDev x p + 2) = Q.card * radialDev x p ^ 2 + 2 * radialDev x p :=
      fun p _ => by ring
    rw [sum_congr rfl e2, sum_add_distrib, ← mul_sum, ← mul_sum, h.sum_radialDev]; ring
  · refine le_trans (le_of_eq ?_) h.sum_B_sq_le
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [hB]; field_simp
  · refine le_trans (le_of_eq ?_) h.energy_lower
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [hPhi]; ring

end Erdos1082
