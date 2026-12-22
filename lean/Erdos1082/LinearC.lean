import Erdos1082.LinearA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear bound above `n/3`, part C: pointwise inequalities and the tail of the long distances
-/

open Finset

namespace Erdos1082

/-- The sum over layers (“layer cake”) for finite sets. -/
theorem layer_cake {ι κ : Type} (D : Finset ι) (P : Finset κ) (f : ι → ℝ) (g : κ → ℝ) (c : ℝ)
    (hf : ∀ i ∈ D, 0 ≤ f i) (hg : ∀ j ∈ P, 0 ≤ g j)
    (h : ∀ t : ℝ, 0 < t → ((D.filter fun i => t ≤ f i).card : ℝ) ≤ c * (P.filter fun j => t ≤ g j).card) :
    ∑ i ∈ D, f i ≤ c * ∑ j ∈ P, g j := by
  set M := ∑ i ∈ D, f i + ∑ j ∈ P, g j with hM
  have hF : 0 ≤ ∑ i ∈ D, f i := sum_nonneg hf
  have hG : 0 ≤ ∑ j ∈ P, g j := sum_nonneg hg
  have hM0 : 0 ≤ M := add_nonneg hF hG
  have val : ∀ a : ℝ, 0 ≤ a → a ≤ M → ∫ t in (0 : ℝ)..M, (if t ≤ a then (1 : ℝ) else 0) = a := by
    intro a h0 h1
    have := intervalIntegral.integral_indicator (μ := MeasureTheory.volume) (f := fun _ => (1 : ℝ))
      (⟨h0, h1⟩ : a ∈ Set.Icc 0 M)
    simpa [Set.indicator] using this
  have int : ∀ a : ℝ, IntervalIntegrable (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0)
      MeasureTheory.volume 0 M := by
    intro a
    refine Antitone.intervalIntegrable fun s t hst => ?_
    by_cases h1 : t ≤ a
    · simp [h1, hst.trans h1]
    · simp only [h1, ite_false]; split_ifs <;> norm_num
  have e1 : ∑ i ∈ D, f i = ∫ t in (0 : ℝ)..M, ∑ i ∈ D, (if t ≤ f i then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum fun i _ => int (f i)]
    refine sum_congr rfl fun i hi => (val _ (hf i hi) ?_).symm
    have := single_le_sum hf hi
    linarith
  have e2 : ∑ j ∈ P, g j = ∫ t in (0 : ℝ)..M, ∑ j ∈ P, (if t ≤ g j then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum fun j _ => int (g j)]
    refine sum_congr rfl fun j hj => (val _ (hg j hj) ?_).symm
    have := single_le_sum hg hj
    linarith
  have hs : ∀ {α : Type} (E : Finset α) (w : α → ℝ), IntervalIntegrable
      (fun t : ℝ => ∑ i ∈ E, if t ≤ w i then (1 : ℝ) else 0) MeasureTheory.volume 0 M := by
    intro α E w
    refine Antitone.intervalIntegrable fun s t hst => sum_le_sum fun i _ => ?_
    by_cases h1 : t ≤ w i
    · simp [h1, hst.trans h1]
    · simp only [h1, ite_false]; split_ifs <;> norm_num
  rw [e1, e2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hM0
    (hs D f) ((hs P g).const_mul c) fun t ht => ?_
  have := h t ht.1
  simpa [sum_boole] using this

theorem Normalized.neg_scalarProd_le' {x : Plane → Plane} (p q : Plane) : -scalarProd x p q ≤ 1 + (radialDev x p + radialDev x q) / 2 := by
  have h1 : 0 ≤ ‖x p + x q‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h1
  unfold scalarProd radialDev; linarith

/-- The tail: the long distances are controlled by the points far from the center, if deleting any
subset `S` loses at most `c·|S|` distances. -/
theorem Normalized.long_tail_bound {Q : Finset Plane} {x : Plane → Plane} {lam : ℝ → ℝ} (h : Normalized Q x lam) {c : ℝ}
    (hmin : ∀ S ⊆ Q, ∀ R ⊆ Q, (∀ p ∈ Q, p ∉ S → p ∈ R) → (∀ p ∈ R, p ∉ S) →
      (numDistances Q : ℝ) - numDistances R ≤ c * S.card) :
    ∑ d ∈ distances Q, max (lam d - 2) 0 ^ 2 ≤ 16 * c * ∑ p ∈ Q, radialDev x p ^ 2 := by
  classical
  have h1 : ∑ d ∈ distances Q, (max (lam d - 2) 0 / 4) ^ 2 ≤ c * ∑ p ∈ Q, max (radialDev x p) 0 ^ 2 := by
    refine layer_cake _ _ _ _ c (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) fun t ht => ?_
    set S := Q.filter fun p => t ≤ max (radialDev x p) 0 ^ 2 with hS
    set E := (distances Q).filter fun d => t ≤ (max (lam d - 2) 0 / 4) ^ 2 with hE
    have h2 := hmin S (filter_subset _ _) (Q \ S) sdiff_subset (fun p hp hs => mem_sdiff.2 ⟨hp, hs⟩)
      fun p hp => (mem_sdiff.1 hp).2
    have h3 : distances (Q \ S) ⊆ distances Q \ E := by
      intro d hd
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hd
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
      obtain ⟨hp, hpS⟩ := mem_sdiff.1 hp
      obtain ⟨hq, hqS⟩ := mem_sdiff.1 hq
      refine mem_sdiff.2 ⟨dist_mem hp hq hne, fun hdE => ?_⟩
      have h4 := (mem_filter.1 hdE).2
      have h5 : ¬ t ≤ max (radialDev x p) 0 ^ 2 := fun hh => hpS (mem_filter.2 ⟨hp, hh⟩)
      have h6 : ¬ t ≤ max (radialDev x q) 0 ^ 2 := fun hh => hqS (mem_filter.2 ⟨hq, hh⟩)
      have h7 := h.lam_eq hp hq
      have h8 := Normalized.neg_scalarProd_le' (x := x) p q
      simp only at h4
      have h9 : max (lam (dist p q) - 2) 0 / 4 ≤ (max (radialDev x p) 0 + max (radialDev x q) 0) / 2 := by
        have := le_max_left (radialDev x p) 0
        have := le_max_left (radialDev x q) 0
        have := le_max_right (radialDev x p) 0
        have := le_max_right (radialDev x q) 0
        rcases max_cases (lam (dist p q) - 2) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
      have h10 : 0 ≤ max (lam (dist p q) - 2) 0 / 4 := by positivity
      have h11 := pow_le_pow_left₀ h10 h9 2
      nlinarith [sq_nonneg (max (radialDev x p) 0 - max (radialDev x q) 0)]
    have h12 : (distances (Q \ S)).card + E.card ≤ (distances Q).card := by
      have := card_le_card h3
      have h13 := card_sdiff_add_card_eq_card (show E ⊆ distances Q from filter_subset _ _)
      omega
    have h14 : ((distances (Q \ S)).card : ℝ) + E.card ≤ (distances Q).card := by exact_mod_cast h12
    unfold numDistances at h2
    linarith
  have h2 : ∑ d ∈ distances Q, (max (lam d - 2) 0 / 4) ^ 2 =
      (∑ d ∈ distances Q, max (lam d - 2) 0 ^ 2) / 16 := by
    rw [sum_div]; exact sum_congr rfl fun d _ => by ring
  have hc : 0 ≤ c ∨ Q = ∅ := by
    rcases Q.eq_empty_or_nonempty with e | ⟨p, hp⟩
    · exact Or.inr e
    · left
      have h3 := hmin Q subset_rfl ∅ (empty_subset _) (fun p hp hn => absurd hp hn) (by simp)
      have h4 : (numDistances (∅ : Finset Plane) : ℝ) = 0 := by simp [numDistances, distances]
      have h5 : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.2 ⟨p, hp⟩
      have h6 : (0 : ℝ) ≤ numDistances Q := Nat.cast_nonneg _
      by_contra hc
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hc) h5]
  rcases hc with hc | rfl
  · have h3 : ∑ p ∈ Q, max (radialDev x p) 0 ^ 2 ≤ ∑ p ∈ Q, radialDev x p ^ 2 := by
      refine sum_le_sum fun p _ => ?_
      rcases max_cases (radialDev x p) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      nlinarith [sq_nonneg (radialDev x p)]
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    linarith
  · simp [distances]

/-- The main pointwise inequality. -/
theorem pointwise_bound {m b l φ : ℝ} (hm : 0 < m) (hφ : 0 < φ) (h : |b - m * l / 2| ≤ m + b) :
    3 / 4 * (m * l ^ 2) - 3 * (b * l) - 3 * max (3 - m) 0 - φ * (m - 3) ^ 2 - b ^ 2 / φ ≤
      (b - m * l / 2) ^ 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, b = m * p := ⟨b / m, by field_simp⟩
  have e : m * p - m * l / 2 = m * (p - l / 2) := by ring
  rw [e, abs_mul, abs_of_pos hm, show m + m * p = m * (1 + p) by ring] at h
  have h1 := le_of_mul_le_mul_left h hm
  have h2 : (p - l / 2) ^ 2 ≤ (1 + p) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  rw [e]
  have h3 : 2 * (3 - m) * (m * p) ≤ φ * (m - 3) ^ 2 + (m * p) ^ 2 / φ := by
    have e2 : φ * (m - 3) ^ 2 + (m * p) ^ 2 / φ - 2 * (3 - m) * (m * p) =
        (φ * (3 - m) - m * p) ^ 2 / φ := by field_simp; ring
    have : 0 ≤ (φ * (3 - m) - m * p) ^ 2 / φ := by positivity
    linarith
  have h4 : 0 ≤ φ * (m - 3) ^ 2 + (m * p) ^ 2 / φ := by positivity
  rcases le_total 3 m with h5 | h5
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hm.le (sub_nonneg.2 h5)) (sq_nonneg (p - l / 2)),
      mul_nonneg hm.le (sq_nonneg p)]
  · rw [max_eq_left (by linarith)]
    have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hm.le (sub_nonneg.2 h5))
    nlinarith [mul_nonneg (mul_nonneg hm.le hm.le) (sq_nonneg p), sq_nonneg (3 - m)]

/-- The pointwise inequality for `λ²`. -/
theorem pointwise_bound_lam {m l ψ : ℝ} (hm : 0 ≤ m) (hψ : 0 < ψ) (hl : -2 ≤ l) :
    3 * l ^ 2 ≤ m * l ^ 2 + 4 * max (3 - m) 0 + 8 * ψ * (m - 3) ^ 2
      + (3 + 1 / (2 * ψ)) * max (l - 2) 0 ^ 2 := by
  set g := max (3 - m) 0 with hg
  set μ := max (l - 2) 0 with hμ
  have g0 : 0 ≤ g := le_max_right _ _
  have g1 : 3 - m ≤ g := le_max_left _ _
  have g3 : g ≤ 3 := max_le (by linarith) (by norm_num)
  have g2 : g ^ 2 ≤ (m - 3) ^ 2 := by
    rcases max_cases (3 - m) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hg, e] <;> nlinarith [sq_nonneg (m - 3)]
  have μ0 : 0 ≤ μ := le_max_right _ _
  have h1 : l ^ 2 ≤ 4 + 4 * μ + μ ^ 2 := by
    rcases le_total l 2 with h | h
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l + 2) (sub_nonneg.2 h), sq_nonneg μ]
    · have : μ = l - 2 := max_eq_left (by linarith)
      rw [this]; nlinarith
  have h2 : 4 * (g * μ) ≤ 8 * ψ * g ^ 2 + 1 / (2 * ψ) * μ ^ 2 := by
    have e : 8 * ψ * g ^ 2 + 1 / (2 * ψ) * μ ^ 2 - 4 * (g * μ) = (4 * ψ * g - μ) ^ 2 / (2 * ψ) := by
      field_simp; ring
    have : 0 ≤ (4 * ψ * g - μ) ^ 2 / (2 * ψ) := by positivity
    linarith
  have h3 : (3 - m) * l ^ 2 ≤ g * l ^ 2 := mul_le_mul_of_nonneg_right g1 (sq_nonneg _)
  have h4 : g * l ^ 2 ≤ g * (4 + 4 * μ + μ ^ 2) := mul_le_mul_of_nonneg_left h1 g0
  have h5 : g * μ ^ 2 ≤ 3 * μ ^ 2 := mul_le_mul_of_nonneg_right g3 (sq_nonneg _)
  have h6 : 8 * ψ * g ^ 2 ≤ 8 * ψ * (m - 3) ^ 2 := mul_le_mul_of_nonneg_left g2 (by positivity)
  nlinarith

end Erdos1082
