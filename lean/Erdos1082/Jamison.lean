import Erdos1082.Directions
import Erdos1082.CircleFreiman
import Erdos1082.H1Concyclic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# The detour through directions: Jamison + “N directions” ⇒ question (i)

* `JamisonHypothesis` (a classical result, introduced as an explicit hypothesis; R. E. Jamison, *Few slopes without
  collinearity*, Discrete Math. 60 (1986)): `N ≥ 3` points with no three collinear that determine exactly `N`
  directions form the affine image of a regular polygon with `N` vertices. The statement is the one quoted in
  the secondary literature; we have not read the original.
* `affine_regular_concyclic` (proved here): if `N` is odd and the affine image of a regular `N`-gon
  has at most `(N−1)/2` distances, then it is concyclic. The sides `e_k = ζ^k(ζ−1)` have
  `|L e_k|² = const + 2·Re(c·ζ^{2k})`; if `c ≠ 0`, each value occurs at most twice
  (`three_values`), so the sides alone give at least `(N+1)/2` distances; hence `c = 0` and the linear
  part is a similarity.
* `NDirectionsHypothesis` (it is NOT proved): every odd equality configuration has exactly `N` directions.
* `concyclic_perfect`: in a concyclic set every point is perfect.
* `directions_imply_question1`: `JamisonHypothesis → NDirectionsHypothesis → Question1`, without Zhou.
-/

open Finset Complex ComplexConjugate

namespace Erdos1082

open Classical

/-- Every `ℝ`-linear map `ℂ → ℂ` has the form `w ↦ α w + β w̄`. -/
theorem real_linear_complex (L : ℂ →ₗ[ℝ] ℂ) (w : ℂ) :
    L w = (L 1 - I * L I) / 2 * w + (L 1 + I * L I) / 2 * conj w := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (re_add_im w).symm
  have hL : L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L I := by
    have e : w = w.re • (1 : ℂ) + w.im • I := by
      rw [real_smul, real_smul, mul_one]; exact hw
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have hc : conj w = (w.re : ℂ) - (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have key : ∀ x y : ℝ, (x : ℂ) * L 1 + (y : ℂ) * L I =
      (L 1 - I * L I) / 2 * ((x : ℂ) + (y : ℂ) * I) + (L 1 + I * L I) / 2 * ((x : ℂ) - (y : ℂ) * I) := by
    intro x y
    linear_combination ((y : ℂ) * L I) * I_sq
  rw [hL, hc]
  have := key w.re w.im
  rw [← hw] at this
  exact this

theorem norm_sq_real_linear (α β w : ℂ) :
    ‖α * w + β * conj w‖ ^ 2 = (‖α‖ ^ 2 + ‖β‖ ^ 2) * ‖w‖ ^ 2 + 2 * (α * conj β * w ^ 2).re := by
  simp only [Complex.sq_norm]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im, pow_two]
  ring

/-- Two complex numbers with the same modulus and the same real part are equal or conjugate. -/
theorem eq_or_conj_of_norm_re {u v : ℂ} (hn : ‖u‖ = ‖v‖) (hr : u.re = v.re) : v = u ∨ v = conj u := by
  have h2 : v.im ^ 2 = u.im ^ 2 := by
    have := congrArg (· ^ 2) hn
    simp only [Complex.sq_norm, normSq_apply] at this
    rw [hr] at this
    nlinarith [this]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · left; exact Complex.ext hr.symm h
  · right; exact Complex.ext (by simp [hr]) (by simp [h])

/-- On the unit circle, the function `x ↦ Re(c·x)` (with `c ≠ 0`) takes each value at most twice. -/
theorem three_values {c x y z : ℂ} (hc : c ≠ 0) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : (c * x).re = (c * y).re) (hxz : (c * x).re = (c * z).re) : x = y ∨ x = z ∨ y = z := by
  have nx : ‖c * x‖ = ‖c * y‖ := by rw [norm_mul, norm_mul, hx, hy]
  have nz : ‖c * x‖ = ‖c * z‖ := by rw [norm_mul, norm_mul, hx, hz]
  rcases eq_or_conj_of_norm_re nx hxy with h1 | h1 <;> rcases eq_or_conj_of_norm_re nz hxz with h2 | h2
  · left; exact (mul_left_cancel₀ hc h1).symm
  · left; exact (mul_left_cancel₀ hc h1).symm
  · right; left; exact (mul_left_cancel₀ hc h2).symm
  · right; right; exact mul_left_cancel₀ hc (h1.trans h2.symm)

/-- **The affine lemma.** The affine image `A` of a regular `N`-gon, with `N` odd and at most `(N−1)/2`
distances, is concyclic. -/
theorem affine_regular_concyclic (E : ℂ ≃ᵃ[ℝ] ℂ) {N : ℕ} (hN3 : 3 ≤ N) (hodd : N % 2 = 1) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (A : Finset ℂ) (hA : A = (range N).image (fun k => E (ζ ^ k)))
    (hD : 2 * numDistances A + 1 ≤ N) : ∃ o : ℂ, ∃ r : ℝ, ∀ z ∈ A, dist z o = r := by
  set Lm : ℂ →ₗ[ℝ] ℂ := (E : ℂ →ᵃ[ℝ] ℂ).linear
  set α : ℂ := (Lm 1 - I * Lm I) / 2
  set β : ℂ := (Lm 1 + I * Lm I) / 2
  have hdiff : ∀ a b : ℂ, E a - E b = α * (a - b) + β * conj (a - b) := by
    intro a b
    have h := (E : ℂ →ᵃ[ℝ] ℂ).linear_apply_vsub a b
    simp only [vsub_eq_sub, AffineEquiv.coe_toAffineMap] at h
    rw [← h]
    exact real_linear_complex Lm (a - b)
  have hN0 : N ≠ 0 := by omega
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0
  have hne1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hsub : ζ - 1 ≠ 0 := sub_ne_zero.2 hne1
  set c : ℂ := α * conj β * (ζ - 1) ^ 2 with hc_def
  -- the square of the sides
  have hside : ∀ k : ℕ, dist (E (ζ ^ (k + 1))) (E (ζ ^ k)) ^ 2 =
      (‖α‖ ^ 2 + ‖β‖ ^ 2) * ‖ζ - 1‖ ^ 2 + 2 * (c * (ζ ^ 2) ^ k).re := by
    intro k
    rw [Complex.dist_eq, hdiff, norm_sq_real_linear]
    have e1 : ζ ^ (k + 1) - ζ ^ k = ζ ^ k * (ζ - 1) := by ring
    have e2 : ‖ζ ^ k * (ζ - 1)‖ = ‖ζ - 1‖ := by rw [norm_mul, norm_pow, hnorm, one_pow, one_mul]
    rw [e1, e2]
    congr 3
    rw [hc_def]
    ring
  have hmemA : ∀ k : ℕ, E (ζ ^ k) ∈ A := by
    intro k
    rw [hA]
    refine mem_image.2 ⟨k % N, mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  by_cases hc0 : c = 0
  · -- the linear part is a similarity
    have hαβ : α * conj β = 0 := by
      have : α * conj β * (ζ - 1) ^ 2 = 0 := hc0
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hsub
    refine ⟨E 0, ‖α‖ + ‖β‖, fun z hz => ?_⟩
    rw [hA] at hz
    obtain ⟨k, _, rfl⟩ := mem_image.1 hz
    rw [Complex.dist_eq, hdiff, sub_zero]
    have hk : ‖ζ ^ k‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hk' : ‖conj (ζ ^ k)‖ = 1 := by rw [Complex.norm_conj, hk]
    rcases mul_eq_zero.1 hαβ with h | h
    · rw [h, zero_mul, zero_add, norm_mul, hk', mul_one, norm_zero, zero_add]
    · have hb : β = 0 := by simpa using h
      rw [hb, zero_mul, add_zero, norm_mul, hk, mul_one, norm_zero, add_zero]
  · exfalso
    -- the sides give at least (N+1)/2 distances
    set f : ℕ → ℝ := fun k => dist (E (ζ ^ (k + 1))) (E (ζ ^ k))
    have hmaps : ∀ k ∈ range N, f k ∈ distances A := by
      intro k _
      apply dist_mem (hmemA _) (hmemA _)
      intro h
      have h' := E.injective h
      have : ζ ^ k * (ζ - 1) = 0 := by rw [mul_sub, mul_one, ← pow_succ, h', sub_self]
      rcases mul_eq_zero.1 this with h0 | h0
      · exact (pow_ne_zero k (by intro e; rw [e, norm_zero] at hnorm; norm_num at hnorm)) h0
      · exact hsub h0
    have hprim2 : IsPrimitiveRoot (ζ ^ 2) N :=
      hζ.pow_of_coprime 2 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd))
    have hfib : ∀ d ∈ distances A, ((range N).filter fun k => f k = d).card ≤ 2 := by
      intro d _
      by_contra hcon
      push Not at hcon
      obtain ⟨k₁, h₁, k₂, h₂, k₃, h₃, h12, h13, h23⟩ := two_lt_card.1 hcon
      simp only [mem_filter, mem_range] at h₁ h₂ h₃
      have sq : ∀ i j : ℕ, f i = f j → (c * (ζ ^ 2) ^ i).re = (c * (ζ ^ 2) ^ j).re := by
        intro i j hij
        have := congrArg (· ^ 2) hij
        simp only [f, hside] at this
        linarith
      have n1 : ∀ i : ℕ, ‖(ζ ^ 2) ^ i‖ = 1 := by
        intro i; rw [norm_pow, norm_pow, hnorm, one_pow, one_pow]
      rcases three_values hc0 (n1 k₁) (n1 k₂) (n1 k₃) (sq _ _ (h₁.2.trans h₂.2.symm))
          (sq _ _ (h₁.2.trans h₃.2.symm)) with e | e | e
      · exact h12 (hprim2.pow_inj h₁.1 h₂.1 e)
      · exact h13 (hprim2.pow_inj h₁.1 h₃.1 e)
      · exact h23 (hprim2.pow_inj h₂.1 h₃.1 e)
    have hcount := card_le_mul_card_image_of_maps_to hmaps 2 hfib
    rw [card_range] at hcount
    unfold numDistances at hD
    omega

/-! ## The conditional chain -/

/-- **The Jamison hypothesis** (a classical theorem, used as an explicit hypothesis). -/
def JamisonHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 3 ≤ S.card → numDirections S = S.card →
    ∃ E : ℂ ≃ᵃ[ℝ] ℂ, ∃ ζ : ℂ, IsPrimitiveRoot ζ S.card ∧
      S.image planeToComplex = (range S.card).image (fun k => E (ζ ^ k))

/-- **The N directions hypothesis** (it is NOT proved): every odd equality configuration determines
exactly `N` directions. -/
def NDirectionsHypothesis : Prop :=
  ∀ S : Finset Plane, NoThreeCollinear S → 3 ≤ S.card → S.card = 2 * numDistances S + 1 →
    numDirections S = S.card

theorem jamison_concyclic (HJ : JamisonHypothesis) (S : Finset Plane) (hS : NoThreeCollinear S)
    (h3 : 3 ≤ S.card) (hcard : S.card = 2 * numDistances S + 1) (hν : numDirections S = S.card) :
    ∃ o : Plane, ∃ r : ℝ, ∀ x ∈ S, dist x o = r := by
  obtain ⟨E, ζ, hζ, himg⟩ := HJ S hS h3 hν
  have hdA : numDistances (S.image planeToComplex) = numDistances S := by
    unfold numDistances; rw [distances_image_isometry _ planeToComplex.isometry]
  obtain ⟨o, r, h⟩ := affine_regular_concyclic E h3 (by omega) hζ (S.image planeToComplex) himg
    (by rw [hdA]; omega)
  refine ⟨planeToComplex.symm o, r, fun x hx => ?_⟩
  have := h (planeToComplex x) (mem_image_of_mem _ hx)
  rw [← this, ← planeToComplex.dist_map x (planeToComplex.symm o), LinearIsometryEquiv.apply_symm_apply]

/-- In a concyclic set (with at least two points) every point is perfect. -/
theorem concyclic_perfect (S : Finset Plane) (o : Plane) (r : ℝ) (h : ∀ x ∈ S, dist x o = r)
    (h2 : 2 ≤ S.card) : ∀ p ∈ S, Perfect S p := by
  intro p hp
  have hpo : p ≠ o := by
    intro e
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by omega : 1 < S.card) p
    have h1 := h q hq
    have h0 := h p hp
    rw [e, dist_self] at h0
    rw [← h0, dist_eq_zero] at h1
    exact hqp (h1.trans e.symm)
  intro q₁ h₁ q₂ h₂ q₃ h₃ n₁ n₂ n₃ e12 e13
  by_cases hq : q₁ = q₂
  · left; exact hq
  · right
    rcases two_circles (o := o) (c := p) (r := r) (s := dist q₁ p) (Ne.symm hpo) hq (h q₁ h₁)
        (h q₂ h₂) (h q₃ h₃) rfl (by rw [dist_comm q₂ p, ← e12, dist_comm])
        (by rw [dist_comm q₃ p, ← e13, dist_comm]) with e | e
    · left; exact e.symm
    · right; exact e.symm

theorem directions_imply_three_perfect (HJ : JamisonHypothesis) (HN : NDirectionsHypothesis) :
    ThreePerfectHypothesis := by
  intro S hS h3 hcard
  obtain ⟨o, r, h⟩ := jamison_concyclic HJ S hS h3 hcard (HN S hS h3 hcard)
  have hp := concyclic_perfect S o r h (by omega)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (by omega : 2 < S.card)
  exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hp a ha, hp b hb, hp c hc⟩

/-- **The detour through directions.** Jamison (a classical hypothesis) + the `N` directions hypothesis ⇒ question (i). -/
theorem directions_imply_question1 (HJ : JamisonHypothesis) (HN : NDirectionsHypothesis) : Question1 :=
  deletion_reduction (directions_imply_three_perfect HJ HN)

end Erdos1082
