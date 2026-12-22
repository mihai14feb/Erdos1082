import Erdos1082.Basic
import Erdos1082.FreimanDifferences
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The Freiman step of Theorem B, in geometric form

Let `A` be a finite set of points on a circle with center `o` and radius `r > 0` (in `ℂ`), and `Θ` the set
of their angles as seen from `o` (in `Real.Angle`).

* `dist_on_circle`: `|zw|² = r²(2 − 2 cos(θ_z − θ_w))`, so the distance depends only on the difference of the angles;
* `card_angle_differences`: `|Θ − Θ| ≤ 2·D(A) + 1` (a nonzero difference gives a chord, and a chord comes from at most
  two differences, `φ` and `−φ`);
* `freiman_step_circle`: if `2(2D(A) + 1) < 3|A|`, then `Θ − Θ` is a subgroup `H` of `Real.Angle`,
  all the angles of `A` lie in a single coset of `H`, and every nonzero element of `H` gives a
  chord that is a distance of `A`;
* `freiman_step_plane`: the same statement for the points of a set `S` of `Plane` lying on a circle, with
  the hypothesis `2(2D(S) + 1) < 3|S ∩ circle|`;
* `concyclic_odd_is_regular`: a concyclic set with `2D+1` points and `D` distances is a regular polygon
  (the angles, measured from a fixed point, form exactly a subgroup with `2D+1` elements), without Altman.

This is step 1 of Theorem B (and of the variant B* from the fifth round). Without Zhou.
-/

open Finset Complex
open scoped Pointwise

namespace Erdos1082

open Classical

/-- The angle under which `z` is seen from `o`. -/
noncomputable def viewAngle (o z : ℂ) : Real.Angle := ((z - o).arg : Real.Angle)

/-- The square of the chord corresponding to the angle difference `φ` on a circle of radius `r`. -/
noncomputable def chordSq (r : ℝ) (φ : Real.Angle) : ℝ := r ^ 2 * (2 - 2 * φ.cos)

theorem norm_exp_sub_one_sq (x : ℝ) : ‖cexp (x * I) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem on_circle_exp {o z : ℂ} {r : ℝ} (hz : dist z o = r) :
    z - o = (r : ℂ) * cexp (((z - o).arg : ℂ) * I) := by
  have h := norm_mul_exp_arg_mul_I (z - o)
  rw [← Complex.dist_eq, hz] at h
  exact h.symm

theorem dist_on_circle {o z w : ℂ} {r : ℝ} (hz : dist z o = r) (hw : dist w o = r) :
    dist z w ^ 2 = chordSq r (viewAngle o z - viewAngle o w) := by
  have hz' := on_circle_exp hz
  have hw' := on_circle_exp hw
  set α := (z - o).arg
  set β := (w - o).arg
  have key : z - w = (r : ℂ) * cexp ((β : ℂ) * I) * (cexp (((α - β : ℝ) : ℂ) * I) - 1) := by
    have e : z - w = (z - o) - (w - o) := by ring
    rw [e, hz', hw']
    have h1 : cexp (((α - β : ℝ) : ℂ) * I) * cexp ((β : ℂ) * I) = cexp ((α : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (-(r : ℂ)) * h1
  rw [Complex.dist_eq, key, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, mul_pow,
    norm_exp_sub_one_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold chordSq viewAngle
  rw [← Real.Angle.coe_sub, Real.Angle.cos_coe]

theorem viewAngle_inj {o z w : ℂ} {r : ℝ} (hz : dist z o = r) (hw : dist w o = r)
    (h : viewAngle o z = viewAngle o w) : z = w := by
  have h' : (z - o).arg = (w - o).arg := arg_coe_angle_eq_iff.1 h
  have hz' := on_circle_exp hz
  have hw' := on_circle_exp hw
  rw [h'] at hz'
  have : z - o = w - o := hz'.trans hw'.symm
  linear_combination this

theorem chordSq_inj {r : ℝ} (hr : r ≠ 0) {φ ψ : Real.Angle} (h : chordSq r φ = chordSq r ψ) :
    φ = ψ ∨ φ = -ψ := by
  apply Real.Angle.cos_eq_iff_eq_or_eq_neg.1
  unfold chordSq at h
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have := mul_left_cancel₀ hr2 h
  linarith

/-- A nonzero difference of angles comes from a pair of distinct points and gives a distance. -/
theorem chordSq_is_distance {A : Finset ℂ} {o : ℂ} {r : ℝ} (hA : ∀ z ∈ A, dist z o = r) {φ : Real.Angle}
    (hφ : φ ∈ A.image (viewAngle o) - A.image (viewAngle o)) (h0 : φ ≠ 0) :
    chordSq r φ ∈ (distances A).image (fun d => d ^ 2) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.1 hφ
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
  have hne : z ≠ w := by
    rintro rfl
    exact h0 (sub_self _)
  exact mem_image.2 ⟨dist z w, dist_mem hz hw hne, dist_on_circle (hA z hz) (hA w hw)⟩

theorem card_angle_differences (A : Finset ℂ) (o : ℂ) (r : ℝ) (hr : 0 < r) (hA : ∀ z ∈ A, dist z o = r) :
    (A.image (viewAngle o) - A.image (viewAngle o)).card ≤ 2 * numDistances A + 1 := by
  classical
  set Θ := A.image (viewAngle o)
  set s := (Θ - Θ).erase 0
  set t := (distances A).image (fun d => d ^ 2)
  have hmaps : ∀ φ ∈ s, chordSq r φ ∈ t := by
    intro φ hφ
    exact chordSq_is_distance hA (mem_of_mem_erase hφ) (ne_of_mem_erase hφ)
  have hfib : ∀ b ∈ t, (s.filter fun φ => chordSq r φ = b).card ≤ 2 := by
    intro b _
    by_cases hne : (s.filter fun φ => chordSq r φ = b).Nonempty
    · obtain ⟨ψ, hψ⟩ := hne
      have hsub : (s.filter fun φ => chordSq r φ = b) ⊆ {ψ, -ψ} := by
        intro φ hφ
        have e1 := (mem_filter.1 hφ).2
        have e2 := (mem_filter.1 hψ).2
        rcases chordSq_inj hr.ne' (e1.trans e2.symm) with h | h <;> simp [h]
      calc (s.filter fun φ => chordSq r φ = b).card ≤ ({ψ, -ψ} : Finset Real.Angle).card :=
            card_le_card hsub
        _ ≤ 2 := card_le_two
    · rw [not_nonempty_iff_eq_empty.1 hne]
      simp
  have hs : s.card ≤ 2 * t.card := card_le_mul_card_image_of_maps_to hmaps 2 hfib
  have ht : t.card ≤ numDistances A := card_image_le
  have hins : Θ - Θ ⊆ insert 0 s := by
    intro φ hφ
    by_cases h0 : φ = 0
    · simp [h0]
    · exact mem_insert_of_mem (mem_erase.2 ⟨h0, hφ⟩)
  calc (Θ - Θ).card ≤ (insert 0 s).card := card_le_card hins
    _ ≤ s.card + 1 := card_insert_le _ _
    _ ≤ 2 * numDistances A + 1 := by omega

theorem card_angles (A : Finset ℂ) (o : ℂ) (r : ℝ) (hA : ∀ z ∈ A, dist z o = r) :
    (A.image (viewAngle o)).card = A.card := by
  apply card_image_of_injOn
  intro z hz w hw h
  exact viewAngle_inj (hA z hz) (hA w hw) h

/-- The Freiman step, geometric form: if `2(2D(A)+1) < 3|A|`, the differences of the angles form a
subgroup `H`; the angles of `A` lie in a coset of `H`; every nonzero element of `H` gives a chord
that is a distance of `A`; `|H| ≤ 2D(A)+1`. -/
theorem freiman_step_circle (A : Finset ℂ) (o : ℂ) (r : ℝ) (hr : 0 < r) (hA : ∀ z ∈ A, dist z o = r)
    (h : 2 * (2 * numDistances A + 1) < 3 * A.card) :
    ∃ H : AddSubgroup Real.Angle,
      (∀ φ, φ ∈ H ↔ φ ∈ A.image (viewAngle o) - A.image (viewAngle o)) ∧
      (∀ z ∈ A, ∀ w ∈ A, viewAngle o z - viewAngle o w ∈ H) ∧
      (∀ φ ∈ H, φ ≠ 0 → chordSq r φ ∈ (distances A).image (fun d => d ^ 2)) ∧
      (A.image (viewAngle o) - A.image (viewAngle o)).card ≤ 2 * numDistances A + 1 := by
  classical
  set Θ := A.image (viewAngle o)
  have hcard : (Θ - Θ).card ≤ 2 * numDistances A + 1 := card_angle_differences A o r hr hA
  have hΘ : Θ.card = A.card := card_angles A o r hA
  have hF : 2 * (Θ - Θ).card < 3 * Θ.card := by rw [hΘ]; omega
  have hne : Θ.Nonempty := by
    rw [← card_pos, hΘ]; omega
  refine ⟨diffSubgroup Θ hne hF, fun φ => mem_diffSubgroup Θ hne hF φ, ?_, ?_, hcard⟩
  · intro z hz w hw
    exact mem_diffSubgroup_coset Θ hne hF (mem_image_of_mem _ hw) (mem_image_of_mem _ hz)
  · intro φ hφ h0
    exact chordSq_is_distance hA ((mem_diffSubgroup Θ hne hF φ).1 hφ) h0

/-! ## Transfer to `Plane` -/

/-- The linear isometry `Plane ≃ ℂ`. -/
noncomputable def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem distances_image_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (hf : Isometry f) (A : Finset X) : distances (A.image f) = distances A := by
  classical
  have hinj := hf.injective
  ext d
  simp only [distances, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨y₁, y₂, ⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩, hne⟩, rfl⟩⟩
    refine ⟨x₁, x₂, ⟨hx₁, hx₂, fun h => hne (by rw [h])⟩, (hf.dist_eq x₁ x₂).symm⟩
  · rintro ⟨x₁, x₂, ⟨hx₁, hx₂, hne⟩, rfl⟩
    exact ⟨f x₁, f x₂, ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩, fun h => hne (hinj h)⟩, hf.dist_eq x₁ x₂⟩

theorem numDistances_mono {X : Type*} [MetricSpace X] {A B : Finset X} (h : A ⊆ B) :
    numDistances A ≤ numDistances B := by
  classical
  apply card_le_card
  intro d hd
  simp only [distances, mem_image, mem_offDiag, Prod.exists] at hd ⊢
  obtain ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩ := hd
  exact ⟨x, y, ⟨h hx, h hy, hne⟩, rfl⟩

/-- The Freiman step for a set `S` of the plane and a circle with center `o` and radius `r > 0`: if the circle contains
`a` points of `S` and `2(2D(S)+1) < 3a`, then the angles of these points (seen from `o`, via the isometry with
`ℂ`) have their differences in a subgroup `H` of at most `2D(S)+1` elements, and every nonzero element of `H`
gives a chord that is a distance of `S`. -/
theorem freiman_step_plane (S : Finset Plane) (o : Plane) (r : ℝ) (hr : 0 < r)
    (h : 2 * (2 * numDistances S + 1) < 3 * (S.filter fun x => dist x o = r).card) :
    ∃ H : AddSubgroup Real.Angle,
      (∀ x ∈ S, ∀ y ∈ S, dist x o = r → dist y o = r →
        viewAngle (planeToComplex o) (planeToComplex x) - viewAngle (planeToComplex o) (planeToComplex y) ∈ H) ∧
      (∀ φ ∈ H, φ ≠ 0 → ∃ d ∈ distances S, chordSq r φ = d ^ 2) ∧
      (∃ T : Finset Real.Angle, (∀ φ, φ ∈ H ↔ φ ∈ T) ∧ T.card ≤ 2 * numDistances S + 1) := by
  classical
  set C := S.filter fun x => dist x o = r
  set A := C.image planeToComplex
  have hiso : Isometry planeToComplex := planeToComplex.isometry
  have hdA : distances A = distances C := distances_image_isometry _ hiso C
  have hnA : numDistances A = numDistances C := by unfold numDistances; rw [hdA]
  have hCS : numDistances C ≤ numDistances S := numDistances_mono (filter_subset _ _)
  have hcardA : A.card = C.card := card_image_of_injective _ hiso.injective
  have hA : ∀ z ∈ A, dist z (planeToComplex o) = r := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    rw [hiso.dist_eq]
    exact (mem_filter.1 hx).2
  have h' : 2 * (2 * numDistances A + 1) < 3 * A.card := by rw [hnA, hcardA]; omega
  obtain ⟨H, hH, hcl, hco, hcard⟩ := freiman_step_circle A (planeToComplex o) r hr hA h'
  refine ⟨H, ?_, ?_, ⟨_, hH, by omega⟩⟩
  · intro x hx y hy hxo hyo
    exact hcl _ (mem_image_of_mem _ (mem_filter.2 ⟨hx, hxo⟩)) _
      (mem_image_of_mem _ (mem_filter.2 ⟨hy, hyo⟩))
  · intro φ hφ h0
    obtain ⟨d, hd, hd2⟩ := mem_image.1 (hco φ hφ h0)
    rw [hdA] at hd
    refine ⟨d, ?_, hd2.symm⟩
    simp only [distances, mem_image, mem_offDiag, Prod.exists] at hd ⊢
    obtain ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩ := hd
    exact ⟨x, y, ⟨(mem_filter.1 hx).1, (mem_filter.1 hy).1, hne⟩, rfl⟩


/-- The angle under which a point `x` of the plane is seen from `o` (via the isometry with `ℂ`). -/
noncomputable def viewAnglePlane (o x : Plane) : Real.Angle := viewAngle (planeToComplex o) (planeToComplex x)

/-- A concyclic configuration with `2D+1` points and `D` distances is a regular polygon: the angles of
the points, measured from a fixed point `x₀`, form exactly a subgroup `H` of `Real.Angle` with
`2D+1` elements. Without Altman and without Zhou (only the Freiman step); it does not even require “no three collinear”. -/
theorem concyclic_odd_is_regular (S : Finset Plane) (o : Plane) (r : ℝ) (hr : 0 < r)
    (hS : ∀ x ∈ S, dist x o = r) (hN : S.card = 2 * numDistances S + 1) {x₀ : Plane} (hx₀ : x₀ ∈ S) :
    ∃ H : AddSubgroup Real.Angle,
      (∀ φ, φ ∈ H ↔ ∃ x ∈ S, viewAnglePlane o x - viewAnglePlane o x₀ = φ) ∧
      (∃ T : Finset Real.Angle, (∀ φ, φ ∈ H ↔ φ ∈ T) ∧ T.card = S.card) := by
  classical
  have hf : (S.filter fun x => dist x o = r) = S := filter_true_of_mem hS
  have h : 2 * (2 * numDistances S + 1) < 3 * (S.filter fun x => dist x o = r).card := by
    rw [hf]; omega
  obtain ⟨H, hcl, _, T, hT, hTc⟩ := freiman_step_plane S o r hr h
  set f : Plane → Real.Angle := fun x => viewAnglePlane o x - viewAnglePlane o x₀
  have hmaps : ∀ x ∈ S, f x ∈ T := fun x hx => (hT _).1 (hcl x hx x₀ hx₀ (hS x hx) (hS x₀ hx₀))
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have e : viewAnglePlane o x = viewAnglePlane o y := by
      have := hxy; simp only [f, sub_left_inj] at this; exact this
    have hx' : dist (planeToComplex x) (planeToComplex o) = r := by rw [planeToComplex.isometry.dist_eq]; exact hS x hx
    have hy' : dist (planeToComplex y) (planeToComplex o) = r := by rw [planeToComplex.isometry.dist_eq]; exact hS y hy
    exact planeToComplex.injective (viewAngle_inj hx' hy' e)
  have hsub : S.image f ⊆ T := by
    intro φ hφ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hφ
    exact hmaps x hx
  have hcard_img : (S.image f).card = S.card := card_image_of_injOn hinj
  have hTeq : S.image f = T := eq_of_subset_of_card_le hsub (by rw [hcard_img]; omega)
  refine ⟨H, ?_, T, hT, by rw [← hTeq, hcard_img]⟩
  intro φ
  rw [hT, ← hTeq, mem_image]

end Erdos1082
