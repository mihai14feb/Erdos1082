import Erdos1082.Basic

/-!
# Exact checker, with proven correctness

A candidate is a finite set of points with coordinates in a commutative ring `R` with decidable
equality, embedded injectively into `ℝ`. The check is purely algebraic (no approximations), and the theorem
`checker_sound` says that an accepted candidate really does refute question (i).
-/

open Finset

namespace Erdos1082

section
variable {R : Type*} [CommRing R] [DecidableEq R]

/-- The squared distance. -/
def d2 (p q : R × R) : R := (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- Twice the signed area of the triangle. -/
def twiceArea (p q r : R × R) : R := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The exact number of distances (via their squares). -/
def numSqDist (L : Finset (R × R)) : ℕ := (L.offDiag.image fun p => d2 p.1 p.2).card

/-- No collinear triple, algebraic test. -/
def noThreeLine (L : Finset (R × R)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p ≠ q → p ≠ r → q ≠ r → twiceArea p q r ≠ 0

instance (L : Finset (R × R)) : Decidable (noThreeLine L) := by unfold noThreeLine; infer_instance

/-- The complete test for a counterexample. -/
def accepts (L : Finset (R × R)) : Prop := noThreeLine L ∧ numSqDist L < L.card / 2

instance (L : Finset (R × R)) : Decidable (accepts L) := by unfold accepts; infer_instance

variable (φ : R →+* ℝ) (hφ : Function.Injective φ)

/-- The point of the plane with the given coordinates. -/
noncomputable def toPoint (p : R × R) : Plane := !₂[φ p.1, φ p.2]

include hφ in
omit [DecidableEq R] in
theorem toPoint_injective : Function.Injective (toPoint φ) := by
  intro p q h
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [toPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (hφ h0) (hφ h1)

/-- The set in the plane associated with the candidate. -/
noncomputable def inPlane (L : Finset (R × R)) : Finset Plane := L.map ⟨toPoint φ, toPoint_injective φ hφ⟩

omit [DecidableEq R] in
theorem dist_toPoint (p q : R × R) : dist (toPoint φ p) (toPoint φ q) = Real.sqrt (φ (d2 p q)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [toPoint, Fin.sum_univ_two, Real.dist_eq, sq_abs, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, d2, map_add, map_mul, map_sub]
  ring

omit [DecidableEq R] in
theorem d2_nonneg (p q : R × R) : 0 ≤ φ (d2 p q) := by
  simp only [d2, map_add, map_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The algebraic number of distances equals the geometric one. -/
theorem numDistances_inPlane (L : Finset (R × R)) : numDistances (inPlane φ hφ L) = numSqDist L := by
  classical
  have h : distances (inPlane φ hφ L) =
      (L.offDiag.image fun p => d2 p.1 p.2).image fun x => Real.sqrt (φ x) := by
    ext r
    constructor
    · intro hr
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hr
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.1 hxy
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
      exact mem_image.2 ⟨d2 p q, mem_image.2 ⟨(p, q), mem_offDiag.2 ⟨hp, hq,
        fun e => hne (congrArg (toPoint φ) e)⟩, rfl⟩, (dist_toPoint φ p q).symm⟩
    · intro hr
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hx
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
      exact mem_image.2 ⟨(toPoint φ p, toPoint φ q), mem_offDiag.2 ⟨mem_map.2 ⟨p, hp, rfl⟩,
        mem_map.2 ⟨q, hq, rfl⟩, fun e => hne (toPoint_injective φ hφ e)⟩, dist_toPoint φ p q⟩
  rw [numDistances, h, numSqDist]
  refine card_image_of_injOn fun x hx y hy hxy => ?_
  obtain ⟨p, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨q, _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  exact hφ ((Real.sqrt_inj (d2_nonneg φ _ _) (d2_nonneg φ _ _)).1 hxy)

omit [DecidableEq R] in
/-- Collinearity implies that `twiceArea` is zero. -/
theorem twiceArea_zero_of_collinear (p q r : R × R)
    (h : Collinear ℝ {toPoint φ p, toPoint φ q, toPoint φ r}) : φ (twiceArea p q r) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := toPoint φ p) (by simp)).1 h
  obtain ⟨s, hs⟩ := hv (toPoint φ q) (by simp)
  obtain ⟨t, ht⟩ := hv (toPoint φ r) (by simp)
  have hs0 := congrArg (fun v : Plane => v 0) hs
  have hs1 := congrArg (fun v : Plane => v 1) hs
  have ht0 := congrArg (fun v : Plane => v 0) ht
  have ht1 := congrArg (fun v : Plane => v 1) ht
  simp only [toPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vadd_eq_add,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs0 hs1 ht0 ht1
  simp only [twiceArea, map_sub, map_mul]
  rw [hs0, hs1, ht0, ht1]
  ring

theorem noThreeLine_inPlane (L : Finset (R × R)) (h : noThreeLine L) :
    NoThreeCollinear (inPlane φ hφ L) := by
  intro a ha b hb c hc hab hac hbc hcol
  simp only [inPlane, mem_map, Function.Embedding.coeFn_mk] at ha hb hc
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  obtain ⟨r, hr, rfl⟩ := hc
  refine h p hp q hq r hr (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
    (fun e => hbc (by rw [e])) (hφ ?_)
  rw [twiceArea_zero_of_collinear φ p q r hcol, map_zero]

include φ hφ in
/-- Soundness of the checker: an accepted candidate refutes question (i). -/
theorem checker_sound (L : Finset (R × R)) (h : accepts L) : ¬ Question1 := by
  intro hI
  have h1 := hI (inPlane φ hφ L) (noThreeLine_inPlane φ hφ L h.1)
  rw [numDistances_inPlane, inPlane, card_map] at h1
  exact absurd h.2 (not_lt.2 h1)

end

/-! ### Positive control: Harborth's configuration, exactly, in `ℤ[√3]` -/

/-- The embedding `ℤ[√3] → ℝ`. -/
noncomputable def φ3 : ℤ√3 →+* ℝ := Zsqrtd.toReal (by norm_num : (0 : ℤ) ≤ 3)

theorem φ3_injective : Function.Injective φ3 := by
  refine Zsqrtd.toReal_injective _ fun n h => ?_
  have h1 : n < 2 := by nlinarith
  have h2 : -2 < n := by nlinarith
  interval_cases n <;> omega

/-- Two concentric squares offset by 45°, large radius/small radius `= (1+√3)/√2`. -/
def H8 : Finset (ℤ√3 × ℤ√3) :=
  {(⟨2, 1⟩, ⟨1, 0⟩), (⟨-1, 0⟩, ⟨2, 1⟩), (⟨-2, -1⟩, ⟨-1, 0⟩), (⟨1, 0⟩, ⟨-2, -1⟩),
   (⟨1, 0⟩, ⟨0, 1⟩), (⟨0, -1⟩, ⟨1, 0⟩), (⟨-1, 0⟩, ⟨0, -1⟩), (⟨0, 1⟩, ⟨-1, 0⟩)}

theorem H8_card : H8.card = 8 := by decide +kernel
theorem H8_numSqDist : numSqDist H8 = 4 := by decide +kernel
theorem H8_noThreeLine : noThreeLine H8 := by decide +kernel

/-- Harborth: 8 points in the plane, no three collinear, with exactly 4 distances (equality in question (i)). -/
theorem harborth : ∃ A : Finset Plane, A.card = 8 ∧ NoThreeCollinear A ∧ numDistances A = 4 :=
  ⟨inPlane φ3 φ3_injective H8, by rw [inPlane, card_map, H8_card],
    noThreeLine_inPlane _ _ _ H8_noThreeLine, by rw [numDistances_inPlane, H8_numSqDist]⟩

/-- From each point of `H8` only 3 distances are seen: question (ii) has a negative answer. -/
theorem H8_from_each_point :
    ∀ p ∈ H8, ((H8.erase p).image (d2 p)).card = 3 := by decide +kernel

/-- Negative control: the checker does not accept `H8` as a counterexample to (i). -/
theorem H8_not_accepted : ¬ accepts H8 := by decide +kernel

end Erdos1082
