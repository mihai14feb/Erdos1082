/-
Two facts underlying the extension searches in the audit for n ≤ 19 (`docs/NOTES.md`, section 10.4):
a new point is determined by the squared distances (the “spokes”) to three non-collinear anchors, and these
satisfy a polynomial identity (the vanishing of the Cayley–Menger determinant for four points in the plane).
-/
import Erdos1082.Basic

namespace Erdos1082

/-- The squared distance in coordinates. -/
theorem dist_sq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The three spokes identity. With U = |pq|², V = |pr|², Z = |qr|², W = U + V − Z, H = 4UV − W²
(16 times the squared area) and the spokes a, y, z of x to p, q, r, for A = U + a − y and B = V + a − z we have
V·A² + U·B² − W·A·B = H·a. This is the consistency test used in `code/extend12.py`. -/
theorem three_spokes (p q r x : Plane) :
    dist p r ^ 2 * (dist p q ^ 2 + dist x p ^ 2 - dist x q ^ 2) ^ 2
      + dist p q ^ 2 * (dist p r ^ 2 + dist x p ^ 2 - dist x r ^ 2) ^ 2
      - (dist p q ^ 2 + dist p r ^ 2 - dist q r ^ 2) * (dist p q ^ 2 + dist x p ^ 2 - dist x q ^ 2)
          * (dist p r ^ 2 + dist x p ^ 2 - dist x r ^ 2)
      = (4 * dist p q ^ 2 * dist p r ^ 2 - (dist p q ^ 2 + dist p r ^ 2 - dist q r ^ 2) ^ 2)
          * dist x p ^ 2 := by
  simp only [dist_sq_coords]
  ring

/-- Three spokes to non-collinear anchors determine the point. -/
theorem three_spokes_unique (p q r x x' : Plane)
    (hnc : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0)
    (hp : dist x p = dist x' p) (hq : dist x q = dist x' q) (hr : dist x r = dist x' r) :
    x = x' := by
  have hp2 : dist x p ^ 2 = dist x' p ^ 2 := by rw [hp]
  have hq2 : dist x q ^ 2 = dist x' q ^ 2 := by rw [hq]
  have hr2 : dist x r ^ 2 = dist x' r ^ 2 := by rw [hr]
  simp only [dist_sq_coords] at hp2 hq2 hr2
  have h0 : (x 0 - x' 0) * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
    linear_combination (-(r 1 - p 1) / 2) * hq2 + ((r 1 - p 1) / 2) * hp2
      + ((q 1 - p 1) / 2) * hr2 - ((q 1 - p 1) / 2) * hp2
  have h1 : (x 1 - x' 1) * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
    linear_combination (-(q 0 - p 0) / 2) * hr2 + ((q 0 - p 0) / 2) * hp2
      + ((r 0 - p 0) / 2) * hq2 - ((r 0 - p 0) / 2) * hp2
  have e0 : x 0 = x' 0 := by
    have := (mul_eq_zero.mp h0).resolve_right hnc
    linarith
  have e1 : x 1 = x' 1 := by
    have := (mul_eq_zero.mp h1).resolve_right hnc
    linarith
  ext i
  fin_cases i
  · exact e0
  · exact e1

end Erdos1082
