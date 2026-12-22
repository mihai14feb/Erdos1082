import Erdos1082.Diameter

/-!
# Parity of the diameter graph

* `diameters_cross`: two diameters with no common endpoint cannot have the endpoints of one strictly on
  the same side of the line of the other.
* `diameter_parity`: if in a set with no three collinear points every point is the endpoint of
  exactly two diameters, then the number of points is odd.
-/

open Finset

namespace Erdos1082

theorem cr_swap (p q r : Plane) : cr q p r = -cr p q r := by unfold cr; ring

/-- If `cr a b x = 0` and `a ≠ b`, the three points are collinear. -/
theorem collinear_of_cr {a b x : Plane} (hab : a ≠ b) (h : cr a b x = 0) :
    Collinear ℝ {a, b, x} := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; linarith [hcon.1]
    · simp only [Fin.mk_one]; linarith [hcon.2]
  unfold cr at h
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · exact ⟨0, by rw [hp]; simp⟩
  · exact ⟨1, by rw [hp]; simp⟩
  · rw [hp]
    rcases hne with h0 | h1
    · have e0 : (x 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) = x 0 - a 0 := div_mul_cancel₀ _ h0
      have e1 : (x 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = x 1 - a 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff h0]; linarith
      refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        linarith
      · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        linarith
    · have e1 : (x 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) = x 1 - a 1 := div_mul_cancel₀ _ h1
      have e0 : (x 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) = x 0 - a 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff h1]; linarith
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        linarith
      · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        linarith

/-- The mirrored variant of the lemma `far_apart`. -/
theorem far_apart' {p q r s : Plane} {Δ : ℝ} (hΔ : 0 < Δ) (h1 : dist p q = Δ) (h2 : dist p r = Δ)
    (h3 : dist q s = Δ) (hr : 0 < cr p q r) (hs : 0 < cr q p s) : Δ < dist r s := by
  have e1 := dist_sq p q
  have e2 := dist_sq p r
  have e3 := dist_sq q s
  have e4 := dist_sq r s
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  unfold cr at hr hs
  have := algebra_far (a := q 0 - p 0) (b := -(q 1 - p 1)) (c := r 0 - p 0)
    (d := -(r 1 - p 1)) (e := s 0 - q 0) (f := -(s 1 - q 1)) (T := Δ ^ 2)
    (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3]; ring) (by nlinarith) (by nlinarith)
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [e4]
  refine this.trans_eq ?_
  ring

theorem crossing_algebra_aux {T x1 y1 x2 y2 : ℝ} (hT : 0 < T)
    (h1 : x1 ^ 2 + y1 ^ 2 ≤ 2 * T * x1) (h1' : x1 ^ 2 + y1 ^ 2 ≤ T ^ 2)
    (h2 : x2 ^ 2 + y2 ^ 2 ≤ T ^ 2) (h2' : x2 ^ 2 + y2 ^ 2 ≤ 2 * T * x2)
    (hy1 : 0 < y1) (hy : y1 ≤ y2) (hd : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = T ^ 2) : False := by
  have hy1sq : 0 < y1 ^ 2 := pow_pos hy1 2
  have hx1 : 0 < x1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hT.le (by linarith : 0 ≤ -x1), sq_nonneg x1]
  have hx1T : x1 ≤ T := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (by linarith : 0 < x1 - T) (by linarith : 0 < x1 + T)]
  have hyy : 0 < y1 * (2 * y2 - y1) := mul_pos hy1 (by linarith)
  rcases le_or_gt x1 (2 * x2) with hc | hc
  · have h3 : 0 ≤ x1 * (2 * x2 - x1) := mul_nonneg hx1.le (by linarith)
    nlinarith
  · have h3 : 0 ≤ (T - x1) * (T + x1 - 2 * x2) := mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem crossing_algebra {T x1 y1 x2 y2 : ℝ} (hT : 0 < T)
    (h1 : x1 ^ 2 + y1 ^ 2 ≤ 2 * T * x1) (h1' : x1 ^ 2 + y1 ^ 2 ≤ T ^ 2)
    (h2' : x2 ^ 2 + y2 ^ 2 ≤ 2 * T * x2) (h2 : x2 ^ 2 + y2 ^ 2 ≤ T ^ 2)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hd : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = T ^ 2) : False := by
  rcases le_total y1 y2 with h | h
  · exact crossing_algebra_aux hT h1 h1' h2 h2' hy1 h hd
  · exact crossing_algebra_aux hT h2' h2 h1' h1 hy2 h (by rw [← hd]; ring)

theorem crossing_algebra_coord {a b c1 c2 d1 d2 T : ℝ} (hT : 0 < T) (hab : a ^ 2 + b ^ 2 = T)
    (hAC : c1 ^ 2 + c2 ^ 2 ≤ T) (hAD : d1 ^ 2 + d2 ^ 2 ≤ T)
    (hBC : (c1 - a) ^ 2 + (c2 - b) ^ 2 ≤ T) (hBD : (d1 - a) ^ 2 + (d2 - b) ^ 2 ≤ T)
    (hCD : (d1 - c1) ^ 2 + (d2 - c2) ^ 2 = T)
    (hC : 0 < a * c2 - b * c1) (hD : 0 < a * d2 - b * d1) : False := by
  have k1 : 0 ≤ T * (2 * (a * c1 + b * c2) - (c1 ^ 2 + c2 ^ 2)) :=
    mul_nonneg hT.le (by nlinarith)
  have k2 : 0 ≤ T * (T - (c1 ^ 2 + c2 ^ 2)) := mul_nonneg hT.le (by linarith)
  have k3 : 0 ≤ T * (2 * (a * d1 + b * d2) - (d1 ^ 2 + d2 ^ 2)) :=
    mul_nonneg hT.le (by nlinarith)
  have k4 : 0 ≤ T * (T - (d1 ^ 2 + d2 ^ 2)) := mul_nonneg hT.le (by linarith)
  have i1 : (a * c1 + b * c2) ^ 2 + (a * c2 - b * c1) ^ 2 = T * (c1 ^ 2 + c2 ^ 2) := by
    rw [← hab]; ring
  have i2 : (a * d1 + b * d2) ^ 2 + (a * d2 - b * d1) ^ 2 = T * (d1 ^ 2 + d2 ^ 2) := by
    rw [← hab]; ring
  have i3 : (a * c1 + b * c2 - (a * d1 + b * d2)) ^ 2 +
      (a * c2 - b * c1 - (a * d2 - b * d1)) ^ 2 = T ^ 2 := by
    have e : (a * c1 + b * c2 - (a * d1 + b * d2)) ^ 2 +
        (a * c2 - b * c1 - (a * d2 - b * d1)) ^ 2 =
        (a ^ 2 + b ^ 2) * ((d1 - c1) ^ 2 + (d2 - c2) ^ 2) := by ring
    rw [e, hab, hCD]; ring
  exact crossing_algebra hT (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    hC hD i3

/-- Two diameters `AB` and `CD` with no common endpoint: `C` and `D` cannot be strictly on the same side of
the line `AB` (the "on the left" variant). -/
theorem diameters_cross {A B C D : Plane} {Δ : ℝ} (hΔ : 0 < Δ) (hAB : dist A B = Δ)
    (hCD : dist C D = Δ) (hAC : dist A C ≤ Δ) (hAD : dist A D ≤ Δ) (hBC : dist B C ≤ Δ)
    (hBD : dist B D ≤ Δ) (hC : 0 < cr A B C) (hD : 0 < cr A B D) : False := by
  have eAB := dist_sq A B
  have eCD := dist_sq C D
  have sAC := pow_le_pow_left₀ dist_nonneg hAC 2
  have sAD := pow_le_pow_left₀ dist_nonneg hAD 2
  have sBC := pow_le_pow_left₀ dist_nonneg hBC 2
  have sBD := pow_le_pow_left₀ dist_nonneg hBD 2
  rw [dist_sq] at sAC sAD sBC sBD
  rw [hAB] at eAB
  rw [hCD] at eCD
  unfold cr at hC hD
  exact crossing_algebra_coord (a := B 0 - A 0) (b := B 1 - A 1) (c1 := C 0 - A 0)
    (c2 := C 1 - A 1) (d1 := D 0 - A 0) (d2 := D 1 - A 1) (T := Δ ^ 2) (pow_pos hΔ 2)
    eAB.symm sAC sAD (by nlinarith [sBC]) (by nlinarith [sBD]) (by rw [eCD]; ring) hC hD

/-- The "on the right" variant. -/
theorem diameters_cross' {A B C D : Plane} {Δ : ℝ} (hΔ : 0 < Δ) (hAB : dist A B = Δ)
    (hCD : dist C D = Δ) (hAC : dist A C ≤ Δ) (hAD : dist A D ≤ Δ) (hBC : dist B C ≤ Δ)
    (hBD : dist B D ≤ Δ) (hC : cr A B C < 0) (hD : cr A B D < 0) : False :=
  diameters_cross hΔ (by rw [dist_comm]; exact hAB) hCD hBC hBD hAC hAD
    (by rw [cr_swap]; linarith) (by rw [cr_swap]; linarith)

theorem sign_aux1 {x y a : ℝ} (h1 : x * a < 0) (h2 : x * y < 0) : 0 < y * a := by
  have h3 : 0 < (x * a) * (x * y) := mul_pos_of_neg_of_neg h1 h2
  have h4 : 0 ≤ x ^ 2 := sq_nonneg x
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg h4 (by linarith : 0 ≤ -(y * a))]

theorem sign_aux2 {y z a : ℝ} (h1 : 0 < y * a) (h2 : y * z < 0) : z * a < 0 := by
  have h3 : (y * a) * (y * z) < 0 := mul_neg_of_pos_of_neg h1 h2
  have h4 : 0 ≤ y ^ 2 := sq_nonneg y
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg h4 hcon]

/-- **Parity.** In a set with no three collinear points, with maximum distance `Δ`, if every
point is the endpoint of exactly two diameters, the number of points is odd. -/
theorem diameter_parity (Q : Finset Plane) (hc : NoThreeCollinear Q) (hne : Q.Nonempty)
    (Δ : ℝ) (hΔ : 0 < Δ) (hmax : ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≤ Δ)
    (hdeg : ∀ p ∈ Q, (Q.filter fun q => dist p q = Δ).card = 2) : ¬ Even Q.card := by
  classical
  obtain ⟨A, hA⟩ := hne
  -- neighbors of A: B and A'
  obtain ⟨B, A', hBA', hNA⟩ := card_eq_two.1 (hdeg A hA)
  have hBm : B ∈ Q.filter fun q => dist A q = Δ := by rw [hNA]; simp
  have hA'm : A' ∈ Q.filter fun q => dist A q = Δ := by rw [hNA]; simp
  obtain ⟨hB, hdAB⟩ := mem_filter.1 hBm
  obtain ⟨hA', hdAA'⟩ := mem_filter.1 hA'm
  have hAB : A ≠ B := fun e => by rw [← e, dist_self] at hdAB; linarith
  have hAA' : A ≠ A' := fun e => by rw [← e, dist_self] at hdAA'; linarith
  have hNA' : ∀ X ∈ Q, dist A X = Δ → X = B ∨ X = A' := by
    intro X hX hd
    have : X ∈ Q.filter fun q => dist A q = Δ := mem_filter.2 ⟨hX, hd⟩
    rw [hNA] at this
    simpa using this
  -- neighbors of B: A and B'
  have hAm : A ∈ Q.filter fun q => dist B q = Δ :=
    mem_filter.2 ⟨hA, by rw [dist_comm]; exact hdAB⟩
  obtain ⟨B', hB'A, hNB⟩ : ∃ B', B' ≠ A ∧ (Q.filter fun q => dist B q = Δ) = {A, B'} := by
    obtain ⟨u, w, huw, hN⟩ := card_eq_two.1 (hdeg B hB)
    rw [hN] at hAm
    simp only [mem_insert, mem_singleton] at hAm
    rcases hAm with e | e
    · exact ⟨w, fun h => huw (e.symm.trans h.symm), by rw [hN, e]⟩
    · exact ⟨u, fun h => huw (h.trans e), by rw [hN, e, pair_comm]⟩
  have hB'm : B' ∈ Q.filter fun q => dist B q = Δ := by rw [hNB]; simp
  obtain ⟨hB', hdBB'⟩ := mem_filter.1 hB'm
  have hBB' : B ≠ B' := fun e => by rw [← e, dist_self] at hdBB'; linarith
  have hNB' : ∀ X ∈ Q, dist B X = Δ → X = A ∨ X = B' := by
    intro X hX hd
    have : X ∈ Q.filter fun q => dist B q = Δ := mem_filter.2 ⟨hX, hd⟩
    rw [hNB] at this
    simpa using this
  -- the side of the line AB
  have hσ : ∀ X ∈ Q, X ≠ A → X ≠ B → cr A B X ≠ 0 := fun X hX hXA hXB h0 =>
    hc A hA B hB X hX hAB (Ne.symm hXA) (Ne.symm hXB) (collinear_of_cr hAB h0)
  have hσA' := hσ A' hA' (Ne.symm hAA') (Ne.symm hBA')
  have hσB' := hσ B' hB' hB'A (Ne.symm hBB')
  -- A' and B' are on the same side
  have hP1 : 0 < cr A B B' * cr A B A' := by
    rcases lt_or_gt_of_ne hσA' with ha | ha <;> rcases lt_or_gt_of_ne hσB' with hb | hb
    · exact mul_pos_of_neg_of_neg hb ha
    · exact absurd (hmax A' hA' B' hB') (not_le.2 (far_apart hΔ hdAB hdAA' hdBB' ha
        (by rw [cr_swap]; linarith)))
    · exact absurd (hmax A' hA' B' hB') (not_le.2 (far_apart' hΔ hdAB hdAA' hdBB' ha
        (by rw [cr_swap]; linarith)))
    · exact mul_pos hb ha
  -- the two sides
  set Q₀ := (Q.erase A).erase B with hQ₀
  set S' := Q₀.filter fun X => 0 < cr A B X * cr A B A' with hS'
  set S := Q₀.filter fun X => ¬ 0 < cr A B X * cr A B A' with hS
  have hQ₀mem : ∀ X, X ∈ Q₀ ↔ X ∈ Q ∧ X ≠ A ∧ X ≠ B := by
    intro X
    simp only [hQ₀, mem_erase]
    tauto
  have hcard0 : Q₀.card + 2 = Q.card := by
    have h1 : (Q.erase A).card + 1 = Q.card := card_erase_add_one hA
    have h2 : Q₀.card + 1 = (Q.erase A).card :=
      card_erase_add_one (mem_erase.2 ⟨Ne.symm hAB, hB⟩)
    omega
  have hsplit : S'.card + S.card = Q₀.card := card_filter_add_card_filter_not _
  have hSmem : ∀ X, X ∈ S ↔ X ∈ Q ∧ X ≠ A ∧ X ≠ B ∧ cr A B X * cr A B A' < 0 := by
    intro X
    rw [hS, mem_filter, hQ₀mem]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h2, h3, lt_of_le_of_ne (not_lt.1 h4) ?_⟩
      exact mul_ne_zero (hσ X h1 h2 h3) hσA'
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, not_lt.2 h4.le⟩
  have hS'mem : ∀ X, X ∈ S' ↔ X ∈ Q ∧ X ≠ A ∧ X ≠ B ∧ 0 < cr A B X * cr A B A' := by
    intro X
    rw [hS', mem_filter, hQ₀mem]
    tauto
  have hA'S' : A' ∈ S' := (hS'mem A').2 ⟨hA', Ne.symm hAA', Ne.symm hBA',
    mul_self_pos.2 hσA'⟩
  have hB'S' : B' ∈ S' := (hS'mem B').2 ⟨hB', hB'A, Ne.symm hBB', hP1⟩
  -- a diameter that does not touch A or B has its endpoints on opposite sides
  have hP2 : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ A → X ≠ B → Y ≠ A → Y ≠ B → dist X Y = Δ →
      cr A B X * cr A B Y < 0 := by
    intro X hX Y hY hXA hXB hYA hYB hd
    have sx := hσ X hX hXA hXB
    have sy := hσ Y hY hYA hYB
    rcases lt_or_gt_of_ne sx with hx | hx <;> rcases lt_or_gt_of_ne sy with hy | hy
    · exact (diameters_cross' hΔ hdAB hd (hmax A hA X hX) (hmax A hA Y hY)
        (hmax B hB X hX) (hmax B hB Y hY) hx hy).elim
    · exact mul_neg_of_neg_of_pos hx hy
    · exact mul_neg_of_pos_of_neg hx hy
    · exact (diameters_cross hΔ hdAB hd (hmax A hA X hX) (hmax A hA Y hY)
        (hmax B hB X hX) (hmax B hB Y hY) hx hy).elim
  -- the neighbors of a point of S are in S'
  have hF1 : ∀ X ∈ S, ∀ Y ∈ Q, dist X Y = Δ → Y ∈ S' := by
    intro X hX Y hY hd
    obtain ⟨hXQ, hXA, hXB, hXs⟩ := (hSmem X).1 hX
    have hYA : Y ≠ A := by
      rintro rfl
      rcases hNA' X hXQ (by rw [dist_comm]; exact hd) with e | e
      · exact hXB e
      · rw [e] at hXs
        exact absurd hXs (not_lt.2 (mul_self_nonneg _))
    have hYB : Y ≠ B := by
      rintro rfl
      rcases hNB' X hXQ (by rw [dist_comm]; exact hd) with e | e
      · exact hXA e
      · rw [e] at hXs
        linarith
    exact (hS'mem Y).2 ⟨hY, hYA, hYB, sign_aux1 hXs (hP2 X hXQ Y hY hXA hXB hYA hYB hd)⟩
  -- the neighbors of a point of S', apart from A and B, are in S
  have hF2 : ∀ Y ∈ S', ∀ Z ∈ Q, dist Y Z = Δ → Z ≠ A → Z ≠ B → Z ∈ S := by
    intro Y hY Z hZ hd hZA hZB
    obtain ⟨hYQ, hYA, hYB, hYs⟩ := (hS'mem Y).1 hY
    exact (hSmem Z).2 ⟨hZ, hZA, hZB, sign_aux2 hYs (hP2 Y hYQ Z hZ hYA hYB hZA hZB hd)⟩
  -- counting
  have E1 : ∑ X ∈ S, (S'.filter fun Y => dist X Y = Δ).card =
      ∑ Y ∈ S', (S.filter fun X => dist X Y = Δ).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have L1 : ∀ X ∈ S, (S'.filter fun Y => dist X Y = Δ).card = 2 := by
    intro X hX
    have hXQ := ((hSmem X).1 hX).1
    have e : (S'.filter fun Y => dist X Y = Δ) = Q.filter fun q => dist X q = Δ := by
      ext Y
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨((hS'mem Y).1 h1).1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hF1 X hX Y h1 h2, h2⟩
    rw [e]
    exact hdeg X hXQ
  have E3 : ∑ Y ∈ S', (({A, B} : Finset Plane).filter fun Z => dist Y Z = Δ).card =
      ∑ Z ∈ ({A, B} : Finset Plane), (S'.filter fun Y => dist Y Z = Δ).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have L3a : (S'.filter fun Y => dist Y A = Δ) = {A'} := by
    ext Y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hYQ, -, hYB, -⟩ := (hS'mem Y).1 h1
      rcases hNA' Y hYQ (by rw [dist_comm]; exact h2) with e | e
      · exact absurd e hYB
      · exact e
    · rintro rfl
      exact ⟨hA'S', by rw [dist_comm]; exact hdAA'⟩
  have L3b : (S'.filter fun Y => dist Y B = Δ) = {B'} := by
    ext Y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hYQ, hYA, -, -⟩ := (hS'mem Y).1 h1
      rcases hNB' Y hYQ (by rw [dist_comm]; exact h2) with e | e
      · exact absurd e hYA
      · exact e
    · rintro rfl
      exact ⟨hB'S', by rw [dist_comm]; exact hdBB'⟩
  have L2 : ∀ Y ∈ S', (S.filter fun X => dist X Y = Δ).card +
      (({A, B} : Finset Plane).filter fun Z => dist Y Z = Δ).card = 2 := by
    intro Y hY
    have hYQ := ((hS'mem Y).1 hY).1
    have hdj : Disjoint (S.filter fun X => dist X Y = Δ)
        (({A, B} : Finset Plane).filter fun Z => dist Y Z = Δ) := by
      refine disjoint_left.2 fun Z h1 h2 => ?_
      obtain ⟨-, hZA, hZB, -⟩ := (hSmem Z).1 (mem_filter.1 h1).1
      have := (mem_filter.1 h2).1
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e
      exacts [hZA e, hZB e]
    have e : (S.filter fun X => dist X Y = Δ) ∪
        (({A, B} : Finset Plane).filter fun Z => dist Y Z = Δ) =
        Q.filter fun q => dist Y q = Δ := by
      ext Z
      simp only [mem_union, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨((hSmem Z).1 h1).1, by rw [dist_comm]; exact h2⟩
        · rcases h1 with h1 | h1
          · rw [h1]; exact ⟨hA, by rw [← h1]; exact h2⟩
          · rw [h1]; exact ⟨hB, by rw [← h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hZA : Z = A
        · exact Or.inr ⟨Or.inl hZA, h2⟩
        by_cases hZB : Z = B
        · exact Or.inr ⟨Or.inr hZB, h2⟩
        exact Or.inl ⟨hF2 Y hY Z h1 h2 hZA hZB, by rw [dist_comm]; exact h2⟩
    rw [← card_union_of_disjoint hdj, e]
    exact hdeg Y hYQ
  have T1 : ∑ X ∈ S, (S'.filter fun Y => dist X Y = Δ).card = 2 * S.card := by
    rw [sum_congr rfl L1, sum_const, smul_eq_mul, mul_comm]
  have T2 : ∑ Y ∈ S', (S.filter fun X => dist X Y = Δ).card +
      ∑ Y ∈ S', (({A, B} : Finset Plane).filter fun Z => dist Y Z = Δ).card = 2 * S'.card := by
    rw [← sum_add_distrib, sum_congr rfl L2, sum_const, smul_eq_mul, mul_comm]
  have T3 : ∑ Z ∈ ({A, B} : Finset Plane), (S'.filter fun Y => dist Y Z = Δ).card = 2 := by
    rw [sum_pair hAB, L3a, L3b]
    simp
  rintro ⟨m, hm⟩
  omega

end Erdos1082
