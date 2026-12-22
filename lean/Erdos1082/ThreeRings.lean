import Erdos1082.Polygons

/-!
# Three aligned concentric regular polygons have three collinear points

The rings are `a·ζ^j`, `b·ζ^j`, `c·ζ^j`. Two rings are “aligned” if they have a common axis of symmetry,
that is, `conj(conj a · b) = conj a · b · ζ^i` for some `i` (equal phases or phases offset by half a step;
this is exactly the negation of the generic phase in `two_polygons_generic`).
If the three rings are pairwise aligned and have different radii, there are three collinear points.
So a search with three or more concentric polygons must also use generic phases.
-/

open Finset ComplexConjugate

namespace Erdos1082

/-- The vertices of the regular polygon `a·ζ^j`. -/
noncomputable def ringSet (N : ℕ) (ζ a : ℂ) : Finset ℂ := by
  classical
  exact (range N).image fun j => a * ζ ^ j

/-- The rings of `a` and `b` have a common axis of symmetry. -/
def Aligned (ζ a b : ℂ) : Prop := ∃ i : ℕ, conj (conj a * b) = conj a * b * ζ ^ i

theorem mem_ringSet {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (a : ℂ) (m : ℕ) :
    a * ζ ^ m ∈ ringSet N ζ a := by
  classical
  refine mem_image.2 ⟨m % N, mem_range.2 (Nat.mod_lt _ hN), ?_⟩
  have h : ζ ^ (m % N) = ζ ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  simp only [h]

theorem collinear_through_center {a x y z : ℂ} (hx : ∃ t : ℝ, x = t * a) (hy : ∃ t : ℝ, y = t * a)
    (hz : ∃ t : ℝ, z = t * a) : Collinear ℝ ({x, y, z} : Set ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, a, ?_⟩
  rintro p (rfl | rfl | rfl)
  · obtain ⟨t, ht⟩ := hx; exact ⟨t, by simpa using ht⟩
  · obtain ⟨t, ht⟩ := hy; exact ⟨t, by simpa using ht⟩
  · obtain ⟨t, ht⟩ := hz; exact ⟨t, by simpa using ht⟩

/-- Even exponent: a vertex of `b` lies on the line through the center and `a`. -/
theorem vertex_on_axis {N : ℕ} (hN : 0 < N) {ζ a b : ℂ} (hζ : IsPrimitiveRoot ζ N) (ha : a ≠ 0)
    (m : ℕ) (h : conj (conj a * b) = conj a * b * ζ ^ (2 * m)) : ∃ t : ℝ, b * ζ ^ m = t * a := by
  have hz : conj ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hN.ne']; simp
  have hm : conj ζ ^ m * ζ ^ m = 1 := by rw [← mul_pow, hz, one_pow]
  have hreal : conj (conj a * (b * ζ ^ m)) = conj a * (b * ζ ^ m) := by
    calc conj (conj a * (b * ζ ^ m)) = conj (conj a * b) * conj ζ ^ m := by
          rw [← mul_assoc, map_mul _ (conj a * b), map_pow]
      _ = conj a * b * ζ ^ m * (conj ζ ^ m * ζ ^ m) := by rw [h, two_mul, pow_add]; ring
      _ = conj a * (b * ζ ^ m) := by rw [hm]; ring
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hreal
  have hn : (Complex.normSq a : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.2 ha).ne'
  refine ⟨r / Complex.normSq a, ?_⟩
  have h2 : (Complex.normSq a : ℂ) * (b * ζ ^ m) = r * a := by
    rw [← hr, Complex.normSq_eq_conj_mul_self]; ring
  push_cast
  field_simp
  linear_combination h2

theorem norm_vertex {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (a : ℂ) (m : ℕ) :
    ‖a * ζ ^ m‖ = ‖a‖ := by
  rw [norm_mul, norm_pow, hζ.norm'_eq_one hN.ne', one_pow, mul_one]

/-- `N` even and even exponent: `a`, `-a` and a vertex of `b` are collinear. -/
theorem collinear_even {N : ℕ} (hN : 0 < N) (hpar : Even N) {ζ a b : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (ha : a ≠ 0) (hab : ‖a‖ ≠ ‖b‖) (m : ℕ)
    (h : conj (conj a * b) = conj a * b * ζ ^ (2 * m)) :
    ∃ x ∈ ringSet N ζ a, ∃ y ∈ ringSet N ζ a, ∃ z ∈ ringSet N ζ b,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Collinear ℝ ({x, y, z} : Set ℂ) := by
  obtain ⟨k, hk⟩ := hpar
  have hneg : ζ ^ k = -1 := by
    have h1 : ζ ^ k * ζ ^ k = 1 := by rw [← pow_add, ← hk, hζ.pow_eq_one]
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · have := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one k h2)
      omega
    · exact h2
  refine ⟨a * ζ ^ 0, mem_ringSet hN hζ a 0, a * ζ ^ k, mem_ringSet hN hζ a k, b * ζ ^ m,
    mem_ringSet hN hζ b m, ?_, ?_, ?_, ?_⟩
  · rw [hneg, pow_zero, mul_one, mul_neg_one]
    exact fun e => ha (self_eq_neg.1 e)
  · intro e
    exact hab (by rw [← norm_vertex hN hζ a 0, e, norm_vertex hN hζ b m])
  · intro e
    exact hab (by rw [← norm_vertex hN hζ a k, e, norm_vertex hN hζ b m])
  · refine collinear_through_center (a := a) ⟨1, by simp⟩ ⟨-1, by rw [hneg]; simp⟩
      (vertex_on_axis hN hζ ha m h)

/-- Three rings with different radii, pairwise aligned, contain three collinear points. -/
theorem three_aligned_rings {N : ℕ} (hN : 0 < N) {ζ a b c : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ‖a‖ ≠ ‖b‖) (hac : ‖a‖ ≠ ‖c‖) (hbc : ‖b‖ ≠ ‖c‖)
    (h1 : Aligned ζ a b) (h2 : Aligned ζ a c) (h3 : Aligned ζ b c) :
    ∃ x ∈ ringSet N ζ a ∪ ringSet N ζ b ∪ ringSet N ζ c, ∃ y ∈ ringSet N ζ a ∪ ringSet N ζ b ∪ ringSet N ζ c,
      ∃ z ∈ ringSet N ζ a ∪ ringSet N ζ b ∪ ringSet N ζ c,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Collinear ℝ ({x, y, z} : Set ℂ) := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨k, hk⟩ := h3
  have sa : ∀ {x}, x ∈ ringSet N ζ a → x ∈ ringSet N ζ a ∪ ringSet N ζ b ∪ ringSet N ζ c :=
    fun h => mem_union_left _ (mem_union_left _ h)
  have sb : ∀ {x}, x ∈ ringSet N ζ b → x ∈ ringSet N ζ a ∪ ringSet N ζ b ∪ ringSet N ζ c :=
    fun h => mem_union_left _ (mem_union_right _ h)
  have sc : ∀ {x}, x ∈ ringSet N ζ c → x ∈ ringSet N ζ a ∪ ringSet N ζ b ∪ ringSet N ζ c :=
    fun h => mem_union_right _ h
  rcases Nat.even_or_odd N with hpar | himp
  · -- `N` even: among `i`, `j`, `k` at least one is even
    have hz : ζ ^ j = ζ ^ (i + k) := by
      have ha' : conj a ≠ 0 := (map_ne_zero _).2 ha
      have hu : conj a * b * (conj a * c) ≠ 0 := by positivity
      refine mul_left_cancel₀ hu ?_
      simp only [map_mul, Complex.conj_conj] at hi hj hk
      calc conj a * b * (conj a * c) * ζ ^ j = conj a * b * (conj a * c * ζ ^ j) := by ring
        _ = conj a * a * (b * conj c) := by rw [← hj]; ring
        _ = conj a * a * (conj b * c * ζ ^ k) := by rw [hk]
        _ = conj a * c * ζ ^ k * (a * conj b) := by ring
        _ = conj a * b * (conj a * c) * ζ ^ (i + k) := by rw [hi, pow_add]; ring
    have hmod : j % 2 = (i + k) % 2 := by
      have h1 : j ≡ i + k [MOD N] := by
        rw [hζ.eq_orderOf]; exact (hζ.isOfFinOrder hN.ne').pow_eq_pow_iff_modEq.1 hz
      exact h1.of_dvd hpar.two_dvd
    have hcase : i % 2 = 0 ∨ j % 2 = 0 ∨ k % 2 = 0 := by omega
    rcases hcase with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m := ⟨i / 2, by omega⟩
      obtain ⟨x, hx, y, hy, z, hz, hh⟩ := collinear_even hN hpar hζ ha hab m hi
      exact ⟨x, sa hx, y, sa hy, z, sb hz, hh⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      obtain ⟨x, hx, y, hy, z, hz, hh⟩ := collinear_even hN hpar hζ ha hac m hj
      exact ⟨x, sa hx, y, sa hy, z, sc hz, hh⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      obtain ⟨x, hx, y, hy, z, hz, hh⟩ := collinear_even hN hpar hζ hb hbc m hk
      exact ⟨x, sb hx, y, sb hy, z, sc hz, hh⟩
  · -- `N` odd: on the line through the center and `a` there is a vertex of each ring
    have hfix : ∀ i : ℕ, ∃ m : ℕ, ζ ^ i = ζ ^ (2 * m) := by
      intro i
      rcases Nat.even_or_odd i with h | h
      · obtain ⟨m, rfl⟩ := h
        exact ⟨m, by rw [two_mul]⟩
      · obtain ⟨m, hm⟩ := h.add_odd himp
        exact ⟨m, by rw [two_mul, ← hm, pow_add, hζ.pow_eq_one, mul_one]⟩
    obtain ⟨m, hm⟩ := hfix i
    obtain ⟨l, hl⟩ := hfix j
    rw [hm] at hi
    rw [hl] at hj
    refine ⟨a * ζ ^ 0, sa (mem_ringSet hN hζ a 0), b * ζ ^ m, sb (mem_ringSet hN hζ b m), c * ζ ^ l,
      sc (mem_ringSet hN hζ c l), ?_, ?_, ?_, ?_⟩
    · intro e
      exact hab (by rw [← norm_vertex hN hζ a 0, e, norm_vertex hN hζ b m])
    · intro e
      exact hac (by rw [← norm_vertex hN hζ a 0, e, norm_vertex hN hζ c l])
    · intro e
      exact hbc (by rw [← norm_vertex hN hζ b m, e, norm_vertex hN hζ c l])
    · exact collinear_through_center (a := a) ⟨1, by simp⟩ (vertex_on_axis hN hζ ha m hi)
        (vertex_on_axis hN hζ ha l hj)

end Erdos1082
