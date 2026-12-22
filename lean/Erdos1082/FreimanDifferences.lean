import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

/-!
# Small difference set ⇒ subgroup (transfer from additive combinatorics)

An elementary Freiman-type lemma, valid in any abelian group (in particular in the circle group
`AddCircle`, where Theorem B uses it for the points of a set lying on a circle):

* `half_translate`: if `2|A - A| < 3|A|`, then for any `a, b ∈ A` more than half of the
  points of `A` remain in `A` after translation by `a - b`;
* `sub_set_closed`: under the same conditions `A - A` is closed under addition;
* `diffSubgroup`: hence `A - A` is a subgroup, and `A` lies in a single coset of it (`mem_diffSubgroup_coset`).

No connection with Zhou's notes; Mathlib has the version for `A + A` (`invMulSubgroup`), but not
the one for `A - A` used here.
-/

open Finset
open scoped Pointwise

namespace Erdos1082

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem half_translate (A : Finset G) (h : 2 * (A - A).card < 3 * A.card) {a b : G}
    (ha : a ∈ A) (hb : b ∈ A) :
    A.card < 2 * (A.filter fun s => s + (a - b) ∈ A).card := by
  set Ia := A.image (fun x => x - a) with hIa_def
  set Ib := A.image (fun x => x - b) with hIb_def
  have hIa : Ia.card = A.card := card_image_of_injective _ (sub_left_injective)
  have hIb : Ib.card = A.card := card_image_of_injective _ (sub_left_injective)
  have hU : Ia ∪ Ib ⊆ A - A := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact sub_mem_sub hx ha
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact sub_mem_sub hx hb
  have h1 := card_union_add_card_inter Ia Ib
  have h2 := card_le_card hU
  have hinj : (Ia ∩ Ib).card ≤ (A.filter fun s => s + (a - b) ∈ A).card := by
    refine card_le_card_of_injOn (fun t => t + b) ?_ ?_
    · intro t ht
      have ht' : t ∈ Ia ∩ Ib := by simpa using ht
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (mem_inter.1 ht').1
      obtain ⟨y, hy, hyt⟩ := mem_image.1 (mem_inter.1 ht').2
      have e1 : t + b = y := by rw [← hyt]; abel
      have e2 : t + b + (a - b) = x := by rw [← hxt]; abel
      simp only [coe_filter, Set.mem_ofPred_eq]
      rw [e1]
      refine ⟨hy, ?_⟩
      rw [← e1, e2]
      exact hx
    · intro t₁ _ t₂ _ he
      exact add_right_cancel he
  omega

theorem sub_set_closed (A : Finset G) (h : 2 * (A - A).card < 3 * A.card) {u v : G}
    (hu : u ∈ A - A) (hv : v ∈ A - A) : u + v ∈ A - A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hu
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.1 hv
  have h1 := half_translate A h ha hb
  have h2 := half_translate A h hd hc
  set X := A.filter fun s => s + (a - b) ∈ A
  set Y := A.filter fun s => s + (d - c) ∈ A
  have h3 := card_union_add_card_inter X Y
  have h4 : (X ∪ Y).card ≤ A.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  obtain ⟨s, hs⟩ : (X ∩ Y).Nonempty := card_pos.1 (by omega)
  have hs1 := (mem_filter.1 (mem_inter.1 hs).1).2
  have hs2 := (mem_filter.1 (mem_inter.1 hs).2).2
  exact mem_sub.2 ⟨s + (a - b), hs1, s + (d - c), hs2, by abel⟩

/-- `A - A` as a subgroup, when `2|A - A| < 3|A|`. -/
def diffSubgroup (A : Finset G) (hA : A.Nonempty) (h : 2 * (A - A).card < 3 * A.card) :
    AddSubgroup G where
  carrier := ↑(A - A)
  zero_mem' := by
    obtain ⟨a, ha⟩ := hA
    exact mem_coe.2 (mem_sub.2 ⟨a, ha, a, ha, sub_self a⟩)
  add_mem' := fun hu hv => mem_coe.2 (sub_set_closed A h (mem_coe.1 hu) (mem_coe.1 hv))
  neg_mem' := by
    intro u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 (mem_coe.1 hu)
    exact mem_coe.2 (mem_sub.2 ⟨b, hb, a, ha, by abel⟩)

theorem mem_diffSubgroup (A : Finset G) (hA : A.Nonempty) (h : 2 * (A - A).card < 3 * A.card)
    (u : G) : u ∈ diffSubgroup A hA h ↔ u ∈ A - A := Iff.rfl

/-- `A` lies in a single coset of the subgroup `A - A`: `x - a ∈ A - A` for any `x, a ∈ A`. -/
theorem mem_diffSubgroup_coset (A : Finset G) (hA : A.Nonempty) (h : 2 * (A - A).card < 3 * A.card)
    {a x : G} (ha : a ∈ A) (hx : x ∈ A) : x - a ∈ diffSubgroup A hA h :=
  sub_mem_sub hx ha

end Erdos1082
