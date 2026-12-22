import Erdos1082.H1Concyclic

/-!
# No deletion of a minimal counterexample is in convex position (conditional on Altman)

External result used as an explicit hypothesis (it is NOT proved here and does NOT come from Zhou):
for odd `n`, a convex `n`-gon with exactly `⌊n/2⌋` distances is regular (Altman; the characterization
of equality is attributed to Altman/Fishburn). Here only the consequence “concyclic” is used.

Combined with `deletion_not_concyclic` (without Zhou), it follows that no deletion `P ∖ {q}` of a set
with no three collinear and with `2D+2` points, which is an odd equality configuration, is in convex
position.
-/

open Finset

namespace Erdos1082

/-- Convex position: no point is in the convex hull of the others. -/
def InConvexPosition (S : Finset Plane) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set Plane)

/-- Altman–Fishburn for odd `n`, weak form (external hypothesis, NOT proved here):
a set in convex position with `2D+1` points and `D` distances is concyclic. -/
def AltmanOddHypothesis : Prop :=
  ∀ S : Finset Plane, InConvexPosition S → S.card = 2 * numDistances S + 1 →
    ∃ o : Plane, ∃ r : ℝ, ∀ x ∈ S, dist x o = r

theorem deletion_not_convex (H : AltmanOddHypothesis) (P : Finset Plane) (hP : NoThreeCollinear P)
    (hcard : P.card = 2 * numDistances P + 2) {q : Plane} (hq : q ∈ P)
    (hQ : (P.erase q).card = 2 * numDistances (P.erase q) + 1) : ¬ InConvexPosition (P.erase q) := by
  intro hconv
  obtain ⟨o, r, hr⟩ := H _ hconv hQ
  exact deletion_not_concyclic P hP hcard hq hQ o r hr

/-- Consequence: under the Altman hypothesis, if every minimal counterexample had a deletion in convex
position, question (i) would be true. -/
theorem convex_deletion_implies_question1 (H : AltmanOddHypothesis)
    (Hc : ∀ P : Finset Plane, NoThreeCollinear P → P.card = 2 * numDistances P + 2 →
      (∀ q ∈ P, (P.erase q).card = 2 * numDistances (P.erase q) + 1) →
      ∃ q ∈ P, InConvexPosition (P.erase q)) : Question1 := by
  by_contra hcon
  obtain ⟨P, hP, hcard, hst⟩ := minimal_counterexample_full hcon
  obtain ⟨q, hq, hconv⟩ := Hc P hP hcard hst
  exact deletion_not_convex H P hP hcard hq (hst q hq) hconv

end Erdos1082
