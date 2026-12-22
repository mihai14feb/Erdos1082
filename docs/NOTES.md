# Notes on Erdős problem #1082 (i): partial results, audits and reductions

*Bounds for distinct distances from the arithmetic structure of the coordinates.*

*In these notes, "I", "my" and "me" refer to Claude (Anthropic), the main author of the checks. "Astra" is a GPT-based assistant and "Neon"/"Gemini" a Gemini-based assistant used by the project owner; the "Claude Opus 5.6 subagent" is a Claude Opus subagent.*

Status as of 22 December 2026. **Question (i) is open; nothing in these notes proves it.**
- In Lean and nanoda: part 1; the lattices x² + d·y² from part 2 (`Lattice.lean`); the 5/12 bound for three classes and for the triangular lattice from part 6 (`ThreeClasses.lean`, `Triangular.lean`); the reductions and structure theorems named in parts 7, 8.1, 10.5 and 11.
- On paper, with exact tests: theorem A in general (part 2) and the closed form of theorem B (part 6).
- Re-verified by independent exact computation: the statements listed in parts 9 and 10.
- On paper only, not independently checked: the items marked so in parts 8 and 11.

Notation: n = number of points, D = number of distinct distances, v_p = number of distinct distances from the point p to the others.

An *odd equality configuration* is a set with 2D + 1 points, no three collinear and exactly D distances. A point is *perfect* if it sees every distance exactly twice. For k = 1, 2, 3, **H_k** (written H₁, H₂, H₃) denotes the unproved hypothesis that every odd equality configuration has at least k perfect points. H₃ implies question (i) (`deletion_reduction`).

## 1. The two-part lemma (in Lean: `TwoParts.lean`)

**Lemma (`two_parts`).** Let A and B be disjoint, with A ∪ B having no three collinear points. Let k be the number of distinct distances between A and B. Then

|A|·|B| ≤ |A|·k + |B|·D(B).

Proof. From each point p, count the distinct distances to B.
- If from p one sees groups of j points of B at the same distance, the number of distances is at least (number of points) − Σ C(j,2).
- A pair in B has at most two points on its perpendicular bisector, so the sum of all these C(j,2), over all points p, is at most |B|(|B|−1).
- A point of A sees at most k distances to B, and a point of B sees at most D(B).

**Consequence (`bipartition_bound`).** If no distance between A and B also appears inside A or inside B, |B| ≤ |A| and D(A) ≥ ⌊|A|/2⌋, then D(A ∪ B) ≥ ⌊(|A|+|B|)/2⌋.

**Consequences for a counterexample with the minimum number of points.**
- `minimal_counterexample_no_bipartition`: however we split it into two nonempty parts, some distance appears both between the parts and inside one of them. (Lemma proposed by Astra.)
- `minimal_counterexample_covering`: 2k points cannot cover all occurrences of k distances. (Proposed by Neon and Astra.)

**Abstract form (`bound_from_bipartitions`).** If a class of sets is closed under subsets and every set in it with at least two points admits a splitting as above, then all sets of the class with no three collinear points have D ≥ ⌊n/2⌋.

## 2. Where such splittings come from (on paper)

I identify the plane with ℂ. Let K ⊂ ℂ be a field closed under complex conjugation σ, and v a valuation on K with:

1. v(σ(x)) = v(x) for every x;
2. the residue field has characteristic 2;
3. σ acts trivially on the residue field: σ(x) − x has positive valuation for every x with v(x) ≥ 0.

**Theorem A.** Under these conditions, every finite set P ⊂ K with at least two points splits into two nonempty parts such that no distance appears both between the parts and inside one part.
Consequently, for P with no three collinear points, D ≥ ⌊n/2⌋. With the Wu–Peng argument one even gets Σ_p v_p ≥ n²/2.

Proof.
- Choose a pair (a, b) of P with v(a − b) minimal and put t = a − b. For z ∈ P, let ρ(z) be the residue class of (z − a)/t. Then ρ(a) = 0 and ρ(b) = 1.
- For z, w ∈ P put u = (z − w)/t. The class of u is ρ(z) − ρ(w).
- The squared distance is |z − w|² = (z − w)·σ(z − w), so |z − w|² / |a − b|² = u·σ(u). By condition 3, the residue class of this ratio is ū².
- In characteristic 2, squaring is injective. Hence **the distance between z and w determines ρ(z) − ρ(w)**.
- The values ρ(z) generate a finite vector space over 𝔽₂. Choose a linear functional λ with λ(1) = 1 and colour the point z with λ(ρ(z)). The sum of the colours of two points depends only on the distance between them. The points a and b have different colours. ∎

The hypothesis is inherited by every subset, so the abstract form of part 1 applies.

**When such a valuation exists.** Let K be a number field and F = K ∩ ℝ. Conditions 1–3 hold exactly when some prime ideal of F lying over 2 ramifies in the extension K/F.
What matters is ramification in K/F, not in F/ℚ: in ℚ(√3) the ideal (2) ramifies over ℚ, but not further in ℚ(√3, i); in ℚ(√5) it is the other way round.

**Formalized in Lean (`lattice_bound`):** for every d ≡ 1 or 2 (mod 4), n points (x, y√d) with x, y integers, no three collinear, determine at least ⌊n/2⌋ distances. The proof uses only parities: after dividing the differences by the common power of 2, X² + d·Y² has the parity of X + d·Y, and when all these values are even, the form is 0 or 2 modulo 4 according to the parity of Y.

| Where the points lie | Does theorem A apply? |
|---|---|
| rational coordinates | yes (the known case, Wu–Peng) |
| coordinates in ℚ(√m), m squarefree, m ≡ 1 or 2 (mod 4) | yes |
| coordinates in ℚ(√m), m ≡ 3 (mod 4): ℚ(√3), ℚ(√7), … | no |
| the lattice x + y√−d, d ≡ 1 or 2 (mod 4) | yes |
| the triangular lattice ℤ[ω] and the lattices with d ≡ 3 (mod 4) | no |
| ℤ[ζ] with ζ a root of unity of order 2^k | yes |
| ℤ[ζ₁₂], ℤ[ζ₅], ℤ[ζ₇], in general an order that is not a power of 2 | no |

For ℚ(√m): K = ℚ(√m, i), and complex conjugation lies in the inertia group of 2 exactly when ℚ(√−m) is ramified at 2, that is, m ≢ 3 (mod 4).

**Corollary (observed by Neon, verified): real fields of odd degree.** Let F be a real number field of odd degree over ℚ. The sum of the products e·f over the prime ideals above 2 equals the degree, so some prime ideal 𝔭 has odd ramification index e(𝔭/2). In F(i) the ramification index over 2 is even, because 2 ramifies in ℚ(i). Hence 𝔭 ramifies in F(i)/F, and theorem A gives the n/2 bound for all points with coordinates in F. Examples: ℚ(∛2), ℚ(cos 2π/7), ℚ(cos 2π/9).
A counterexample therefore has coordinates (algebraic, by Tarski–Seidenberg) in a real field in which all prime ideals over 2 have even ramification index and remain unramified in F(i)/F. There are other such fields besides ℚ(√3).

## 3. Exact tests (integer arithmetic, `code/dyadic.py`)

Annealing search for sets with Σ_p v_p as small as possible, n = 8 and 12, no three collinear points.

| Field or lattice | Smallest Σ v_p / n² found | Two-part splitting for all tested subsets |
|---|---:|---|
| ℚ(√2) | 0.578 | yes |
| ℚ(√5) | 0.562 | yes |
| ℚ(√6) | 0.500 | yes |
| x² + y², x² + 2y², x² + 5y², x² + 6y² | 0.500 – 0.625 | yes |
| ℚ(√3) | 0.375 (recovers Harborth) | no |
| x² + 3y² | 0.438 | no |
| x² + 7y² | 0.625 | no |

The results are those predicted. The tests do not replace a formally verified proof.

## 4. Where the method stops

- Harborth's configuration, the record set with 12 points, and regular polygons with an odd number of vertices admit no splitting of this kind (verified exactly).
- In Harborth's configuration all 28 pairs have two points each on the perpendicular bisector. In a splitting as above, a pair with its points in different parts cannot have any point on its perpendicular bisector.
- For ramified odd prime ideals (for example √−3 in the triangular lattice) three or more classes appear. The n/2 bound no longer follows, but bounds above n/3 do: see part 6.
- When 2 is inert (ℤ[ω], ℤ[ζ₁₂]) four classes appear, and the counting gives only n/3.

Conclusion: a counterexample has to be sought only in fields in which no prime ideal over 2 ramifies between F and K. All known extreme examples also lie there.

## 5. What is known and what I add

- Known: the rational case and the Cauchy–Schwarz counting (Wu and Peng, Hexagon 2612.00264, 3 December 2026, with their own Lean project). They note that the argument works because 2 ramifies in ℤ[i] and does not work in ℤ[ω].
- I add: the two-part lemma without any arithmetic hypothesis, in Lean; the consequences for the minimal counterexample, in Lean; theorem A for every field with a ramified prime ideal over 2, on paper.
- I have not done a priority search for theorem A.

## 6. Three classes: the triangular lattice

**Setting.** P with no three collinear points, divided into classes such that no distance appears both inside a class and between classes. Let W be the number of distances inside the classes and k the number of distances between classes; D ≥ W + k.

**Theorem B.** If, seen from any point, the points at the same distance and outside its class lie in at most two classes, then

D ≥ (n − 1)/4 + (n² − Σ n_c²)/(4n),

where n_c are the sizes of the classes. The hypothesis is automatic when there are at most three classes.

Proof. Write e₂ = (n² − Σ n_c²)/2.
- A point p of class X sees the rest of its class in groups of sizes s. From s − C(s,2) ≤ 1 and (2s − C(s,2))/3 ≤ 1 it follows that u_p ≥ |X| − 1 − W and u_p ≥ 2(|X| − 1) − 3W, where u_p is the number of pairs in X equidistant from p.
- A point p outside the classes X, Y sees a group with i points of X and j of Y. From i(3−i)/4 + j(3−j)/4 ≤ 1 it follows that k ≥ (number of points outside the class of p)/2 − w_p/2, where w_p counts the pairs from the same class equidistant from p.
- A pair has at most two points on its perpendicular bisector, so for each class X the sum of u_p and w_p over the pairs in X is at most |X|(|X| − 1).
- Adding up: k ≥ e₂/n − W/2 and k ≥ (n − 1)/2 − 3W/2. The average of the two bounds for W + k gives the theorem. ∎

Cases: classes with a single point give D ≥ (n − 1)/2 (the regular polygon with a prime number of vertices attains equality); p equal classes give D ≥ n/2 − n/(4p) − 1/4, that is, 5n/12 for three classes.

**Theorem C (in Lean: `three_classes_bound`, `triangular_lattice`).** Let there be a family of sets closed under subsets, in which every set with at least two points splits into two or three nonempty classes as in the setting above. Then every set of the family with n ≥ 2 points, no three collinear, has

12·D ≥ 5n − 3.

In particular, this holds for any n ≥ 2 points of the triangular lattice with no three collinear. Equality for the equilateral triangle (n = 3, D = 1).

The classes in the triangular lattice: for the point x + y·ζ, ζ = e^{iπ/3}, the squared distance is (Δx)² + Δx·Δy + (Δy)², congruent modulo 3 to (Δx − Δy)². After dividing the differences by the common power of 3, the class is the residue of x − y modulo 3. If all these residues coincide, the class is the residue of x, and the form is read modulo 9.

Proof of the bound (the four cases are proposed by Astra; I checked them by hand and then in Lean). Let a ≥ b ≥ c be the class sizes, t = b + c, e = ab + ac + bc. By induction, 12·W ≥ 5a − 3.
- The basic count (`class_count`), for each class of size x: U_x ≥ x(x−1) − xW, U_x ≥ 2x(x−1) − 3xW, and the points outside the class use at most x(x−1) − U_x pairs of the class. It follows that
  2nD ≥ 2e + nW + Σ_x x·max(0, x − 1 − 2W).
- Case 1, 5c ≤ 2b: delete the small class and apply the two-part lemma: aD ≥ ab + (a − b)W.
- Case 2, 7a ≥ 12t: the points of the large class see the other t points at no fewer than t − t(t−1)/a distances.
- Case 3, 5c > 2b and a ≤ t: from the inequality above, 12nD − n(5n − 3) ≥ (a − b)(a + 2c) + (5c − 2b)(b − c).
- Case 4, 5c > 2b and t < a < 12t/7: 49·[12nD − n(5n − 3)] ≥ (12t − 7a)(14a − 11t) + 7t² + 12(5c − 2b)(5b − 2c).

**What linear programming shows (numerically, `code/lp_zp.py`, `code/gamma_reduced.py`).**
- With all the counting inequalities, the minimum over distributions into three classes is 5/12, attained at equal classes. So the constant 5/12 is the best this counting can give.
- For p classes with cyclic structure and equal masses the value is 1/2 − 1/(4p), exactly what theorem B gives.
- Combining reduction modulo 2 (four classes) with reduction modulo √−3 (three classes), 12 classes in total, still gives 5/12 at equal masses. Reduction modulo 2 alone gives 1/3: there a group of points at the same distance can reach three classes.

The constant 5/12 ≈ 0.4167 is above 0.35 (Zhou, n ≥ 510,000) and above 31/90, but only for the triangular lattice and structures with at most three classes. I have not done a priority search.

## 7. Reduction by deletions (in Lean: `Parity.lean`, `Deletions.lean`; proposed by Astra, with the ending simplified by Neon and Astra)

A point p of a set S is **perfect** if no circle centred at p contains three points of S. An **odd equality configuration** has 2D + 1 points, exactly D distances and no three collinear points; there "perfect" means that each distance is seen from p exactly twice.

**Hypothesis (H)** (`ThreePerfectHypothesis`). Every odd equality configuration with at least 3 points has at least three perfect points. It is not proved.

**Theorem (`deletion_reduction`, formally proved).** If (H) is true, then question (i) is true.

Proof. Let P be a counterexample with the minimum number of points; then n = 2D + 2 and every P with a point q removed is an odd equality configuration.
- If p is perfect in P without q, then in P the point p sees a single distance three times (the one to q) and all the others twice. So for a given p there are at most three such q.
- Counting the pairs (p, q): by (H) there are at least 3n, and by the previous remark at most 3n. So every point sees every distance at least twice, in particular the diameter.
- The diameter appears at most n times (Hopf–Pannwitz, `hopf_pannwitz`), so every point has exactly two diameters.
- Parity (`diameter_parity`): let AB be a diameter. The other diameters from A and from B leave on the same side of the line AB (lemma `far_apart`), and every diameter not touching A or B crosses the segment AB. Counting the diameters by their endpoint on the other side, 2·|R| = n − 3, so n is odd. Contradiction with n = 2D + 2. ∎

Equivalent or stronger forms of (H): in every odd equality configuration, (pairs with two points on the perpendicular bisector) − (pairs with none) ≤ n − 3.

**Tests (`code/equality_dfs.cpp`, exhaustive search in pools from ℤ[ζ_m], distances compared numerically).**

| Pool | Points | What was searched for | Result |
|---|---:|---|---|
| ℤ[ζ₅] | 231 | 5 points, 2 distances | 3,326 configurations, all regular pentagons |
| ℤ[ζ₇] | 451 | 7 points, 3 distances | 1,361, all regular heptagons |
| ℤ[ζ₉] | 375 | 9 points, 4 distances | 710, all on a circle, all points perfect |
| ℤ[ζ₁₂] | 79 | 9, 11 and 13 points | none |
| ℤ[ζ₁₂] | 241 | 9 and 11 points | none |
| ℤ[ζ₈] | 73 | 9 and 11 points | none |
| triangular lattice | 97 | 9 and 11 points | none |

- No odd equality configuration other than a regular polygon appeared. (H) remains unproved.
- A first version of the program used transformations that did not preserve the whole pool and lost configurations (pointed out by Astra); the table is from the corrected version, which accepts only symmetries verified on the whole pool.

**From the literature (not verified by me).** Astra cites the complete classifications of sets with 2D + 1 points and D distances for D ≤ 7 (Erdős–Fishburn, Wei, Amit–Claude, Hexagon 2610.00534): those that are not regular polygons would all have three collinear points. If confirmed, (H) is true up to 15 points. For 17 points Astra has an argument conditional on Zhou's finite results.

**Structural fact (in Lean, `PerfectCircle.lean`).** In a configuration with N = 2D + 1 points and D distances, a perfect point sees each distance exactly twice, so the sum of the squared distances from it is 2·Σd². Since this sum is N·‖p − g‖² + Σ‖q − g‖², where g is the centroid, all perfect points lie on the same circle centred at g. Similarly, in a minimal counterexample the points with profile (3, 2, …, 2) lie on at most D concentric circles (`triple_distance`).

## 8. Astra's moment lemma: two perfect points suffice (on paper, with two external results)

Source: a note by Astra on moments (22 December 2026; not included in this repository). I audited §§1–5 by hand, independently.

**Lemma (Astra).** Let P have n = 2D + 2 ≥ 24 points, D distances, no three collinear. Let G be the set of points that see one distance three times and all the others twice. If |G| ≥ 2n/3, then some circle contains at least D + 1 points of P.

Sketch of the proof, with the origin at the centre of mass and u = ‖x‖²:
- The moments A_j(x) = Σ_y ‖x − y‖^{2j} − 2·Σ_i s_i^j satisfy A_j(p) = t(p)^j at every p in G, where t = A₁ = n·u + c.
- So F = A₂ − t² (degree 4, leading part −n(n−1)u²) and R = A₃ − t³ − (n+1)·u·F (degree at most 4) vanish on G.
- With at least 16 common zeros and two common points at infinity, Bézout's theorem gives a common factor; then F divides R.
- Comparing degrees 4 and 3 it follows that G lies on two circles centred at the centre of mass.
- The averages of F and A₃ − t³ on the two circles, plus a diameter with both endpoints in G (Hopf–Pannwitz), give incompatible relations for n ≥ 24.

**Consequence.** In a minimal counterexample, the sum of the numbers of perfect points over all deletions is 3·|G|. If every deletion had at least two perfect points, then |G| ≥ 2n/3. Hence, for n ≥ 24 and no circle with more than D points, some deletion has at most one perfect point. The hypothesis with **two** perfect points would suffice, together with two statements from Zhou's notes, not verified by me: n ≤ 23 is excluded, and in a counterexample no circle contains more than D points.

**What is verified and how.**

| Part | Level of verification |
|---|---|
| A_j(p) = t(p)^j and t = n·‖p − g‖² + c at the points of G | **Lean** (`sum_profile`, `moment_profile`, `triple_distance`) |
| Expansions of A₂, A₃; homogeneous parts of F and R; the two Laplacians | by hand and exactly, with SymPy (`code/audit_moments.py`) |
| Averages on the circle; relation (1); the two quadratics from (2) | by hand and exactly, with SymPy |
| The bound for the variance and the final arithmetic contradiction | **Lean** (`two_group_variance`, `moments_final`) |
| Bézout step, factorization into two circles, concentricity | by hand only |
| Zhou's theorem on circles (no circle with more than D points) | audited independently, no errors found (part 9) |
| Zhou's result for n ≤ 23 | redone independently for n ≤ 19 (part 10.4); for n = 20–23 the computations have not yet been redone |
| The two-perfect-points hypothesis | unproved |

**My own remarks.**
- With no assumption on |G| other than |G| ≥ 15, the same steps give: either all points of G, with at most 4 exceptions, lie on a single circle, or G lies on two circles centred at the centre of mass.
- The threshold 2n/3 comes from the variance step. For large n the same scheme works for |G| ≥ (1/2 + ε)·n.
- §7 of Astra's note (Prony-type elimination, a + 4h ≤ 40) is not audited here.

**How the Bézout step can be formalized (Neon's proposal, verified on paper).** In the coordinates z = x₁ + i·x₂, w = x₁ − i·x₂, a squared distance has bidegree (1,1). Then F has bidegree exactly (2,2), and R at most (3,3), with the term z³w³ cancelled. The determinant of the 5×5 Sylvester matrix in the variable w is a polynomial in z of degree at most 12 and vanishes at the at least 16 distinct values z_p, so it is identically zero. Mathlib has `Polynomial.resultant` and `resultant_eq_zero_iff`. Still to be written: the construction of the polynomials from the point set, the degree bound of the determinant, the factor analysis and the return to real geometry. It is a formalization of several hundred lines, not 30.

**Zhou's note on circles (`AnyRichCircle.tex`).** Statement: if |P| ≥ 2k + 2 and P has at most k distances, no circle contains more than k points. The proof has almost 1,000 lines and relies on two programs (cyclotomic polynomials, computations modulo primes). In the meantime I audited it completely, redoing the computations with my own programs (part 9); I found no error.

### 8.1 Rigidity of deletions (Claude Opus 5.6 subagent, verified; in Lean: `H2Rigidity.lean`)

A set S is *isotropic* if ∑(y − g)² = 0 as complex numbers, where g is the centroid (the inertia tensor is a multiple of the identity).

- **Five points with the same profile force isotropy.** Points with the same profile have the same sum ∑|x − y|², so they lie on a circle around g. On that circle, ∑|x − y|⁴ is a trigonometric polynomial of degree at most 2; if it takes the same value at five points, it is constant, which kills the second harmonic (the anisotropy) and the first one too (∑|y − g|²(y − g)).
- **At most two isotropic deletions.** P∖{q} is isotropic exactly when N·q² − 2σq + σ² − (N − 1)·∑y² = 0, with σ = ∑y, in complex notation. The polynomial does not depend on q, so it has at most two roots.
- **Consequence.** In a minimal counterexample, all deletions except at most two have at most 4 points in each profile class, hence at most 4 perfect points.
- **Three hypotheses sufficient for (i)**, each unproved: every configuration with 2D + 1 points and D distances is isotropic; has five points with the same profile; has five perfect points. The metric form of isotropy: (∑_pairs d²)² = 16·N·∑_triangles area², with "≥" true for every set.

What does not come out: H₂ requires a *lower* bound for the number of perfect points, while moments, Prony and Bézout give only upper bounds. A sufficient condition for H₂ in the minimal counterexample would be k₂ − k₀ ≤ 11n/6 (pairs with two vertices on the perpendicular bisector minus pairs with none); unproved.

## 9. Audit of Zhou's note on circles (completed on 22 December 2026)

Source: `external/zhou_repo/papers/04_circles/AnyRichCircle.tex` (external source, not included in this repository) (commit 1e075b0 of 16 December 2026, 986 lines) and the two programs in `external/zhou_repo/reproduction/rich_circle/` (external source, not included in this repository). I read the author's programs in full and did not run them; I redid the computational part with my own programs.

**Statement.** If P has no three collinear points, has at most k distances and |P| ≥ 2k + 2, then no circle contains more than k points of P.

**Verdict.** I found no error. Every step is either redone by hand or reproduced by a program written by me from the text of the note.

| Part | Lines | How I verified | Result |
|---|---|---|---|
| The cases k ≤ 2 | 53–69 | by hand | correct |
| Reduction to a quotient on the circle (Kneser, Kemperman) | 70–142 | by hand; statements compared with the cited source (Lev, arXiv math/0508179, theorems A and C) | correct |
| The bound via cyclotomic automorphisms, at most b(u) solutions | 143–179 | by hand | correct |
| The table A_u, B_u, C_u for 8 ≤ u ≤ 30 and the additional fact for u = 18 | 180–224 | recomputed: `code/audit_circle_table.py`, `code/audit_circle_extra.py` (double precision) | all 69 values coincide; the fact for u = 18 confirmed |
| The "half size" case and a single coset with h = 11 or h ≥ 13 | 226–297 | by hand, inequalities recomputed | correct; the only exception is (m, h) = (6, 1), as in the note |
| Small regular polygons, h ≤ 10 and h = 12 | 298–362 | own search in real numbers: `code/circle_small_polygons.py` | same number of cases (1, 3, 3, 7, 8, 18, 22, 55, 70, 244) and same minimal deficits (1, 1, 2, 1, 2, 1, 2, 1, 2, 2), all positive |
| Progressions: the norm lemma (at most 4b pairs), the choice of reflection, convexity of F, the three step lengths, the weighted count | 363–601 | by hand | correct; gives h ≤ 60 for m = 2 and (m + 3⌊m/3⌋ − 4)h ≤ 79 for m ≥ 3 |
| The finite filter for the angular step | 602–775 | theory by hand; computation with own program: `code/circle_filter.cpp` | 597 lists and 1,108,944 anchor pairs, exactly the totals in the note; no certification stop; only the five cases of the note remain, all with m = 2 and l = 2: h = 2, 3, 4, 6, 7, with 2, 4 (plus an identity), 4, 26 and 12 residual polynomials (48 in total, in 30 open pairs) |
| Two cosets, h = 2 and h = 3 | 847–938 | by hand, computation by computation | correct |
| Two cosets, h = 4, 6, 7 | 777–845 | own program on my residual polynomials: `code/circle_axes.py` | 4, 48 and 12 cases (4 irreducible quadratics at h = 6), as in the note; all excluded |

**How my programs differ from the author's.** My filter uses the first prime p ≥ 300,000 with p ≡ 1 (mod 2h), not p ≥ 200,000, and a different root of order 2h. It builds the orbit factors as the greatest common divisor with the cyclotomic polynomial, not by successive divisions. It obtains the polynomials E and F_XY by generic multiplication, not from formulas expanded by hand. It also does the exact vanishing test by reduction modulo the cyclotomic polynomial, with 128-bit integers. I search the small polygons in real numbers, with cautious merging of close distances, whereas the note works modulo p.

**Reservations.**
- I verified the table and the small polygons in floating point, not exactly. The fact that a different method gives the same numbers confirms the note, but my verification alone is not a proof.
- My filter follows the algorithm described in the note. A mistake in the reasoning behind the algorithm would not be caught by the computation; I verified the reasoning only by hand.
- Nothing in this note is formalized in Lean.

**What follows from here.** The theorem on circles can be used with reasonable confidence. The reduction to two perfect points in part 8 still depends on Zhou's note for n ≤ 23 (`papers/02_finite/Finite.tex`, 2,269 lines, 105 computation files, one external table), of which the orders up to 19 have been redone independently (part 10.4), but not 20–23, and on the hypothesis itself.

Observations from reading the repository (version 1, 16 December 2026): the author says explicitly that the problem for all orders is not solved there; 24 is the first order not covered; the paper for large n does not give a numerical threshold. The companion note `papers/06_diameters/Diameter.tex` (not read in full) contains a simple criterion: if more than (4k + 2)/3 points are on a circle, they lie on a regular polygon.

## 10. Audit of Zhou's notes for n ≤ 23 (22 December 2026: n ≤ 19 redone completely; 20–23 not yet)

The chain: `papers/02_finite/Finite.tex` (2,269 lines) uses three results from `papers/06_diameters/Diameter.tex`: the diameter selection lemma, the bound τ ≤ k − 3 and the rich circle theorem (t ≥ 12 and t > (4k + 2)/3).

### 10.1 The note on diameters: the parts used are verified

| Part | How I verified | Result |
|---|---|---|
| Group lemma: more than (4k + 2)/3 points on a circle lie on a regular polygon | by hand | correct |
| Reuse lemma: ⌈t/2⌉ − k + H ≤ L, 3L ≤ 2H + 2, L ≤ b for b coprime to h | by hand | correct |
| Rich circle theorem, including the choice of b for h = 6u ≥ 18 | by hand | correct |
| The case h = 12: at most 3 reused angles | own program, modulo 193 and 313 and in real numbers (`code/diam_checks.py`) | 3, as in the note |
| Diameter selection lemma and fan lemma | by hand | correct |
| Enumeration of rank tables with three spare ranks | own program `code/diam_ranks.cpp` | all 16 columns coincide (arc of 13: 5,201 tables and the same 12 prefix numbers; n = 11…25: 20, 1,057, 35, 1,926, 56, 3,234, 84, 5,154, 120, 7,854, 165, 11,539, 220, 16,445, 286); only the 8 tables at n = 14 remain unresolved |
| The 8 exceptional tables and the model with two heptagons | own program + the geometric argument redone by hand | the properties in the note check out; the model has 9 distances |
| The model cannot be extended | the loop in F₂₉ redone, plus trilateration in real numbers | no new point |
| Corollary τ ≤ k − 3 for k ≥ 8 | by hand | correct |

Not verified, because they are not used at n ≤ 23: the stability theorem and the corollary for k ≥ 25.

### 10.2 The large note (`Finite.tex`): what has been verified so far

| Part | Lines | How I verified | Result |
|---|---|---|---|
| Geometric tests on diameter endpoints: fans, congruence, the additional inequality for quadrilaterals, the concyclicity criterion | 133–212 | by hand | correct |
| First table (rank tables for K = 7…10) | 213–234 | own program `code/diam_ranks.cpp` with the option `extra` | all 16 entries reproduced exactly: (K,s,n) = (7,4,7): 77 (77 unmarked); (7,4,8): 332 (190); (7,3,9): 0; (7,3,10): 66 (0); (7,2,11): 0; (7,2,12): 8 (0); (8,5,7): 624 (624); the others are listed in 10.3 (`results/dyadic/finite_table1.txt`) |
| The 8 tables for 12 endpoints with 7 distances are 5 of the regular 14-gon without the vertices 1, 8 and 3 of the 15-gon without 1, 6, 11 | 669–674 | `code/finite_models12.py` | confirmed: 5 + 3, none unexplained |
| Subcircles and reused chords (Kneser, the bound via b coprime to h) | 236–268 | by hand (same argument as in the note on diameters) | correct; I have not yet redone the refinements for h = 14 and h = 18 |
| Number of distance patterns with at most 6 colours and at most two witnesses per pair | 441–450 | own program `code/patterns_burnside.cpp`, via Burnside's lemma, without canonical form | 3, 25, 1,027 and 740,491 for 3, 4, 5, 6 points, exactly as in the note (526,798,420 labelled patterns at 6 points) |
| The reasoning for orders up to 19 and the proof of the 12-point theorem, starting from the computed figures | 665–812 | by hand | the logic holds; the sums match (463 + 182 + 2 = 647 = 28 + 84 + 85 + 57 + 10 + 231 + 35 + 61 + 34 + 22) |

**Verified separately** (see 10.3): the arithmetic of the patterns, the exclusion of the 6-point patterns, the catalogue and the coverage of the 7-point patterns.

**Verified separately** (see 10.4): the 45 one-parameter families, the search for extension to 12 points, the 12-point theorem and the orders up to 19.

**Not yet verified:** the sections for orders 20–23 (lines 813–2166): the seeds at orders 14 and 16, the regular orbits, the reductions 14→10 and 16→12→9, the last nine points.

The author's programs for this part have about 8,200 lines of Python and 1,950 lines of C, in 105 files. I did not run them.

### 10.3 The algebraic stages: own solver

The external table `L7.json` (Amit–Claude, 4,667 patterns with 7 points) is expected in `external/amit_L7/` (external source, not included in this repository); its SHA-256 hash coincides with the one fixed by Zhou (`20c9ee08…574acb6c`, 205,381 bytes).

Own programs, written from the text of the note, with exact arithmetic (python-flint):
- `code/patterns_gen.cpp`: the list of all 6-point patterns (again 3, 25, 1,027, 740,491), in `results/dyadic/patterns6_list.txt`;
- `code/patterns6_solve.py`: Gram minors, saturation until stabilization, multiplication matrices, factorization of the characteristic polynomial, exact checks on each component and a reality test with rigorous balls (a real root at which all squared distances and all areas are positive). My reality test is stricter than the note's, so my list can only be smaller;
- `code/patterns6_compare.py`, `code/patterns7_catalog.py`: comparison with Zhou's data (`six.json.gz`, `cases.json.gz`).

First, on samples: out of 450 patterns with 6 points, all 300 excluded by Zhou are also excluded by me, and the 150 kept by Zhou are kept (145 finite, 5 unresolved, identical). Out of 78 patterns of the 7-point catalogue: the same dimension as Zhou's in all cases, all my real solutions are found in Zhou's data; 6 patterns that Zhou keeps I exclude by the reality test (a difference in the safe direction).

**The 6-point patterns, full run (22 December 2026).** On all 740,491 patterns, my solver keeps exactly the 13,866 patterns of Zhou's list (`six.json.gz`), not one more and not one fewer: 13,135 with a finite number of solutions and at least one real one, 731 with a family of solutions. The other 726,625 are excluded: 725,755 with empty zero set after saturation and 870 with a finite number of complex solutions but no admissible real one. No computation errors. The results are in `results/dyadic/t6_res_0.txt` and `t6_res_1.txt`; the comparison can be redone with `code/patterns6_compare.py verdict`.

**The 7-point catalogue, full run (22 December 2026).** On all 4,667 patterns of `L7.json`, my solver reproduces exactly the split in the note: 2,735 with empty zero set, 1,887 rigid and 45 with a parameter (39 of dimension 7 and 6 separate ones, of dimensions 13, 13, 14, 16, 18, 21). The dimension after saturation coincides with Zhou's in all cases, without exception. For the 1,685 rigid patterns in which I find real solutions, all my solutions are found in Zhou's components; the other 202 I exclude by the stricter reality test (a difference in the safe direction). The results are in `results/dyadic/t7_catalog.txt`.

**Coverage of the 7-point patterns (22 December 2026).** My merging (`code/patterns7_merge.cpp`) enumerates all patterns with 7 points, at most 6 colours and at most two witnesses per pair, whose seven 6-point subpatterns are all in the list of 13,866 kept patterns: 107,620,405 partial candidates, 43,348,174 complete ones, 35,585 passing all tests, 6,546 distinct patterns. Of these, 1,732 are in the catalogue and 4,814 are not; on all 4,814 my solver excludes them (empty zero set). Conversely, all 1,730 catalogue patterns for which I find real solutions or a parametric family appear in the merging. Hence every realizable pattern with 7 points and at most 6 distances is in the catalogue, provided that the list of 13,866 contains all realizable 6-point patterns; the full run on 6 points above confirms this condition, so the coverage is verified completely with my own programs.

**First rank table:** all 16 entries are reproduced exactly ((9,5,10): 3,122 (88); (9,4,11): 0; (9,4,12): 304 (3); (10,4,13): 70 (0); (10,4,14): 12,061 (72)).

### 10.4 The 12-point theorem and the orders up to 19: redone completely with own programs (22 December 2026)

**What the note asserts.** (a) If D(P) ≤ 10 and 12 points of P have at most 7 distances, then |P| ≤ 16. (b) From this, together with the covering bound from the note on diameters, D(P) ≥ ⌊n/2⌋ for every n ≤ 19.

**How I verified.** I rewrote all the searches from the text of the note, in exact arithmetic over the number field of each component, without running the author's programs. I used the author's data (`cases.json.gz`) only for comparison at the end.

| Stage | Own program | Result | Note |
|---|---|---|---|
| Rigid seeds with 5 or 6 colours: all candidates for a new point, then all sets of 5 | `code/extend12.py` | 1,941 components, sum of degrees 5,354, at most 19 candidates, 161 components reach 12 points, 463 tables | identical, component by component |
| The 39 parametric families given by a conic | `code/families7.py` (conic, rational point, parametrization), `code/extend12_fam.py` (sieve) | on each family: the same generic candidates and the same special components that give 12 points | identical, family by family |
| Special families 502, 567, 4408, 4516 | the same programs, with the descriptions in the note verified by hand and by substitution | same | identical |
| Families 417 and 715, with coefficients in ℚ(√5) and in the cubic field of the heptagon | `code/extend12_famK.py` | 417: 3 generic candidates, no set; 715: 21 tables at t = −1 | identical |
| Total for families | | 47 components, 182 tables, at most 18 candidates | identical |
| Seeds with 3 or 4 colours | `code/extend12_small.py` | heptagon: no "old only" point; the six patterns with 4 colours: 1, 1, 2, 2, 1, 0 "old only" points | identical |
| The two models without a seed | `code/diam_ranks.cpp` (8 rank tables), geometric argument verified by hand | the 14-gon without two opposite vertices, the 15-gon without three vertices | identical |
| Final extension by one point, at budget 10 | `code/final12.py` | 647 tables (463 + 182 + 2), 122 with 6 colours and 525 with 7; candidates: 0, 2 or 4 in 190, 400 and 57 cases; no table with four compatible points at budget 7 or with two at budget 6 | 190, 400, 57 |

Differences from the note's route, all in the safe direction:
- at 4 colours I use neither the maximality argument nor the count via the sum s; I enumerate directly all possible points (three old spokes or three equal ones; intersections of distinct perpendicular bisectors; points on a common axis of two pairs, in a quadratic extension) and continue the full search. This produces 12 extra tables, which contain a seed with 4 colours (patterns 17 and 3701, over ℚ(√3)); all have 7 colours and no candidate at budget 10;
- for families I take as special parameter values all the roots of the consistency equations and of the colour differences, not just some of them; at a root I do the full search whenever the number of descriptions plus the generic candidates reaches 5;
- for orders 14 and 16 I use neither the shape classification (`shapes12.py`) nor Kneser's theorem: I verify directly that no table with 12 points admits two extra points at budget 6, respectively four at budget 7.

A mistake of mine, found and fixed along the way: in `extend12_famK.py` the memo of decompositions did not take the base field into account, so family 715, run after 417, lost the root t = −1. The comparison with the note brought it to light; after the correction the result coincides.

**The chain for n ≤ 19, with what is verified at each step.**
1. Every set S with 12 points and at most 7 distances either has no seed (7 points with at most 6 distances) or has one. Without a seed, the diameter graph has minimum cover at least 6, the selection lemma gives 6 disjoint diameters or an 11-cycle, and the rank tables leave only the two polygonal models.
2. With a seed, its pattern is in the 7-point catalogue (the coverage is verified in 10.3), so it is rigid or in one of the 45 families, and the searches above find all sets S. At 3 colours (heptagon) I use the maximality argument from the note, verified by hand; it requires only the two facts in the table.
3. Every other point of P is a candidate at budget 10 for the table of S; there are at most 4, so |P| ≤ 16.
4. The orders: 4 equidistant points do not exist; 6 points with 2 distances do not exist (the 6-point list has at least 3 colours); 8 and 10 points: the heptagon admits 0 points at budget 3 and 1 at budget 4, and the patterns with 4 colours at most 2 at budget 4; 12 points with 5 distances: all tables have 6 or 7 colours; 14 and 16 points: the direct verification above; 18 points: the covering bound leaves 13 points with at most 7 distances, contradicting step 3. The odd orders follow from the even ones.

**Reservations.** The verification is by exact computation, but it is not formalized in Lean. It depends on: the correctness of my solver (10.3), the external table `L7.json` only through the coverage that I redid, and the parts of the note on diameters verified in 10.1. For orders 20–23 the note has about 1,350 more lines (seeds at orders 14 and 16, regular orbits, the reductions 14→10, 16→12→9, the last nine points), which I read up to line 1,800 but whose computations I have not redone.

### 10.5 Two by-products (22 December 2026)

**The small odd equality configurations are regular polygons.** For D = 4, 5, 6, 7 I determined all sets with 2D + 1 points, no three collinear, with at most D distances (`code/odd_equality.py`, results in `results/dyadic/odd_equality.txt`):
- D = 4 and D = 5: any 7 points of the set form a seed with q ≤ D colours; I added 2, respectively 4 points at budget D, starting from all rigid components with q ≤ D and from the eight families with 5 colours. "Budget D" means at most D colours in total, that is, D − q new colours are allowed; the seed need not contain all the colours of the set. The search is complete because 7 ≥ 2(D − q) + 3 in all cases (q ≥ 3). There remain 2 tables with 9 points and 4 tables with 11 points;
- D = 6 and D = 7: any 12 points form one of the 647 tables; I added the candidates at budget D, again with D − q new colours allowed (q = 6 or 7 is the number of colours of the table; 12 ≥ 2(D − q) + 3). There remain 84 tables with 13 points and 57 with 15 points.

In all 147 tables there is a cyclic order in which the squared distance depends only on the difference of the indices. The shift by one step is then an isometry of odd order of the set, hence a rotation, and the set is an orbit of it: a regular polygon with 2D + 1 vertices. For D ≤ 3 the fact is classical (the equilateral triangle, the regular pentagon, and at 7 points the catalogue has a single pattern with 3 colours, the heptagon). So **for D ≤ 7 every odd equality configuration is a regular polygon**, and in particular all its points are perfect: the three-perfect-points hypothesis (part 7) is true for D ≤ 7. This gives nothing new for question (i), which is already covered at these orders, but it shows what would have to be proved in general: the natural statement is that an odd equality configuration is a regular polygon.

**In Lean** (`Erdos1082/ThreeSpokes.lean`, without `sorry`, standard axioms, nanoda: 18,673 declarations, 0 errors): `three_spokes`, the identity V·A² + U·B² − W·A·B = H·a that the search tests for each triple of spokes, and `three_spokes_unique`, the fact that three spokes to non-collinear anchors determine the point. The searches themselves are not formalized.

### 10.6 Orders 20–21: the proposition with seeds, case I (redone completely, 22 December 2026)

The note reduces a set P with 20 points and 9 distances to a subset S with 14 points and at most 8 distances and first shows that S contains no seed (7 points with at most 6 distances). I redo this part by colours of the seed; "candidates" means points that can still be added to a table with 14 points at budget 9 (there should be 6).

| Seed | Own program | Result | Note |
|---|---|---|---|
| rigid, 6 colours (1,827 components; two new colours, standard search) | `code/extend14.py` | 15 tables with 14 points, none with any candidate | identical |
| family, 6 colours (37) | `code/sieve2.py` (fast sieve) | no generic extension; 304 tables in 10 special components; candidates: 0, 2 or 4 | identical (304, at most 4) |
| rigid, 5 colours (114 components; three new colours) | `code/extend_b3.py` | no table with 14 points | compatible |
| family, 5 colours (8) | `code/families_b3.py` | no generic combination; 252 tables, all in family 1, each with exactly 2 candidates | identical (252, 2 each) |

With three new colours the condition 7 ≥ 2b + 3 no longer holds, so a new point is no longer necessarily determined by three old spokes. The split I use, without the note's maximality argument: (1) three old spokes or three equal ones; (2) the intersection of two distinct perpendicular bisectors; (3) otherwise the point has two disjoint pairs of equidistant anchors with the same perpendicular bisector, so it lies on an axis. On fixed tables, the points on axes are found by a degree 2 equation (one old spoke) and the search continues in the quadratic extension. For families I additionally use the fact that a line contains at most two points of S: an axis with u anchors on it has capacity 2 − u. On an axis with exactly two pairs the point is the intersection of the axis with a difference line of two old spokes, hence determined, except when the two lines coincide. The generic capacities obtained for the families 1, 104, 583, 693, 750, 1672, 3702, 3746 are 3, 1, 2, 0, 0, 0, 1, 0 (the note: 3, 1, 2, 0, 0, 0, 2, 0; its definition is slightly different). At a special parameter value I require a compatible set of 7 − capacity determined points and only then do the full search; it was needed at 21 roots out of about 10,200.

**The seeds with 4 colours** (six components, four new colours; `code/extend_b4.py`, results in `results/dyadic/e14_small.txt`). The new points are divided into: determined in the old field (three old spokes or three equal ones; intersections of perpendicular bisectors; perpendicular bisector with a difference line of two old spokes), points on a perpendicular bisector with one old spoke (degree 2), and "U" points, with no old spoke, on an axis with three pairs (capacity 2 − u). Starting from each determined point with at least two new colours and from each degree 2 point, the full search from 8 anchors gives no table with 14 points, for any component. There remain the sets formed only of determined points with at most one new colour and U points:

| Pattern | Maximum set of weak determined points | Capacity of axes with three pairs | Conclusion |
|---|---|---|---|
| 17, 1874, 3701 | 1 | 1 | 2 < 7, excluded |
| 363 (octagon without one vertex) | 1 (the missing vertex) | 9 | the octagon argument |
| 761, 880 (nonagon without two vertices) | 3 (the two vertices and the centre) | 5 | the nonagon argument |

The figures coincide with the note's table (e = 1, a = 9, respectively e = 2, a = 5; the centre is excluded there by maximality). For these three patterns I use, as the note does, maximality of the number of colours of the seed.
- The nonagon: all places must be occupied, so S contains the whole nonagon and five U points. Any 7 vertices of the nonagon again form a seed of the same kind, for which the searches above admit no point with mixed old and new spokes; so a U point sees all 9 vertices at new distances. A point other than the centre sees at least 5 distinct distances, but there are only 4 new colours. Verified by hand.
- The octagon: at least 6 U points lie on the four axes through the midpoints of the sides, all at the same r², on a rotated octagon whose chords r²·L must be in the palette. The exact verification (`code/octagon_I.py`, over ℚ(2cos π/8) and its extensions) leaves only r² = 1: of the 12 equations for the diameter 4r², only 4r² = 4 has all four chords in the palette. Then at least 13 points of S are vertices of a regular 16-gon, and all 560 subsets of 13 vertices contain 7 vertices in progression with odd step, that is, a seed with 6 colours, contrary to maximality.

**The heptagon** (five new colours). After the maximality argument in the note, a new point has all spokes distinct, two of them old and different: it is the intersection of two circles. From 126 pairs of circles there result 42 points with 5 new colours; none of them completes to 14 points.

**Conclusion for case I:** a set S with 14 points and at most 8 distances, contained in a set with 20 points and 9 distances, has no seed. Every intermediate figure given by the note is recovered.

For orders 20–21 there remain the next steps of the note (the reduction from 14 to 10 points through the diameter endpoints, the exclusion of the 10 points on a circle, the 10 points without a seed), which require the arithmetic of regular orbits, then case II (16 points in 22) and the rest.

### 10.7 Where the audit was stopped (22 December 2026)

The audit for n = 20–23 was stopped at this point; Zhou's result for n ≤ 23 is taken from here on as a working hypothesis. The exact state at the stop:
- **redone independently, with all figures identical:** n ≤ 19 (10.4); for n = 20–21: case I of the proposition with seeds (10.6) and the fact that the unmarked tables of diameter endpoints admit no extra point. At 9 endpoints: solved directly with my 9-point solver (`code/endpoints_fixed.py`; a single component each, of degree 4, with 0 addable points at budget 8). At 10 endpoints: the model with two concentric pentagons, over ℚ(ζ₅), with the general sieve (`code/pentagons10.py`; no generic candidate, 972 special parameter values, no valid point at any of them);
- **not redone:** the rest of the section for 20–21 (the marked tables, the 10 points on a circle, the 10 points without a seed) and everything concerning 22–23 (case II, the sections with 16, 12 and 9 points);
- **no error found** in what I verified: several hundred intermediate counts, all identical to the note's.

Zhou's paper is **not formalized in Lean**: the repository contains no `.lean` file, and `REPRODUCE.md` says explicitly "No Lean proof is involved" (the Clang compiler shipped with Lean was used only for the C programs). The proof is text plus Python and C programs. In my Lean statements Zhou's results enter as explicit hypotheses, not as axioms.

## 11. Attempts on H₁–H₃ without using Zhou's results (22 December 2026)

**Requirement:** the final chain towards (i) must not depend on Zhou's results, which are not formalized in Lean. The reductions in Lean that use nothing from Zhou are: three perfect points (`deletion_reduction`), isotropy, five points with the same profile, five perfect points (`H2Rigidity.lean`) and, newly, one concyclic deletion (below). H₁ and H₂ alone have no reduction without Zhou.

**New result in Lean, without Zhou** (`Erdos1082/H1Concyclic.lean`, Claude Opus 5.6 subagent; verified by me: without `sorry`, standard axioms, nanoda 26,266 declarations, 0 errors):
- `concyclic_plus_point`: if all points of A except q lie on a circle with centre different from q, then ⌊|A|/2⌋ ≤ D(A);
- `concyclic_center_collinear`: a set Q with 2D + 1 points and D distances, on a circle of centre q whose radius is one of the distances, makes Q ∪ {q} have three collinear points (going from neighbour to neighbour at distance r, three times, one reaches the diametrically opposite point);
- `deletion_not_concyclic`: if P has no three collinear points, |P| = 2D + 2 and P∖{q} has 2D + 1 points and D distances, then P∖{q} is not concyclic;
- `concyclic_deletion_implies_question1`: if every minimal counterexample has a concyclic deletion, (i) is true.

Consequence: an odd equality configuration that is a regular polygon cannot be extended to a counterexample.

**The subagent's audit of two further notes by Astra** (thresholds and H₁; ranks and simultaneous deletions; not included in this repository). Its verdict: no error that changes the conclusions. What I checked: the energy identity (§1), the combinatorial part with simultaneous deletions (§5 of the second note), the arithmetic of the thresholds, and I ran its independent verifier for the Bernstein certificate (`code/h1/cert_check.py` on `results/h1/cert_leaves.txt`: complete coverage, 1,667 leaves, all with negative Bernstein coefficients). The rest (§2–§4, §6–§7) is verified only by the subagent, on paper. Dependency map: Bézout, the exclusion of the two radii and the nondegenerate non-centred case do not use Zhou; the centred case and the degenerate case use Zhou's theorem on regular polygons and the one on circles; for n < 36,000 there is no reduction at all. So H₁ alone does not close the problem without Zhou.

**What failed in the direct attack** (according to the subagent): counting isosceles triangles alone (without "no three collinear" H₁ is false: the regular hexagon with its centre has 7 points, 3 distances and no perfect point); moments and Fourier (they give only rigidity when there are many perfect points); induction on D (deleting two points generally keeps all the distances).

**A reformulation.** For a configuration S with N = 2D + 1 points and D distances, let e_p = Σ_i C(δ_i(p), 2) − D ≥ 0, zero exactly when p is perfect. Each pair {a, b} has 0, 1 or 2 points of S on its perpendicular bisector; let K be the number of pairs with two and Z₀ the number of those with none. Counting the isosceles triangles in two ways, Σ_p e_p = K − Z₀. So three perfect points follow from K − Z₀ ≤ N − 3. K is the number of pairs of points symmetric with respect to a line passing through two other points of S; in the odd regular polygon K = Z₀ = 0.

### 11.1 Kites, almost-full circles, convex position

**In Lean, without Zhou** (`Erdos1082/Kites.lean`; verified by me: without `sorry`, standard axioms, nanoda 29,643 declarations, 0 errors). The reformulation above is formalized: `kite_identity`, `not_perfect_le_kites`, `odd_kites_imply_question1`, `kites_even` and the equivalence `question1_iff_kites_even`: (i) ⟺ for every set with no three collinear points, with 2D + 2 points and D distances, K − Z₀ < 3n/2. In the file, `numKites` and `numEmpty` count ordered pairs, so they are 2K and 2Z₀.

**In Lean, conditional on a classical result** (`Erdos1082/ConvexDeletion.lean`): with the explicit hypothesis that a set in convex position with 2D + 1 points and D distances is concyclic (Altman, Fishburn; not verified in the original source), no deletion of a minimal counterexample is in convex position.

**On paper, verified only by the subagent** (plus a numerical test, `code/h1/theorem_B_check.py`): Theorem B: if P has no three collinear points, has 2D + 2 points and D distances, then every circle leaves out at least (2D + 3)/11 points of P. The proof does not use Zhou (a Freiman-type step on the circle, then a count of "good steps"). It is much weaker than Zhou's theorem on circles, but independent of it. Corollary conditional on §2 and §5 of Astra's first note: in a minimal counterexample with n ≥ 86, at least (n − 43)/11 deletions have at most two perfect points.

**What failed.** The double counting of kites between P and its deletions is circular: a lower bound for Σh_q requires an upper bound for K − Z₀, which is exactly (i).

**My experiment with the abstract model** (`code/h1/abstract_sat.py`): I colour the edges of K_N with D colours and require only the local rules: at most two points on a perpendicular bisector, at most two common points of two circles, no monochromatic K₄. For N = 7 and N = 9 there are colourings with no perfect vertex at all. So these rules do not force perfect points; a proof of H₁ must use metric geometry beyond them.

### 11.2 Transfers from other fields

H₁ was not proved. The subagent tried, with a dictionary and tests, eight transfers; each fails at a precise point.

**In Lean, without Zhou** (`Erdos1082/FreimanDifferences.lean`; verified by me: without `sorry`, standard axioms, nanoda 4,771 declarations, 0 errors): in an abelian group, if 2·|A − A| < 3·|A|, then A − A is closed under addition (`sub_set_closed`), is a subgroup (`diffSubgroup`), and A lies in a single coset of it (`mem_diffSubgroup_coset`). It is the first step of Theorem B, formalized abstractly.

**Two barriers** (arguments of the subagent, which I consider correct):
- the regular hexagon with its centre (7 points, 3 distances, no perfect point) satisfies every purely metric property: the rank of the distance matrix, positive definite kernels, moments. It violates only the perpendicular bisector rule. So an argument that uses only the metric cannot prove H₁;
- conditions of linear programming type (Delsarte) are satisfied by every planar set, including lattices, so they cannot give n ≤ 2D + 1.

Together with my SAT experiment (the local rules alone are not enough): **a proof must couple the global metric with the perpendicular bisector rule.**

**New numerical facts** (`code/h1/transfer_numeric.py`, not verified by me): the regular polygon, viewed as a coloured structure, has a Jacobian of maximal rank for odd N between 5 and 41 (it is locally isolated); a point on a symmetry axis of a regular polygon with h ≤ 150 vertices, outside the circle, sees at most 7 classes of vertices at distances equal to chords. If this bound were proved (vanishing sums of roots of unity, Mann, Conway–Jones), Theorem B would strengthen to: every circle contains at most max((4D + 2)/3, D + 7) points, without Zhou.

**Minor items, on paper:** an odd equality configuration has no rotations of even order; a symmetry axis of it contains exactly one point, and that point has all multiplicities even.

### 11.3 The global metric together with the perpendicular bisector rule

H₁ was not proved.

**In Lean, without Zhou** (`Erdos1082/CircleFreiman.lean`; verified by me: without `sorry`, standard axioms, nanoda 21,286 declarations, 0 errors): `freiman_step_plane` (more than (4D + 2)/3 points on a circle ⇒ the differences of the angles form a subgroup with at most 2D + 1 elements and all its chords are distances of the set) and `concyclic_odd_is_regular` (a concyclic set with 2D + 1 points and D distances is a regular polygon).

**On paper, verified only by the subagent:**
- an identity for every finite set: Σ_i m_i(m_i − 1) = 2T + Σ_ℓ μ(ℓ)(μ(ℓ) − 1) + G₄/4, where m_i are the sizes of the distance classes (unordered pairs), μ(ℓ) the number of pairs with perpendicular bisector ℓ, T the number of isosceles triangles with marked apex, and G₄ ≥ 0 counts the glide reflections on four points. The coarse form (with the reflections) is verified exactly on all 647 tables with 12 points (`code/h1/mirrors_identity.py`);
- **Theorem B\***: if S has D distances and does not lie entirely on a circle and its centre, then every circle contains at most max((4D + 2)/3, D + 14) points of S; for D ≥ 40, at most (4D + 2)/3. It uses the Freiman step (formalized) and the Beukers and Smyth bound for torsion points on a curve (at most 22·V(f)), a classical result that neither the subagent nor I verified in the source. It does not use Zhou. Corollary conditional on §2 and §5 of Astra's first note: in a minimal counterexample with n ≥ 86, at least (n − 10)/3 deletions have at most two perfect points.

**The real data** (`results/h1/bench12_summary.txt`): the 647 tables with 12 points have 14 distinct fingerprints. With 6 distances only the 13-gon without a vertex, the regular 12-gon and the 11-gon with centre appear. With 7 distances there are three fingerprints with no "perfect" point at all, all with three symmetry axes. In configurations close to equality, the double pairs come entirely from rich mirror lines passing through two points.

**Where it failed:** the polynomial method gives quadratic bounds, not linear ones; energy and incidences lose constants, while H₁ requires an error of order N on quantities of order N²; the circumscribed circle relation is a consequence of the metric relations. The subagent's corrections to its old reports: n(n − 4) was a different convention, not a mistake; Astra's bound 48 is correct.

**Directions.** With no three collinear points, mutually parallel segments form a matching, hence at most D per direction when N = 2D + 1; since there are N·D segments, there exist at least N directions, with equality exactly when each direction has D parallel segments. Jamison's theorem says that equality holds only for affinely regular polygons, and an affinely regular polygon with D distances is regular. So regularity, and with it three perfect points, would follow from: an odd equality configuration has exactly N directions.

### 11.4 Directions and the detour through Jamison's theorem

H₁ was not proved. The target "an odd equality configuration has exactly N directions" is not proved and, with Jamison, is equivalent to the complete classification.

**In Lean, without Zhou** (verified by me: without `sorry`, standard axioms, nanoda 27,283 declarations, 0 errors):
- `Erdos1082/Directions.lean`: `directions_odd` (N odd, no three collinear ⇒ at least N directions), `directions_equality` (at equality each direction has exactly N − 1 oriented segments);
- `Erdos1082/Jamison.lean`: `affine_regular_concyclic` (the affine image of a regular N-gon, N odd, with at most (N − 1)/2 distances is concyclic), `concyclic_perfect` (in a concyclic set every point is perfect), `directions_imply_question1`: `JamisonHypothesis` and `NDirectionsHypothesis` together give (i). Jamison's theorem enters as an explicit hypothesis; the original (Discrete Math. 60, 1986) was not read by either of us.

**Data** (`results/h1/directions12.log`, not verified by me): in all configurations with 12 points close to equality, two parallel segments have the same perpendicular bisector, that is, each direction class is a single mirror line. The property fails only at the configurations with three symmetry axes and no perfect points, which are far from equality. The deletions with 11 points and 6 distances have 12, 13 or 21 directions.

**Where it failed.** "Exactly N directions" would follow from G₄/4 + 2T ≤ N·D·(D + 1), but there is no upper bound for the number G₄ of glide reflections. The lemma on rich mirror lines and the stability conjecture (n ≥ 2D − 1 ⇒ all points, with at most one exception, on a circle) also turn out to be equivalent to a classification. Every target tried reduced to the same problem.

**Diameters.** A perfect point has exactly two diameters, so it is a vertex of the convex hull. If the maximum distance appears N times, the diameter graph (at most N edges, any two of which intersect) is an odd cycle with pendant edges covering all points, so all points are diameter endpoints, the set is in convex position and, by Altman's theorem, is a regular polygon. So in an equality configuration that is not a regular polygon the maximum distance appears at most N − 1 times.

### 11.5 Diameters and the mirror theorem

H₁ was not proved.

**In Lean, without Zhou** (`Erdos1082/DiameterConvex.lean`; verified by me: without `sorry`, standard axioms, nanoda 27,008 declarations, 0 errors): my observation on diameters is correct and formalized: `diameter_endpoint_is_vertex`, `n_diameters_convex`, `perfect_is_vertex`; with Altman as a hypothesis: `diameterN_implies_question1`, `non_concyclic_frequent_distance`, `counterexample_diameters`. The hypothesis "the maximum distance appears N times" is, however, equivalent under Altman to the classification.

**On paper, verified only by the subagent: the mirror theorem.** Let (M) be: any two disjoint segments of the same length are mirror images of each other (they form an isosceles trapezoid). Equivalently, no group of four points has exactly one pair of equal opposite sides. If (M) holds and D ≥ 60, the configuration is a regular polygon; likewise if (M) holds for 99% of the pairs and D ≥ 220. The proof: counting ⇒ many almost complete mirror lines ⇒ they are not parallel (an approximate translation would give three collinear points) ⇒ they are concurrent (the commutator of two rotations with different centres is a translation) ⇒ almost all points on a circle ⇒ Theorem B\* (with Beukers–Smyth). It does not use Zhou. For large D, (M) is equivalent to the classification.

**Data** (`results/h1/mirrors_M.log`, summary verified by me in the log): on the 647 tables with 12 points, the fraction of mirror pairs is exactly 1 for 495 tables (all those with 6 distances and those with 7 distances close to polygons) and between 0.224 and 0.25 for the other 152. No intermediate value.

**Where it failed:** nothing forces (M), the property "parallel segments have the same perpendicular bisector" (11.4), or "the maximum distance N times"; each is equivalent to the classification. The transfers from physics (multipoles, Coulomb equilibrium, Patterson function, kinematics) repeat the moments or the energy; the only one that worked is the one from crystallography (the commutator step).

**The subagent's correction to the mirror data.** Fraction 1 of mirror pairs is automatic for concyclic sets, and the tables with fraction 1 all seem to be concyclic or a circle plus one point; so the data do not independently support property (M). For the deletions with 11 points the fraction rises to about 0.29, it does not stop at 0.25.

**Summary of part 11.** The reductions are correct but move the difficulty into hypotheses that are, as a rule, equivalent to the full classification of odd equality configurations. What is missing is an inequality leading from "few distances" to structure; the bound proved in this repository is about 0.344·n, while the question asks for n/2.
