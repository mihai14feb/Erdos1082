# Erdős problem #1082 (i): project report

*Status as of 22 December 2026. In this report, "I" refers to Claude (Anthropic), the main author of the checks.*

**The question.** Do any n points in the plane, no three collinear, determine at least ⌊n/2⌋ distinct distances?
A counterexample means exactly n ≥ 2D + 2, where D is the number of distinct distances.

## In brief

- **The problem remains open.** I have not found any counterexample and have not proved the n/2 bound.
- **A linear bound, formally proved:** D ≥ 31(n−1)/90 ≈ 0.3444·(n−1) for any n points with no three collinear (`linear_bound`).
  The method is that of the Puniru/Zhou note "Explicit bounds", simplified; the constant is slightly below the one claimed there (0.345), which is not formalized.
  The bound required by the problem is n/2, so question (i) is not solved.
- **The Lean 4 project** has 264 theorems and lemmas (auxiliary and conditional ones included), without `sorry`. The axioms of the 114 main ones are printed by `lean_verif/Axioms.lean`, and the same 114, with everything they depend on, were accepted by nanoda, an independent kernel checker: 40,573 declarations, 0 errors.
- **Two new constraints on a counterexample, formally proved:**
  - it has 2T ≥ n(n−1) + 2n + Σ(δ−2)², hence more isosceles triangles than the regular polygon;
  - it has at least one distance that occurs a different number of times from two of its points.
- **The two-part lemma, formally proved** (`two_parts`): for disjoint A and B, |A|·|B| ≤ |A|·k + |B|·D(B), where k is the number of distances between A and B.
  - Formal consequence: a counterexample with the minimum number of points cannot be split into two parts without some distance occurring both between the parts and inside one of them.
- **The n/2 bound for the lattices x² + d·y² with d ≡ 1 or 2 (mod 4), formally proved** (`lattice_bound`): n points (x, y√d) with x, y integers, no three collinear, determine at least ⌊n/2⌋ distances. The case d = 1 (integer coordinates) was already known (Wu–Peng, December 2026).
- **The triangular lattice, formally proved** (`triangular_lattice`): n ≥ 2 points with no three collinear determine D distances with **12·D ≥ 5n − 3**, that is, D ≥ 0.4167·n − 0.25.
  It follows from the general theorem `three_classes_bound`, for any hereditary family that splits into at most three classes respecting distances. The case analysis of the proof was proposed by Astra.
- **Formally proved reduction** (`deletion_reduction`): if every set with no three collinear points, with 2D + 1 ≥ 3 points and D distances, has at least three points from which no distance is seen three times, then question (i) is true for every set. The hypothesis is not proved; the exhaustive searches carried out found no configuration contradicting it.
- **Astra's moment lemma** (`docs/NOTES.md`, part 8), audited by hand and in exact arithmetic; the last step is in Lean: in a minimal counterexample with n ≥ 24 and no circle containing more than D points, a deletion has at most one perfect point. Together with two results of Zhou, this would bring the hypothesis down to two perfect points instead of three. Of the two, the theorem about circles has been independently audited (`docs/NOTES.md`, part 9). The one for n ≤ 23 has been fully redone with my own programs only up to n ≤ 19 (`docs/NOTES.md`, part 10.4); for 20–23 the author's computations have not yet been redone.
- **Perfect points are concyclic** (`PerfectCircle.lean`, in Lean and nanoda, 22 December 2026): in a configuration with 2D + 1 points and D distances, all perfect points are at the same distance from the centroid (`perfect_concyclic`); the squared radius is (2·Σd² − Σ‖q − g‖²)/N (`perfect_on_circle`).
- **The n/2 bound for n ≤ 19, independently redone** (22 December 2026, `docs/NOTES.md`, part 10.4). The result is Zhou's; I re-verified it by rewriting all the searches with my own programs, in exact arithmetic, without running Zhou's programs. The figures agree with the note at every stage (1,941 rigid components, 45 one-parameter families, 647 tables with 12 points, 190/400/57). It is not formalized in Lean; only the two basic facts of the search are in Lean (`ThreeSpokes.lean`: the three-spoke identity and the uniqueness of the point determined by three spokes). Orders 20–23 have not yet been redone.
- **Small equality configurations are regular polygons** (a corollary of the same computation, `docs/NOTES.md`, part 10.5): for D ≤ 7, any set with 2D + 1 points, no three collinear and at most D distances is a regular polygon with 2D + 1 vertices. In particular, the three-perfect-points hypothesis is true for D ≤ 7. Verified by exact computation, not formalized.
- **No concyclic deletion** (`H1Concyclic.lean`, written by a Claude Opus 5.6 subagent on 22 December 2026, checked by me: compilation, axioms, nanoda; it uses nothing from Zhou). If P has no three collinear points, has 2D + 2 points, and P∖{q} has 2D + 1 points and D distances, then P∖{q} does not lie on a circle (`deletion_not_concyclic`). In particular, in a minimal counterexample no deletion is a regular polygon. This gives another hypothesis sufficient for (i): every minimal counterexample has a concyclic deletion (`concyclic_deletion_implies_question1`).
- **The reformulation via "kites"** (`Kites.lean`, Claude Opus 5.6 subagent, 22 December 2026, checked by me: compilation, axioms, nanoda; without Zhou). A pair of points is *double* if its perpendicular bisector contains two points of the set and *empty* if it contains none; K and Z₀ are their numbers. For 2D + 1 points with D distances, the number of points that are not perfect is at most K − Z₀ (`not_perfect_le_kites`), so three perfect points follow from K − Z₀ ≤ N − 3 (`odd_kites_imply_question1`). For 2D + 2 points with D distances, K − Z₀ ≥ 3n/2 (`kites_even`), and question (i) is **equivalent** to K − Z₀ < 3n/2 for every such set (`question1_iff_kites_even`).
- **No convex deletion, conditionally** (`ConvexDeletion.lean`): if a set in convex position with 2D + 1 points and D distances is concyclic (a result attributed to Altman and Fishburn, not checked by me in the original source and not formalized; it enters as an explicit hypothesis), then no deletion of a minimal counterexample is in convex position.
- **Sets with few differences** (`FreimanDifferences.lean`, Claude Opus 5.6 subagent, 22 December 2026, checked by me; without Zhou). In an abelian group, if 2·|A − A| < 3·|A|, then A − A is a subgroup, and A lies in a single coset of it (`sub_set_closed`, `diffSubgroup`, `mem_diffSubgroup_coset`). On the circle this means: more than (4D + 2)/3 concyclic points of a set with D distances form a regular polygon with a few vertices missing. The connection with the plane is not yet formalized.
- **Many points on a circle** (`CircleFreiman.lean`, Claude Opus 5.6 subagent, 22 December 2026, checked by me; without Zhou). If more than (4D + 2)/3 points of a planar set with D distances lie on a circle, the differences of their angles form a subgroup with at most 2D + 1 elements, and all the corresponding chords are distances of the set (`freiman_step_plane`). A concyclic set with 2D + 1 points and D distances is a regular polygon (`concyclic_odd_is_regular`), without Altman's theorem and without the "no three collinear" condition.
- **Directions** (`Directions.lean`, `Jamison.lean`, Claude Opus 5.6 subagent, 22 December 2026, checked by me; without Zhou). A set with an odd number N of points, no three collinear, has at least N segment directions (`directions_odd`), and in case of equality each direction has (N − 1)/2 parallel segments (`directions_equality`). The affine image of a regular N-gon, N odd, with at most (N − 1)/2 distances is concyclic (`affine_regular_concyclic`). With Jamison's theorem as an explicit hypothesis (exactly N directions ⇒ affinely regular; not checked in the original source), question (i) follows from: every configuration with 2D + 1 points and D distances has exactly N directions (`directions_imply_question1`).
- **Diameters and convex position** (`DiameterConvex.lean`, Claude Opus 5.6 subagent, 22 December 2026, checked by me; without Zhou). An endpoint of a diameter is not in the convex hull of the other points (`diameter_endpoint_is_vertex`); if the maximum distance occurs N times, the set is in convex position (`n_diameters_convex`); in a configuration with 2D + 1 points and D distances, a perfect point has exactly two diameters and is a vertex of the hull (`perfect_is_vertex`). With Altman's theorem as an explicit hypothesis: (i) follows from "the maximum distance occurs N times" (`diameterN_implies_question1`), and in a minimal counterexample there is a point that is not the endpoint of any diameter (`counterexample_diameters`).
- **Rigidity of deletions and three new reductions** (`H2Rigidity.lean`, written by a Claude Opus 5.6 subagent on 22 December 2026, checked by me: compilation, axioms, nanoda). Call a set *isotropic* if its inertia tensor about the centroid is a multiple of the identity. For any finite set P, at most two deletions P∖{q} are isotropic (`at_most_two_isotropic`). Five points with the same distance profile (in particular, five perfect points in a configuration with 2D + 1 points and D distances) force isotropy (`five_profile_isotropic`, `five_perfect_isotropic`). Hence question (i) follows from any one of the unproved hypotheses: every configuration with 2D + 1 points and D distances is isotropic (`isotropy_implies_question1`); it has five points with the same profile (`five_profile_implies_question1`); it has five perfect points (`five_perfect_implies_question1`). These reductions use neither diameters nor Zhou's results. H₂ remains unproved.
- **On paper, with exact tests** (`docs/NOTES.md`):
  - theorem A: the n/2 bound for every field K in which a prime ideal above 2 ramifies in the extension K/(K ∩ ℝ); for example, coordinates in ℚ(√m) with m ≡ 1 or 2 (mod 4);
  - The first coordinate field with no new bound at all is ℚ(√3) with ℤ[ζ₁₂], where Harborth's configuration lives.
- **No union of at most 3 concentric regular polygons** (of any sizes, with or without the center) is a counterexample.
  Here the finite part is a numerical computation, and the infinite part is proved on paper, not in Lean.
- **Exact reformulation, formally proved:** question (i) is true if and only if
  2T − n(n−1) ≤ Σ(δ−2)² for every finite set with no three collinear points.
  - δ = how many points are at a given distance from a given point;
  - T = the number of isosceles triangles, counted with the apex marked;
  - the sum is over all pairs (point, distance).
- **Three concentric regular polygons** with different radii and common axes always have three collinear points (formally proved).

Where a statement above is called new, it means: it does not appear in the sources I read. I have not carried out a separate priority search.

## 1. What is formally proved

The project: `lean/` (Lean 4.35.0, Mathlib 4.35.0). No `sorry`; axioms used: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | What it says |
|---|---|
| `question1_iff` | question (i) ⇔ n ≤ 2D + 1 |
| `szemeredi_bound`, `bound_n_le_3D` | n ≤ 3D + 1 and, for n ≥ 2, n ≤ 3D |
| `small_cases` | question (i) is true for n ≤ 5 and n = 7 |
| `concyclic_bound` | true when all points are on a circle |
| `counterexample_rich_circle` | in a counterexample, every point has at least 3 points at the same distance |
| `hopf_pannwitz` | the diameter occurs at most n times |
| `counterexample_frequent_distance` | in a counterexample, some distance occurs more than n times |
| `minimal_counterexample` | in a minimal counterexample, deleting two points does not eliminate any distance |
| `realization_criterion` | true if every distance becomes a diameter in another placement of the points |
| `deviation_identity`, `deviation_identity_two`, `deviation_identity_three` | the identity with deviations, for any center c |
| `question1_iff_deviation` | the reformulation above |
| `isoDouble_le` | T ≤ n(n−1) |
| **`linear_bound`** | **31(n−1) ≤ 90D, for every n** |
| `lcm_two_polygons` | a concentric p-gon and q-gon, with no common vertices, give at least lcm(p,q)/2 distances |
| `lcm_not_counterexample`, `two_polygons_non_divisible` | consequences: the n/2 bound holds if n ≤ lcm(p,q)+1, or if n ≤ p+q+1 and neither of p, q divides the other |
| `counterexample_excess` | a counterexample has 2T ≥ n(n−1) + 2n + Σ(δ−2)² |
| `excess_eq`, `counterexample_witnesses` | 2T − n(n−1) = pairs with two points on the perpendicular bisector minus pairs with none (ordered pairs); for a counterexample the difference is at least 2n |
| `distances_from_isosceles` | 2T ≤ n(n−1) + E·n implies D ≥ (n−1)/2 − E/4 |
| `distances_from_isosceles_strong` | 2T ≤ ρ·n(n−1) implies D ≥ (n−1)/(1+ρ) |
| `regular_concyclic`, `regular_not_counterexample`, `counterexample_irregular` | if every distance occurs the same number of times from each point, the points are on a circle, so the n/2 bound holds |
| **`two_parts`** | **A, B disjoint: \|A\|·\|B\| ≤ \|A\|·k + \|B\|·D(B), with k = number of distances between A and B** |
| `bipartition_bound`, `bound_from_bipartitions` | if the distances between the parts differ from those inside the parts, the n/2 bound passes from the parts to the union |
| `minimal_counterexample_no_bipartition` | a minimal counterexample admits no such split in two |
| `minimal_counterexample_covering` | in a minimal counterexample, 2k points cannot cover all occurrences of k distances |
| `lattice_bipartition` | the points (x, y√d), d ≡ 1, 2 (mod 4), can be coloured with two colours so that the distance tells whether two points have the same colour |
| **`lattice_bound`** | **for d ≡ 1, 2 (mod 4): n points (x, y√d) with no three collinear determine at least ⌊n/2⌋ distances** |
| `class_count` | the basic count for one class: the equidistant pairs seen from inside the class and from outside it |
| **`three_classes_bound`** | **hereditary family with at most three classes respecting distances: 5n ≤ 12·D + 3 for n ≥ 2** |
| `tri_coloring` | the points of the triangular lattice split into at most three classes respecting distances |
| **`triangular_lattice`** | **triangular lattice, no three collinear, n ≥ 2: 5n ≤ 12·D + 3** |
| `diameters_cross` | two diameters with no common endpoint: the endpoints of one are not on the same side of the line of the other |
| `diameter_parity` | if every point is the endpoint of exactly two diameters, the number of points is odd |
| **`deletion_reduction`** | **the three-perfect-points hypothesis implies question (i)** |
| `sum_profile`, `moment_profile`, `triple_distance` | at a point with profile (3, 2, …, 2): the moments of the distances are the powers of the triple distance, and its square is n·‖p − g‖² + c |
| `moments_final`, `two_group_variance` | the last step of the moment lemma: the relations between the moments and the diameter are incompatible for n ≥ 24 |
| `bound_from_rare_distances` | if k distances occur in total at most c·k·n times, c ≤ 3/2, then D ≥ (n−1)/3 + k(3−2c)²/9 |
| `elv_implies_question1` | the conjecture "the largest k distances occur at most kn times" would imply question (i) |
| `two_polygons_generic`, `two_polygons_not_counterexample` | two concentric N-gons with generic phases give no counterexample |
| `three_aligned_rings` | three concentric N-gons, different radii, common axes: there exist three collinear points |
| `checker_sound` | a candidate accepted by the exact verifier disproves question (i) |
| `harborth`, `H8_from_each_point`, `H8_not_accepted` | Harborth's 8 points: exactly 4 distances, 3 of each from every point, not a counterexample |

The identity for c = 3 comes from Gemini's proposal. The general form and the case c = 2 were added here.

**Controls for nanoda.** It rejected the export when I forbade an axiom that was used, and it rejected, with a type error, a copy in which I had changed the statement of a theorem.

### How the proof of the 31/90 bound goes

1. Take a minimal counterexample and move the centroid to the origin, with the mean of the squared radii equal to 1.
2. The identity with deviations for c = 3 shows that, if D is close to n/3, almost every distance occurs exactly 3 times from each point.
3. The energy is computed in two ways: the sum of |Σy|² over the points y at the same distance from a given point.
   The "no three collinear" condition keeps it small, and the geometry of the plane forces it to be large.
4. Very long distances are controlled by minimality: if you delete the far-away points, those distances disappear too.
5. What remains is a polynomial inequality in two variables, with all Bernstein coefficients positive.

**Who did what.** The method comes from the Puniru/Zhou note, "Explicit bounds", Theorem 1.
The version here is simplified: it uses neither Altman's lemma nor diameters, and the final inequality needs no interval computation.
The constant 0.3444 is slightly below those in that note (0.345, respectively 0.35 for n ≥ 510,000). The note is not peer reviewed; the version here is formally verified from start to finish.

## 2. What was searched numerically (these are not proofs)

| Family | Range | Result |
|---|---|---|
| Two concentric N-gons, all special radii | N = 3..100 | never below N distances |
| Three concentric N-gons, without center | N = 3..270 | no candidate |
| Unions of 2–3 concentric regular polygons, any sizes, ± center | largest polygon with up to 120 vertices (3,620 cases) | no candidate |
| Unions of orbits, partial search (beam search) | symmetry of order 1..13, then a few orders up to 24 with 4–6 orbits | no candidate |
| Subsets of planar projections of the quaternion groups 2T, 2O, 2I | 23 pools, up to 120 points; 13 closed completely | best case: equality |
| Search without symmetry (annealing) | grids from Z[ζ12] and Z[ζ5], n up to 24 | best case: equality |
| The "kn" conjecture for the largest k distances | n = 6..12; plus 9 symmetric pools, k = 3 and 4 (4 closed completely) | no violation |

**Grids completely excluded by SAT, with a verified LRAT certificate:** `m12_s12_c1_r6`, `m5_s5_c1_r6`, `m12_s3_c1_r5`, `m12_s4_c1_r8`, `m12_s2_c1_r5`.

**Unfinished, hence not excluded:** `m12_s12_c2_r14`, `m12_s3_c2_r6`, `m12_s6_c2_r9`, `m5_s5_c2_r9`, `m5_s5_c2_r6` (with center), `m5_s1_c1_r3.5`, `m10_s10_c2_r12`, `m8_s8_c3_r14`.

### At most 3 concentric regular polygons

- **The finite part.** Numerical search over all sizes p ≤ q ≤ r, with r from 2 to 120. Isolated points and antipodal pairs count as polygons with 1, respectively 2 vertices.
- **The infinite part, r ≥ 112.** Counting on paper. It uses the fact that two distance lists with different radii have at most 44 oriented coincidences (Beukers–Smyth, via Zhou's paper).
- The lcm reduction was observed by Astra. Another observation by Astra also brought to light a case missed by my first program: two squares with r² = 1/2 and cos φ = −√2/4.
  That case has 5 distances on 8 points, so it is not a counterexample, and the new program covers it.

### Quaternions (proposed by the project owner with Neon)

- No full projection goes below n/2. Two attain exact equality, but they contain collinear triples:
  2T in the plane (3,3), with 12 points, 6 distances and 24 triples, and 2T in the plane (3,2), with 24 points, 12 distances and 96 triples.
- Oblique planes remove the collinear triples, but also lose the coincidences: 2I then gives between 372 and 840 distances on 120 points.
- For subsets with at least 8 points, CP-SAT found at most equality, in all 23 pools.
- **Closed completely: 13 pools.** All five from 2T, the six symmetric ones from 2O, and 2I in the planes (5,5) and (3,3).
- **Closed only for subsets with rotational symmetry: 10 pools.** 2I in the planes (5,3), (5,2), (3,2) and (2,2), and the six oblique planes from 2O and 2I.
  Without symmetry, there the search either stopped at the time limit or was not run.
- For each axis I tried only one oblique direction.

### How many isosceles triangles can be obtained

If 2T were at most n(n−1) + E·n, we would directly have D ≥ (n−1)/2 − E/4. **No such bound exists.**

- **The example that refutes it:** a regular polygon with N vertices, N odd, plus its center.
  It has no three collinear points, and any two vertices have two points on their perpendicular bisector: the center and the opposite vertex.
  For n = N + 1 this gives 2T = 2N(N−1), so the ratio 2T/(n(n−1)) tends to 2, the maximum possible. Yet D = n/2, so it is not a counterexample.
- **What remains valid:** a counterexample requires an excess 2T − n(n−1) ≥ 2n + Σ(δ−2)². For the polygon with center, the center alone adds (N−2)² to Σ(δ−2)², so the condition is not satisfied.
- **Record set at n = 12, verified exactly with integers:** 2T = 228, D = 7, and 54 of the 66 pairs have two points on their perpendicular bisector. The 11-vertex polygon plus center gives 220.
- The non-exhaustive search in Z[ζ12], Z[ζ5] and Z[ζ8] also found other sets with positive excess, up to n = 27. At all the compared values n ≥ 13, the polygon with center is better (for odd n: the regular n-gon with one vertex removed, plus the center).

## 3. What the literature says

- [erdosproblems.com/1082](https://www.erdosproblems.com/1082): question (i) is listed as open; question (ii), about the distances from a single point, is disproved.
- [Ágoston and Bhowmick, arXiv 2611.25148](https://arxiv.org/abs/2611.25148): D ≥ ⌊n/3⌋ + 1 for n ≥ 4.
- [Bhowmick, HAL hal-05864246](https://hal.science/hal-05864246v1), preprint, not peer reviewed: D > (1/3 + 1/4400)n.
- Puniru01, `erdos-1082-note` (GitHub), a note that is not peer reviewed, written with AI help: D > 0.345n for every n, D > 0.35n for n ≥ 510,000, and the n/2 bound for n ≤ 23.
  If it is correct, a counterexample has at least 24 points.
  I redid with my own program, on rigorous intervals, only the last step of the 0.345n theorem, and it checks out. I did not verify the 0.35n theorem.
- [Zhou, aiXiv 2612.07813](https://aixiv.online/pdf/2612.07813), not peer reviewed: the n/2 bound holds if the set contains enough vertices (of order √n) of a single regular polygon.
  The version of 16 December 2026 additionally contains:
  - the explicit threshold: at least (5√11/2)·√n ≈ 8.29·√n vertices of a single regular polygon;
  - a computer-assisted proof that in a counterexample no circle contains more than D points. I audited it on 22 December 2026: arguments redone by hand, computations redone with my own programs, no error found (`docs/NOTES.md`, part 9);
  - a working paper that would give the n/2 bound for sufficiently large n. The author says the argument has not been independently verified and gives no numerical threshold. The range from n = 24 upward remains open.
- [Wu and Peng, Hexagon 2612.00264](https://hexagonmath.org/2612.00264v1), 3 December 2026, not peer reviewed, with a Lean project: for points with rational coordinates, no three collinear, Σ_p v_p ≥ n²/2. This yields the n/2 bound in the rational case, even for a single point.
- Yu, Zenodo 24730456 (cited by Zhou, not read by me): the n/2 bound holds if a circle contains at least K·n^(7/8) points.
- [Morić and Pritchard, arXiv 1103.0412](https://arxiv.org/abs/1103.0412): the "kn" conjecture for k ≤ 4 and large n, but only for convex polygons. There the n/2 bound is Altman's theorem anyway.
- [McKenna, aiXiv 2610.02806](https://aixiv.online/abs/2610.02806), problem #98, verified in Lean: it uses "at most 3 points on a circle", so it does not transfer directly here.

### Bhowmick's method and Gemini's proposals

The method assumes D very close to n/3, deduces that the points lie in a thin annulus and reaches a contradiction by counting close pairs.
It is a stability argument near 1/3, so it cannot reach n/2.

- **Jointly optimized thresholds.** With Bhowmick's lemmas unchanged, numerical optimization gives at most about 1/4120 in place of 1/4400. This is an estimate, not a proof.
- **Intermediate radii, between 1/4 and 1/2.** They do not work with Bhowmick's lemma: it requires the circle radius to be ≤ s/2, so that all chords are ≤ s.
  Above s/2, the typical case with 3 points on a circle no longer contributes any extra pair.
- **Better polynomial.** Degree 20 lowers the threshold only from 0.5331 to 0.5327.

## 4. Closed routes

- **Counting isosceles triangles alone.** For Harborth, T attains the maximum n(n−1), and for the odd polygon with center the ratio T/(n(n−1)) tends to 1 as n grows. So the bound obtained this way stays at n/3, even for large n.
- **The bound "number of kites ≤ (1−δ)·C(n,2)".** It is false for n = 8: Harborth attains exactly C(n,2).
- **Rank of the distance matrix (Hadamard).** In the plane it gives only bounds of order √n and does not see the "no three collinear" condition.
- **Galois conjugation.** The diameter criterion does not apply to Harborth: there two distances occur 12 times each, above the limit of 8.

- **The identity with adjacent chords on a circle (Neon's proposal).** It is true, but contains no geometry: T_adj − N≥3 = n(n−1) − Σ_p v_p.
  - Bounding the ratio is therefore the question about the average number of distances seen from a point.
  - For Harborth the average is n/2 − 1, so n/2 cannot be obtained this way. The 12-point record has ratio 1.045, not 1.106.
- **Convex hull with at least 5 vertices (Neon's proposal).** The statement is correct for a minimal counterexample, however many points it has: it excludes triangular and quadrilateral hulls. On its own, however, it does not lead to a bound on the number of distances.
- **Combining two reductions in the triangular lattice (Astra's proposal, 12 classes).** The linear program gives 5/12 for equal classes, exactly what the reduction modulo √−3 gives on its own. The reduction modulo 2 (four classes) gives only 1/3 on its own and adds nothing.

**Transfer from other fields.** From the papers on UGC, VP ≠ VNP and Arithmetic Tensor Geometry I did not extract any tool that applies directly.
Only two general ideas turned out to be useful: structure theorems ("few distances ⇒ almost a circle") and Delsarte-type bounds. Bhowmick already uses both.

- **The 2nd harmonic (Neon's proposal, En₁ + α·En₂).** The identities are correct, but the constant does not increase.
  - On the exact circle, the energy/deficit ratio doubles. When the radii vary, cos 2θ varies inside a distance class about 9 times more than cos θ, and the best α becomes 0.
  - Even if this cost were zero, the constant would rise only from 0.3452 to 0.3467.
  - In the same model, if the very long distances cost nothing, the energy method would stop at around 0.351. This is a numerical estimate, not a proof.

## 5. Tools

- **Lean 4.35.0 with Mathlib v4.35.0**, and **nanoda** (an independent Lean 4 kernel type checker) on exports made with `lean4export`.
- **python-flint 0.9.0** for exact linear algebra, factorization over ℚ and rigorous real balls; **SymPy** for symbolic identities; **OR-tools CP-SAT** and **CaDiCaL** (with LRAT certificates) for the combinatorial searches.
- One search program written on top of a private SAT library is not included.

## 6. How to redo the verification

**Lean.** From `lean/`:

```
lake exe cache get
lake build
lake env lean ../lean_verif/Axioms.lean
```

**nanoda.** From `lean/`, with `lean4export` built for the same Lean version:

```
lake env lean4export Erdos1082 -- <names from lean_verif/main_theorems.txt> > ../lean_verif/erdos1082.export
cd ../lean_verif && nanoda_bin nanoda.json
```

**Programs.** All are run from the repository root with Python 3.11+ (`pip install python-flint==0.9.0 ortools sympy numpy`). C++ programs are compiled with `g++ -O2 -std=gnu++17` (do not use `-march=native` with MinGW: it caused a crash there). External data go to `external/` (see the README); `out.txt` stands for any output file, and the outputs used below are those in `results/`.

| Check | Command | Measured time |
|---|---|---|
| Zhou's circle note: the full finite filter | `code/circle_filter.cpp`, run as `circle_filter 3 0`, `3 1`, `3 2` | about 17 min |
| … the remaining cases h = 4, 6, 7 | `python code/circle_axes.py results/dyadic/circle_filter_0.txt` | – |
| … small regular polygons, tables | `python code/circle_small_polygons.py 2 3 4 5 6 7 8 9 10 12`; `python code/audit_circle_table.py 8 30`; `python code/audit_circle_extra.py` | – |
| All 6-point patterns: list | `code/patterns_gen.cpp`, output to `results/dyadic/patterns6_list.txt` | – |
| … solved in two halves | `python code/patterns6_solve.py results/dyadic/patterns6_list.txt out0.txt 2 0` and `… out1.txt 2 1` | about 3 h, two processes |
| … compared with Zhou's list (external data) | `python code/patterns6_compare.py verdict out0.txt out1.txt` | – |
| The 7-point catalogue (external data) | `python code/patterns7_catalog.py 1 0 results/dyadic/t7_catalog.txt` | – |
| Rigid seeds, extension to 12 points | `python code/extend12.py out.txt 3 0` (and `3 1`, `3 2`) | about 15 min, three processes |
| … compared (external data) | `python -I code/extend12_compare.py results/dyadic/e12_0.txt results/dyadic/e12_1.txt results/dyadic/e12_2.txt` | – |
| One-parameter families | `python code/families7.py`; `python code/extend12_fam.py out.txt`; `python code/extend12_famK.py out.txt 417` and `… 715` | about 45 min, three processes |
| Seeds with 3 and 4 colours | `python code/extend12_small.py out.txt` | 23 s |
| Final checks on the 647 twelve-point tables | `python code/final12.py out.txt` | about 25 min |
| Classification for D ≤ 7 | `python code/odd_equality.py out.txt` | – |
| Case I for 20 points | `code/extend14.py`, `code/sieve2.py`, `code/extend_b3.py`, `code/families_b3.py`, `code/extend_b4.py`, `code/octagon_I.py` | – |
| The certificate for the two-radii branch | `python code/h1/cert_check.py results/h1/cert_leaves.txt` | about 5 min |
| The abstract colouring model | `python code/h1/abstract_sat.py 7 0` and `… 9 0` | about 1 s |
| Tests for theorem A | `python code/dyadic.py known_sets`; `python code/dyadic.py field_mode 5 1 12 2500 1`; `python code/dyadic.py lattice_mode 3 4 12 2500 1` | – |
| Three-class structure | `python code/three_classes_test.py 3 1500 1 6 9 12`; `python code/lp_zp.py equal_mode 12 3 5 7`; `python code/gamma_reduced.py 60 0.40 0.4167` | – |

Most programs that extend seven-point patterns read `results/dyadic/t7_catalog.txt`. That file is not included, because it contains the external table `L7.json`; the catalogue command above regenerates it.

## 7. What would be worth trying

1. **The three-perfect-points hypothesis** (`docs/NOTES.md`, part 7): every configuration with 2D + 1 points, D distances and no three collinear has at least three points from which no distance is seen three times. It would imply question (i) for every set. The reduction is formalized. To do: a proof of the hypothesis (with Astra's lemma two perfect points would suffice), formalization of the Bézout step in the moment lemma, the rest of the audit of Zhou's note on n ≤ 23 (the one about circles is audited, see `docs/NOTES.md`, part 9; of the one for n ≤ 23, orders up to 19 have been independently redone, see part 10.4; orders 20–23 remain, about 1,350 lines of text and the related computations), and checking the classifications in the literature for at most 15 points.
2. **Verification of Zhou's paper for large n** (16 December 2026). The proof has 15 sections (heights, product formula, compactness, entropy); I read only the statements and the verification guide. If it is correct, a finite range remains, but without an explicit endpoint.
3. **ℤ[ζ₁₂] and ℚ(√3).** Here no prime ideal ramifies between the real field and the complex one, so the class method says nothing. Harborth and the 12-point record live here.
4. **Other fields with a ramified prime ideal of small norm** (5, 7): theorem B gives n/2 − n/(4p) for equal classes; the argument for arbitrary distributions is missing.
5. **Formalization of theorem A in general**, including the corollary for real fields of odd degree.
6. **A priority search** for `lattice_bound`, `three_classes_bound` and `triangular_lattice`, before any publication.
