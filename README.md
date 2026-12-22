# Erdős problem #1082 (i): partial results, a Lean 4 formalization, and independent checks

**Status: the problem remains open.** Nothing in this repository solves it. The repository collects partial
results, formal reductions, independent re-verifications of other people's computations, and a record of
approaches that failed.

> **Question (i) of [Erdős problem #1082](https://www.erdosproblems.com/1082).** Do any *n* points in the plane,
> no three on a line, determine at least ⌊*n*/2⌋ distinct distances?

Throughout, *D* is the number of distinct distances of a point set. A counterexample would be a set with
*n* ≥ 2*D* + 2 points. An *odd equality configuration* is a set with 2*D* + 1 points, no three collinear and
exactly *D* distances (regular polygons with an odd number of vertices are examples). A point is *perfect* if it
sees every distance exactly twice.

This is AI-assisted work (see [Provenance](#provenance-and-credits)). Novelty has **not** been checked
systematically against the literature. Corrections are welcome.

## Contents

| Folder | What it contains |
|---|---|
| `lean/` | Lean 4 + Mathlib project, 264 theorems and lemmas, no `sorry`, standard axioms only |
| `lean_verif/` | the file that prints the axioms of the main theorems, and a sample configuration for the independent kernel checker nanoda |
| `code/` | exact-arithmetic programs (Python with python-flint, C++) used for the computational checks |
| `results/` | outputs of those programs (large files omitted; each can be regenerated) |
| `docs/REPORT.md` | full project report: every result, its level of verification, literature, how to re-run |
| `docs/NOTES.md` | mathematical notes: proofs on paper, the audits, the failed attacks |

## What is established, and at which level

### 1. Proved in Lean 4 (checked by the Lean kernel and by nanoda)

Unconditional statements:

- **A linear bound**, `linear_bound`: *D* ≥ 31(*n* − 1)/90 for *n* points with no three collinear. The method
  follows Theorem 1 of Zhou's note "Explicit bounds" in a simplified form; the constant is slightly weaker than
  the one stated there. It is far from the required *n*/2.
- **Lattices**, `lattice_bound`: the *n*/2 bound holds for point sets in the lattices *x*² + *d*·*y*² with
  *d* ≡ 1, 2 (mod 4). `triangular_lattice`: for the triangular lattice, 12·*D* ≥ 5*n* − 3.
- **The two-part lemma**, `two_parts`, and its consequence for a minimal counterexample.
- **Structure of equality configurations**: perfect points lie on one circle centred at the centroid
  (`perfect_concyclic`); a perfect point is the endpoint of exactly two diameters and a vertex of the convex
  hull (`perfect_is_vertex`); a concyclic set with 2*D* + 1 points and *D* distances is a regular polygon
  (`concyclic_odd_is_regular`).
- **Structure of a minimal counterexample** *P* (with *n* = 2*D* + 2): every deletion *P*∖{*q*} is an odd equality
  configuration; no deletion is concyclic (`deletion_not_concyclic`); at most two deletions are isotropic
  (`at_most_two_isotropic`).
- **Counting identities**: for 2*D* + 2 points with *D* distances, *K* − *Z*₀ ≥ 3*n*/2 (`kites_even`), where *K* is the
  number of pairs whose perpendicular bisector contains two points of the set and *Z*₀ the number of pairs whose
  bisector contains none. A set with an odd number *N* of points, no three collinear, has at least *N* segment
  directions (`directions_odd`).
- **Freiman-type step on a circle**, `freiman_step_plane`: more than (4*D* + 2)/3 concyclic points of a set with
  *D* distances form a regular polygon with some vertices missing.

Reductions: question (i) **would follow** from any one of the following *unproved* hypotheses.

| Hypothesis (unproved) | Lean theorem |
|---|---|
| every odd equality configuration has at least three perfect points | `deletion_reduction` |
| every odd equality configuration is isotropic / has five points with the same distance profile / has five perfect points | `isotropy_implies_question1`, `five_profile_implies_question1`, `five_perfect_implies_question1` |
| every minimal counterexample has a concyclic deletion (since no deletion is concyclic, this is again equivalent to (i)) | `concyclic_deletion_implies_question1` |
| *K* − *Z*₀ ≤ *N* − 3 for every odd equality configuration | `odd_kites_imply_question1` |
| *K* − *Z*₀ < 3*n*/2 for every set with 2*D* + 2 points and *D* distances (this one is **equivalent** to (i)) | `question1_iff_kites_even` |

Conditional on classical theorems that enter as **explicit hypotheses** (they are not formalized here, and the
original papers were not consulted, only secondary sources):

- Altman–Fishburn (a convex odd equality configuration is a regular polygon): `deletion_not_convex`,
  `diameterN_implies_question1`, `counterexample_diameters`.
- Jamison (exactly *N* directions ⇒ affinely regular): `directions_imply_question1`.

### 2. Verified by exact computation (not formalized)

- **The bound for *n* ≤ 19, re-verified independently.** The result is due to Zhou (computer-assisted note for
  *n* ≤ 23). All searches were re-implemented from the text of the note, in exact arithmetic over number fields,
  without running the author's programs; every intermediate count agrees (for example 1,941 rigid components,
  45 one-parameter families, 647 twelve-point tables, final counts 190/400/57). See `docs/NOTES.md`, section 10.
- **Classification for *D* ≤ 7**: every set with 2*D* + 1 points, no three collinear and at most *D* distances is a
  regular polygon. In particular every such set has only perfect points.
- **Zhou's circle theorem** (no circle contains more than *D* points of a counterexample) was audited: the
  arguments were re-derived by hand and the computations re-done with independent programs; no error was found.
  Some of these checks use floating point (stated in the notes).
- **The first chain for 20 points** (seven-point seeds inside a 14-point subset) was re-done as well. The rest of
  the cases *n* = 20–23 was **not** re-verified.

### 3. On paper only, not independently checked

Marked as such in `docs/NOTES.md`: a circle bound without Zhou's theorem (at most (4*D* + 2)/3 points on a circle
for *D* ≥ 40, using a theorem of Beukers and Smyth), a "mirror" theorem, and threshold results proposed by a
collaborating assistant. **Do not rely on these.**

### 4. Negative results

- Purely metric arguments cannot prove that an odd equality configuration has a perfect point: the regular
  hexagon with its centre (7 points, 3 distances, no perfect point) satisfies every metric identity and violates
  only "no three collinear".
- Local rules alone do not suffice either: there are edge colourings of *K*₇ and *K*₉ satisfying "at most two
  points on a bisector", "two circles meet in at most two points" and "no monochromatic *K*₄" with no perfect
  vertex (`code/h1/abstract_sat.py`).
- Each reformulation tried (kites, directions, mirror lines, stability) turned out to be equivalent to the full
  classification of odd equality configurations. The missing ingredient is an inequality that turns "few
  distances" into structure.

## How to check

Lean (Lean 4.35.0, Mathlib v4.35.0):

```
cd lean
lake exe cache get
lake build
lake env lean ../lean_verif/Axioms.lean
```

The last command prints, for each main theorem, `[propext, Classical.choice, Quot.sound]`.
For an independent kernel check, export the declarations with `lean4export` and run
[nanoda](https://github.com/ammkrn/nanoda_lib) with `lean_verif/nanoda.json`; the 114 main theorems and
everything they depend on (40,573 declarations) were accepted with 0 errors.

Programs: Python 3.11+, `python-flint` 0.9.0, `ortools`; a C++17 compiler with GNU extensions (`-std=gnu++17`) for the `.cpp` files. They are run
from the repository root. Programs that compare against external data expect it under `external/`
(not included):

- Zhou's repository, <https://github.com/Puniru01/erdos-1082-note>, commit `1e075b0`, as `external/zhou_repo`;
- the seven-point pattern table `L7.json` from <https://github.com/alonamit1729/planar-distance-sets>
  (SHA-256 `20c9ee087b99a82c3ddf145f62c31afb78ffa96cd09128c26c419996574acb6c`), as `external/amit_L7/L7.json`.

The exact commands and running times are in `docs/REPORT.md`.

## Provenance and credits

- The mathematics audited here is largely due to **Zhou** (GitHub user Puniru01): the notes on circles,
  diameters and the finite cases *n* ≤ 23, and the method behind the linear bound. Those notes are unrefereed.
- The seven-point pattern catalogue is by **Amit and Claude** (`L7.json`).
- The programs, the Lean proofs and the notes in this repository were written by **Claude** (Anthropic): a main
  agent and a Claude Opus subagent, directed by the repository owner. Several ideas came from a GPT-based
  assistant referred to as "Astra" (the deletion reduction, the moment lemma, the three-class case analysis) and
  from a Gemini-based assistant; they are credited where used.
- Classical results used as hypotheses: Hopf–Pannwitz (formalized here), Altman, Fishburn, Jamison,
  Beukers–Smyth (not formalized here).

## Caveats

- 264 counts all Lean theorems and lemmas, including auxiliary and conditional ones; it is not a measure of
  progress on the problem.
- "Verified by exact computation" means re-computed with independent code, not formally proved.
- Priority and novelty were not checked systematically. The reformulation through isosceles triangles and the
  direction bound are essentially classical.

## License

The contents of this repository are released under the [Apache License 2.0](LICENSE). External material that the
programs can read (Zhou's repository, the table `L7.json`) is not included and is not covered by this license.
