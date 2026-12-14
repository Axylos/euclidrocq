# Audit of `src/SystemE_Core.v` against Avigad–Dean–Mumma §3.3–3.7

An independent check of the 78 rule fields of `SystemE_Core.v` and the 8 fields of
`Magnitude.v`. Each one was compared with the printed paper (arXiv 0810.4315, §3.3–3.7),
Avigad's errata page and LeanEuclid. Each was also checked for truth in the standard
Euclidean plane R².

## Summary

| Status | Count |
|---|---|
| MATCH | 72 |
| INTENDED DEVIATION (documented in the source) | 5 |
| UNDOCUMENTED DEVIATION (correct; fixes a paper typo) | 1 (`lines_intersect`) |
| MISMATCH (transcription error) | **0** |
| FALSE in R² | **0** |

- **Truth in R²:** every field holds in R² under the intended interpretation, so the axiom set has a model and is **consistent**.
  - The model uses magnitudes = nonnegative reals with the usual + and <, `right_angle` = π/2, and degenerate angles (vertex equal to an endpoint) = 0.
  - **51 fields** were verified by z3, with 0 unknowns left.
  - **27 fields** and the 8 Magnitude axioms were checked by hand.
- **Proved lemmas:** `pasch_3` and `between_not_trans` were also z3-verified in R².
- **Paper misprint:** z3 confirms that the printed §3.4 intersection rule 4 is false. It gives the same concentric-circle counterexample already recorded in the source.

## Interpretation used

- **Points and lines:**
  - Points are elements of R².
  - A line is a triple (A,B,C) with A²+B²>0. Two lines are equal when their triples are proportional (same set).
  - `on_line p L` ⇔ A·px+B·py+C = 0.
  - `same_side p q L` ⇔ (A·px+B·py+C)(A·qx+B·qy+C) > 0.
- **Betweenness:** `between a b c` ⇔ cross(b−a, c−a) = 0 ∧ (b−a)·(c−b) > 0. This is strict, so it implies a≠b≠c≠a.
- **Circles:**
  - A circle is (centre o, radius r>0).
  - `on_circle` means |p−o| = r, and `inside_circle` means |p−o| < r.
  - `is_centre p α` means p = o.
- **Intersection predicates** (all transversal, §3.1):
  - `intersects_line` holds when the two lines are not parallel (and so not equal): exactly one common point.
  - `intersects_circle L α` holds when dist(o, L) < r: two common points.
  - `circles_intersect` holds when |r₁−r₂| < |o₁o₂| < r₁+r₂: two common points.
- **Magnitudes:**
  - `length` = Euclidean distance.
  - `area` = |det|/2.
  - `angle a b c` = the angle between b→a and b→c in [0,π]. It is 0 if a = b or c = b.
  - `right_angle` = π/2.
  - Each magnitude sort is R≥0, which satisfies all 8 `Magnitude` fields (§3.5's ordered-monoid laws).

## Field-by-field table

Key: **z3** = z3 returned `unsat` for hypotheses ∧ ¬conclusion, with a separate check that the hypotheses alone are `sat` (not vacuous). **z3/W** = z3 after a without-loss-of-generality normalisation by a similarity transformation (see Method). **hand** = manual argument.

### Constructions (§3.3) — 20 fields

| Field | Paper | Status | R² | Notes |
|---|---|---|---|---|
| distinct_points | Points 1 | MATCH | hand | A finite set of points, lines and circles cannot cover R². |
| exists_distincts_points_on_line | Points 2 | MATCH | hand | `line_not_in L Ls` is required. Without it, Ls ∋ L would make the rule false. Each other line meets L in ≤1 point and each circle in ≤2. |
| exists_point_between_points_not_on_line | Points 3 | MATCH | hand | The open segment is infinite, and L ∉ Ls is enforced. |
| extend_point_not_on_line | Points 4 | MATCH | hand | The ray beyond c is infinite. |
| distinct_point_same_side | Points 5 | MATCH | hand | An open half-plane is not covered by finitely many curves. L ∈ Ls is harmless. |
| exists_distinct_point_opposite_side | Points 6 | INTENDED DEV. | hand | The paper's "same side" typo is corrected to ¬same_side ∧ ¬on. Documented. |
| exists_distinct_point_on_circle | Points 7 | MATCH | hand | α ∉ Cs is enforced. Each line or other circle meets α in ≤2 points. |
| exists_distinct_point_inside_circle | Points 8 | MATCH | hand | The open disc is not covered. α ∈ Cs is harmless because inside implies not on. |
| exists_distinct_point_outside_circle | Points 9 | MATCH | hand | |
| line_from_points | L&C 1 | MATCH | hand | |
| circle_from_points | L&C 2 | MATCH | hand | |
| intersection_lines | Int. 1 | MATCH | hand | |
| intersection_circle_line | Int. 2 | MATCH | hand | Redundant: it follows from Int. 3. |
| intersections_circle_line | Int. 3 | MATCH | hand | |
| intersection_circle_line_between_points | Int. 4 | MATCH | hand | By the intermediate value theorem on segment bc; b≠c follows. |
| intersection_circle_line_extending_points | Int. 5 | MATCH | hand | The ray from b away from c leaves the disc. `between a b c` matches "b between a and c". |
| intersection_circles | Int. 6 | MATCH | hand | Redundant: it follows from Int. 7. |
| intersections_circles | Int. 7 | MATCH | hand | |
| intersection_same_side | Int. 8 | MATCH | hand | Transversal circles are not concentric, so c≠d and L is the line of centres. The two common points are mirror images across L and lie off it. The paper calls this rule derivable. |
| intersection_opposite_side | Int. 9 | MATCH | hand | Same argument as Int. 8. |

### Diagrammatic (§3.4) — 30 fields

| Field | Paper | Status | R² | Notes |
|---|---|---|---|---|
| two_points_determine_line | Gen. 1 | MATCH | z3 | |
| centre_unique | Gen. 2 | MATCH | z3 | |
| center_inside_circle | Gen. 3 | MATCH | z3 | |
| inside_not_on_circle | Gen. 4 | MATCH | z3 | |
| between_symm | Betw. 1 | MATCH | z3 | |
| between_same_line_out | Betw. 2 | MATCH | z3 | |
| between_same_line_in | Betw. 3 | MATCH | z3 | |
| between_trans_in | Betw. 4 | MATCH | z3 | |
| between_trans_out | Betw. 5 | MATCH | z3 | |
| between_points | Betw. 6 | MATCH | z3 | "c between a and b" is `between a c b`, which is correct. |
| (lemma between_not_trans) | Betw. 7 | proved | z3 | |
| same_side_rfl | SS 1 | MATCH | z3 | |
| same_side_symm | SS 2 | MATCH | z3 | |
| same_side_not_on_line | SS 3 | MATCH | z3 | |
| same_side_trans | SS 4 | MATCH | z3 | |
| same_side_pigeon_hole | SS 5 | MATCH | z3 | |
| pasch_1 | Pasch 1 | MATCH | z3 | |
| pasch_2 | Pasch 2 | MATCH | z3 | |
| (lemma pasch_3) | Pasch 3 | proved | z3 | The Coq proof from Pasch 1 and SS 2–3 was checked and is correct. |
| pasch_4 | Pasch 4 | MATCH | z3 | |
| triple_incidence_1 | TI 1 | MATCH | z3 | Argument order matches the paper. |
| triple_incidence_2 | TI 2 | MATCH | z3 | |
| triple_incidence_3 | TI 3 | MATCH | z3 | |
| circle_line_intersections | Circle 1 | MATCH | z3 | |
| circle_points_between | Circle 2 | MATCH* | z3 | *The paper's "inside or on" is written ¬outside (see note N1). |
| circle_points_extend | Circle 3 | MATCH* | z3 | N1 applies. |
| circles_intersections_diff_side | Circle 4 | MATCH | z3/W | Normalised with a=(0,0) and b on the x-axis. |
| intersection_lines_opposing | Inters. 1 | MATCH | z3 | |
| intersection_circle_line_1 | Inters. 2 | MATCH* | z3 | N1 applies. |
| intersection_circle_line_2 | Inters. 3 | MATCH | z3 | |
| intersection_circle_circle_1 | Inters. 4 | INTENDED DEV. | z3 | "a on or inside α" is replaced by "a on α". The printed version is FALSE: z3 gives α=(0,0,r=1), β=(0,0,r=½), a=(0,0), b=(0,−¾). Documented. N1 applies to b. |
| intersection_circle_circle_2 | Inters. 5 | MATCH | z3 | |

### Metric (§3.5) — 9 fields, plus Magnitude.v

| Field | Paper | Status | R² | Notes |
|---|---|---|---|---|
| zero_segment_if / zero_segment_onlyif | M1 | MATCH | hand | |
| segment_symmetric | M3 | MATCH | hand | |
| angle_symm | M4 | MATCH | hand | Uses the paper's hypotheses (a≠b, a≠c). These are true for any convention that makes the degenerate angle symmetric, such as 0. |
| angle_range | M5 (upper half) | MATCH | hand | The lower half is the lemma `angle_nonneg`. Values lie in [0,π] and the degenerate value is 0. |
| degenerated_area | M6 | MATCH | z3 | |
| area_symm_1 / area_symm_2 | M8 | MATCH | z3 | |
| area_congruence | M9 | MATCH | hand | The three sides fix the area (Heron's formula), so the rule holds even without the angle hypotheses. |
| Magnitude.v (8 fields) | §3.5 preamble | MATCH | hand | R≥0 satisfies all 8. Right identity follows from left identity plus commutativity. `mzero_least` (¬x<0) together with totality gives 0≤x. Items M2, M7 and M5-lower are correctly proved as lemmas. |

### Transfer (§3.6) — 18 fields

| Field | Paper | Status | R² | Notes |
|---|---|---|---|---|
| between_if | Seg 1 | MATCH | z3 | Lengths are variables l≥0 with l² = d². |
| equal_circles | Seg 2 | MATCH | z3 | |
| point_on_circle_if / point_on_circle_onlyif | Seg 3 | MATCH | z3 | The `_if` direction is redundant given Seg 2 plus `circle_from_points`, as the paper itself notes. |
| point_in_circle_if / point_in_circle_onlyif | Seg 4 | MATCH | z3 | |
| degenerated_angle_if / degenerated_angle_onlyif | Ang 1 | MATCH | z3 | ∠bac = 0 is encoded as cross = 0 ∧ dot > 0. |
| sum_angles_if / sum_angles_onlyif | Ang 2 | INTENDED DEV. | z3/W | Reads "a≠q" as a≠b. Documented. Normalised with a=0, b=(1,0), \|c\|=\|d\|=1 and c above the x-axis. The sum is encoded by the cosine addition formula plus sin(θ₁+θ₂) ≥ 0. |
| perpendicular_if / perpendicular_onlyif | Ang 3 | MATCH | z3 | Encoded with cosines; right angle ⇔ dot = 0. |
| equal_angles | Ang 4 | MATCH | z3/W | Normalised with a = 0. |
| lines_intersect | Ang 5 | **UNDOCUMENTED DEV.** | z3/W | See D1. Normalised with b=0, c=(1,0) and unit direction vectors. ∠abc+∠bcd < π ⇔ cos∠abc + cos∠bcd > 0. Both conjuncts were verified. |
| degenerated_area_if / degenerated_area_onlyif | Area 1 | MATCH | z3 | |
| sum_areas_if / sum_areas_onlyif | Area 2 | MATCH | z3 | |

### Superposition (§3.7) — 1 field

| Field | Paper | Status | R² | Notes |
|---|---|---|---|---|
| superposition | §3.7 + errata | INTENDED DEV. | hand | The single errata rule is stated as an existential, so freshness is not enforced. Documented. The rule is true in R²: let a′=d, put b′ on ray d→g (any direction on L if g=d) at distance \|ab\|, and put c′ in h's half-plane so that \|b′c′\|=\|bc\| and \|c′d\|=\|ca\|. This is possible because abc is non-degenerate. SSS then gives ∠db′c′ = ∠abc. b′≠d because ab>0, so ¬between b′ d g holds. |

## Confirmed MISMATCHES and FALSE-in-plane rules

**None.** No field is a transcription error that changes the meaning, and no field is false in R².

### D1. `lines_intersect` silently corrects a paper typo (not documented)

- **The printed rule:** the paper's §3.6 diagram-angle 5 says "a and d are on the same side of **N**".
- **Why it is a typo:** d is on N, and same-side implies not-on (SS 3). The printed hypothesis is therefore unsatisfiable, so the rule as printed would be vacuous: no parallel postulate at all.
- **What Coq uses:** `same_side a d M`. This is the reading shown in Figure 6 and used by LeanEuclid, and it is correct (z3-verified).
- **Proposed fix:** add a comment only; the statement does not change.
  ```coq
  (** ... The paper prints "a and d are on the same side of N", a typo
      (d is on N, so that is unsatisfiable); we use M, as in Figure 6 and
      LeanEuclid. *)
  ```
  Also add this as item 6 in HANDOFF.md §4.5.

## Rules that are true but worth noting

- **N1. ¬outside_circle vs "inside or on".**
  - These fields use `~ outside_circle x α`, which unfolds to ¬(¬inside ∧ ¬on), in place of the paper's "inside or on": `circle_points_between`, `circle_points_extend`, `intersection_circle_line_1`, and the b-hypothesis of `intersection_circle_circle_1`.
  - In intuitionistic Coq this hypothesis is ¬¬(inside ∨ on), which is weaker. So the axioms are slightly stronger than (inside ∨ on) → … would be.
  - Classically they are equivalent, so soundness is unaffected (they were checked in R²). It matters only if someone wants a constructive reading.
- **N2. `superposition` as an existential.** It lets you build triangle copies outright, before I.22/I.23. This was known and documented. It is sound but more permissive than E.
- **N3. `angle_symm`.** The paper's hypotheses a≠b, a≠c do not mention the vertex b≠c, so the rule constrains the degenerate angle ∠abb = ∠bba. It is satisfiable (e.g. degenerate = 0) but forces symmetry of the degenerate convention. That is harmless.
- **N4. Redundant (derivable) fields, listed but not proved:**
  - `intersection_circle_line` (from Int. 3)
  - `intersection_circles` (from Int. 7)
  - `intersection_same_side` / `intersection_opposite_side` (the paper says they are derivable)
  - `point_on_circle_if` (from `equal_circles` + `circle_from_points`, as the paper notes)
  - in `sum_areas_if`, the hypotheses a≠b, a≠c, b≠c and `on_line c L` are implied by `between a c b` (they are needed in `_onlyif`)
- **N5. "[distinct from …]" encoding.**
  - The list encoding was checked for every point rule.
  - Where the paper has a "[L/α is distinct from …]" prerequisite (Points 2, 3, 4, 7), the Coq rule has `line_not_in`/`circle_not_in`. Without it the rule would be false (e.g. Ls = [L] in Points 2).
  - Where it has none (Points 1, 5, 6, 8, 9), dropping it is true in R².

## Method and limits

- **Scripts:** `<scratchpad>/audit/`
  - `gen.py` holds the SMT-LIB encoding helpers.
  - `rules.py` holds 55 checks: 51 fields, 2 lemmas, the printed Int-4 rule, and the split halves of parallel-postulate checks.
  - `vac.py` checks that the hypotheses are satisfiable.
  - `wlog.py`, `sumang.smt2` and `ppost.smt2` hold the normalised re-checks.
- **Solver:** z3 4.16 (nonlinear real arithmetic, 60–120 s timeout).
- **Vacuity check:** all 55 hypothesis sets came back `sat`, so no `unsat` is vacuous.
- **Unknowns:** the first pass returned `unknown` for 6 checks. These were circle 4, equal_angles, sum_angles ×2 and lines_intersect ×2. All 6 became `unsat` after normalisation by a similarity transformation (translation, rotation, reflection, scaling). Every predicate is invariant under such maps, and angle rules are also invariant under scaling a point along its ray from the vertex.
- **Hand checks:** constructions (∃ rules), metric items about lengths and angles, `area_congruence`, `superposition` and the Magnitude laws were argued by hand. Each argument is the one-line reason in the tables above.
- **Encoding limits:**
  - Angles are encoded through cosines and |sin| = |cross|/norms. That is exact for measures in [0,π].
  - Angle sums use the addition formula with a constraint sin(sum) ≥ 0 that rules out wrap-around.
  - The degenerate-angle convention (0) was argued by hand, not run through the solver.
- **Not checked:** what can be derived from the fields (beyond the listed redundancies), and what the "direct consequence" machinery of §3.8 permits.
