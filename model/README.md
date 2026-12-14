# model/: analytic model of System E (consistency, HANDOFF §6 level 2)

The axioms of `src/SystemE_Core.v` are fields of type classes, so an
instance of the classes over R² shows they are consistent relative to Coq
plus the axioms listed below. This is the only place in the project where
reals are allowed. Nothing in `src/` or the Book files imports it, and it is
not in `_CoqProject`.

Build: `make model` (target in `Makefile.local`). That is the same as
`coqc -Q src SystemE -Q model SystemEModel` on, in order:

| file | contents |
|---|---|
| `Geom.v` | points, canonical lines, circles, distances, the avoidance lemmas ("pick a parameter off finitely many degree-≤2 zero sets"), quadratic roots |
| `Diag.v` | the 30 diagrammatic rules as lemmas `m_*` |
| `Constr.v` | the 20 construction rules as lemmas `c_*` |
| `R2.v` | `Magnitude` instance on nonnegative reals; instances `R2_sig`, `R2_constructions`, `R2_diagrammatic`, `R2_metric`; `Print Assumptions` |
| `Angle.v` | angle between two vectors (`vang`, via acos); cos/sin of it; `vang_zero`; angle addition `vang_add`; the comparison `vang_lt` used for the parallel postulate |
| `Transfer.v` | the 18 transfer rules as lemmas `t_*`; instance `R2_transfer` |
| `Superp.v` | the superposition rule (explicit rotation/reflection + translation), SSS for the model's angle; instance `R2_superposition` |
| `Consistency.v` | instance `R2_SystemE : SystemE`; theorems `SystemE_model : exists H : SystemE, True` and `SystemE_consistent : ~ (forall H : SystemE, False)` |
| `Arcs.v` | the arc classes of `src/Arcs.v` (2026-12-14): an arc is measured by its central angle (counterclockwise, in [0, 2π)), and every circumference is 2π. All six axioms A1–A6 are proved. A5 (`arc_sum`) uses additivity of the counterclockwise angle; a half-angle sine identity rules out wrapping past 2π. A6 (`arc_superposition`) shows the arc depends only on the three side lengths, via the circumradius, Heron, and the side of the chord the centre is on. Instances `R2_arc_sig`, `R2_arcs`, `R2_SystemEArcs`; theorem `SystemEArcs_consistent : ~ (forall H : SystemE, SystemEArcs -> False)`, with the same four assumptions as below |
| `BookV.v` | the Book V classes `MagnitudeDiff` and `Archimedean` on the model's magnitudes |

## The model (see the header of `R2.v`)
- **Sorts:**
  - Point = R×R.
  - Line = `NonVert m k` (y = mx + k) | `Vert k` (x = k). This is canonical, so `=` is geometric equality.
  - Circle = record (centre x, centre y, log-radius). Radius = exp(log-radius) > 0, also canonical.
  - Segment = Angle = Area = `{x : R | nnb x = true}`. The side condition is a boolean, so equality needs UIP on bool only, not proof irrelevance.
- **between a b c:** a ≠ c and b = (1−s)a + sc with 0 < s < 1.
- **same_side a b L:** f(a)·f(b) > 0, where f is L's affine form.
- **on_circle / inside_circle:** |p − centre|² = r² or < r².
- **is_centre:** p = centre.
- **intersects_line L M:** L ≠ M and they have a common point.
- **intersects_circle L C:** some point of L lies inside C. This is equivalent to transversal intersection (two common points).
- **circles_intersect C D:** (r−s)² < |c−d|² < (r+s)², equivalent to meeting in two points.
- **Magnitude functions:**
  - length = Euclidean distance.
  - area abc = |det(b−a, c−a)|/2.
  - angle abc = acos(⟨a−b, c−b⟩ / (|a−b||c−b|)), and 0 if b = a or b = c (the paper's convention for degenerate angles).
  - right_angle = π/2.

## Field status

**Summary:**

| class | PROVED | FALSE-IN-PLANE | STUCK | TODO |
|---|---|---|---|---|
| `Magnitude` (on NN) | 8 | 0 | 0 | 0 |
| `EConstructions` | 20 | 0 | 0 | 0 |
| `EDiagrammatic` | 30 | 0 | 0 | 0 |
| `EMetric` | 9 | 0 | 0 | 0 |
| `ETransfer` | 18 | 0 | 0 | 0 |
| `ESuperposition` | 1 | 0 | 0 | 0 |

No field was found false in the plane. Every field is proved, so
`Consistency.v` builds the full instance `R2_SystemE` and proves
`SystemE_consistent : ~ (forall H : SystemE, False)`: System E is
consistent relative to Coq + the four axioms listed at the end.

### Magnitude on NN (instance `NN_magnitude`): all PROVED
madd_assoc, madd_comm, madd_0_l, mlt_irrefl, mlt_trans, mlt_total,
mzero_least, madd_lt_mono_r.

### EConstructions (instance `R2_constructions`): all 20 PROVED
| field | status | witness / method |
|---|---|---|
| distinct_points | PROVED | a vertical line x = s not in Ls, then Points 2 |
| exists_distincts_points_on_line | PROVED | parameter on L off finitely many quadratic zero sets |
| exists_point_between_points_not_on_line | PROVED | b + t(c−b), t ∈ (0,1) |
| extend_point_not_on_line | PROVED | b + t(c−b), t ∈ (1,2) |
| distinct_point_same_side | PROVED | a point on a parallel f = s·f(b), s ∈ (1,2) |
| exists_distinct_point_opposite_side | PROVED | the same with s ∈ (−2,−1) |
| exists_distinct_point_on_circle | PROVED | rational parametrisation of the circle |
| exists_distinct_point_inside_circle | PROVED | between the centre and a rim point, on a line through the centre that is not in Ls |
| exists_distinct_point_outside_circle | PROVED | extending centre → rim point |
| line_from_points | PROVED | `line_thru` |
| circle_from_points | PROVED | `cir_thru` (log of the distance) |
| intersection_lines | PROVED | by definition |
| intersection_circle_line | PROVED | quadratic roots (sqrt) |
| intersections_circle_line | PROVED | the two roots t₋ < 0 < t₊ |
| intersection_circle_line_between_points | PROVED | root t₊ ∈ (0,1) |
| intersection_circle_line_extending_points | PROVED | root t₋ < 0 |
| intersection_circles | PROVED | explicit formula `ccpt` |
| intersections_circles | PROVED | `ccpt` with sign ±1 |
| intersection_same_side | PROVED | pick the sign of det(d−c, b−c) |
| intersection_opposite_side | PROVED | the other sign |

### EDiagrammatic (instance `R2_diagrammatic`): all 30 PROVED
| field | status |
|---|---|
| two_points_determine_line | PROVED |
| centre_unique | PROVED |
| center_inside_circle | PROVED |
| inside_not_on_circle | PROVED |
| between_symm | PROVED |
| between_same_line_out | PROVED |
| between_same_line_in | PROVED |
| between_trans_in | PROVED |
| between_trans_out | PROVED |
| between_points | PROVED |
| same_side_rfl | PROVED |
| same_side_symm | PROVED |
| same_side_not_on_line | PROVED |
| same_side_trans | PROVED |
| same_side_pigeon_hole | PROVED |
| pasch_1 | PROVED |
| pasch_2 | PROVED |
| pasch_4 | PROVED |
| triple_incidence_1 | PROVED (sign of cross products) |
| triple_incidence_2 | PROVED |
| triple_incidence_3 | PROVED (uses the Grassmann–Plücker identity) |
| circle_line_intersections | PROVED |
| circle_points_between | PROVED (strict convexity of the disc) |
| circle_points_extend | PROVED |
| circles_intersections_diff_side | PROVED |
| intersection_lines_opposing | PROVED |
| intersection_circle_line_1 | PROVED |
| intersection_circle_line_2 | PROVED |
| intersection_circle_circle_1 | PROVED (triangle inequality) |
| intersection_circle_circle_2 | PROVED |

### EMetric (instance `R2_metric`): all 9 PROVED
| field | status |
|---|---|
| zero_segment_if | PROVED |
| zero_segment_onlyif | PROVED |
| segment_symmetric | PROVED |
| angle_symm | PROVED. It holds with no hypotheses: the dot product is symmetric, and the degenerate case is 0 either way |
| angle_range | PROVED (acos ≤ π) |
| degenerated_area | PROVED |
| area_symm_1 | PROVED |
| area_symm_2 | PROVED |
| area_congruence | PROVED. The three side lengths already determine the area (Heron, via det² = \|ab\|²\|ac\|² − ⟨ab,ac⟩²) |

### ETransfer (instance `R2_transfer`, `Transfer.v`): all 18 PROVED
For a ≠ b, c ≠ b the model angle `angle_r a b c` equals the vector angle
`vang (a−b) (c−b)` (`angle_r_vang`); the angle definition of stage 1 is unchanged.

| field | status | method |
|---|---|---|
| between_if | PROVED | b = (1−s)a + sc, so \|ab\| = s\|ac\|, \|bc\| = (1−s)\|ac\| |
| equal_circles | PROVED | same centre, equal r² (`cir_eq`) |
| point_on_circle_if / _onlyif | PROVED | squared distances |
| point_in_circle_if / _onlyif | PROVED | squared distances |
| degenerated_angle_if | PROVED | same ray ⇒ c−a = k(b−a), k > 0; `vang_zero` |
| degenerated_angle_onlyif | PROVED | `vang_zero`: cross = 0 and dot > 0; if a were between, dot = −s(1−s)\|bc\|² < 0 |
| sum_angles_if / _onlyif | PROVED | `vang_add`: ∠pq = ∠pr + ∠rq ⇔ (p×r)(r×q) > 0 ∧ (p×r)(p×q) > 0, by the cos/sin addition formulas and the identities (p·r)(r·q) − (p×r)(r×q) = (p·q)\|r\|², (p×r)(r·q) + (p·r)(r×q) = (p×q)\|r\|² |
| perpendicular_if / _onlyif | PROVED | supplementary angles: ∠dcb = π − ∠acd (`acos_opp`) |
| equal_angles | PROVED | both pairs on the same rays; `vang` is invariant under positive scaling |
| lines_intersect (Euclid's parallel postulate) | PROVED | ∠abc + ∠bcd < π ⇔ ∠(u,v) < ∠(v,w); `vang_lt` gives (u×w)(v×w) > 0, so the lines are not parallel and their meeting point b + t u has t = (v×w)/(u×w) > 0, i.e. it is on a's side of M |
| degenerated_area_if / _onlyif | PROVED | area = 0 ⇔ cr a b c = 0 ⇔ c on L |
| sum_areas_if / _onlyif | PROVED | with c = a + t(b−a): the signed areas are tX, (1−t)X, −X; \|t\| + \|1−t\| = 1 ⇔ 0 ≤ t ≤ 1 |

### ESuperposition (instance `R2_superposition`, `Superp.v`): PROVED
superposition: w = direction of L from d towards g (any direction if g = d),
x = ⟨b−a, c−a⟩/\|ab\|, y = \|cr a b c\|/\|ab\| > 0 (noncollinearity);
b' = d + \|ab\| w/\|w\|, c' = d + (x w + s y w⊥)/\|w\| with s = ±1 chosen so that
c' is on h's side (a rotation or a reflection, then a translation). The three
squared side lengths are preserved (`tri_place`), the angle follows by SSS
(`angle_sss`: the model angle is a function of the squared sides), b' is on
L on g's side of d, so ¬between(b', d, g).

## Print Assumptions (identical for R2_constructions, R2_diagrammatic, R2_metric, R2_transfer, R2_superposition, SystemE_consistent and SystemEArcs_consistent)
```
Axioms:
ClassicalDedekindReals.sig_not_dec : forall P : Prop, {~ ~ P} + {~ P}
ClassicalDedekindReals.sig_forall_dec :
  forall P : nat -> Prop,
  (forall n : nat, {P n} + {~ P n}) ->
  {n : nat | ~ P n} + {forall n : nat, P n}
FunctionalExtensionality.functional_extensionality_dep :
  forall (A : Type) (B : A -> Type) (f g : forall x : A, B x),
  (forall x : A, f x = g x) -> f = g
classic : forall P : Prop, P \/ ~ P
```
The first three are the axioms of Coq's standard library `Reals`. The last
is excluded middle, used for case splits (for example in `avoid_quad`,
`pasch_4` and the circle-avoidance lemmas). No proof irrelevance and no `ClassicalDescription` are used.
