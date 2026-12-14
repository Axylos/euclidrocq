# Coverage map: Euclid's notions vs. our System E formalization

**Written 2026-12-13.** This is a research map, not a design. It lists every concept the *Elements* uses (Books I–XIII), says whether our system already has it, can define it, or needs something new, and flags the places where an obvious shortcut would make a Euclid theorem into a definition or an axiom.

Baseline: `src/SystemE_Core.v` (sorts Point, Line, Circle; magnitude types Segment, Angle, Area, where `area` is defined only on three points; relations `on_line`, `same_side`, `between`, `on_circle`, `inside_circle`, `is_centre`, `intersects_line`, `intersects_circle`, `circles_intersect`; constant `right_angle`), `src/Magnitude.v` (an ordered abelian monoid: `+`, `<`, `0m`, `mmul`) and `src/MagnitudeFacts.v`. The roadmap is HANDOFF §7.

Arcs are covered in depth in `docs/ARCS.md`, which another agent is writing. Here they get one line per item, with a pointer. Horn and mixed angles (III.16, the last clause of III.31, Def III.7) are already out of scope.

## How to read this

**Status codes**

| Code | Meaning |
|---|---|
| **C** covered | Exists in `SystemE_Core.v`, `Magnitude.v` or `MagnitudeFacts.v` |
| **D** definable | Can be defined from existing primitives with no new axioms; a definition sketch is given |
| **N** new | Needs a new primitive or axiom; the note says what, and the consistency risk |
| **P** planned | Already in the HANDOFF roadmap (§6, §7) |
| **O** out of scope | With the reason |

**Sources**
- **V** means verified on D. E. Joyce's *Elements* (Heath translation), https://mathcs.clarku.edu/~djoyce/elements/. "Book index" means the page `bookN/bookN.html`, which has the full text of every definition and proposition statement. All 13 index pages were read in full. Proposition pages are cited as `J:VI.33`, short for `.../bookVI/propVI33.html`; definition pages as `J:Def III.11`, short for `.../bookIII/defIII11.html`. The full list is under [Pages read](#pages-read).
- **I** means inferred: my reading or standard commentary, not checked on a Joyce page.

---

## 1. Concept table

### 1.1 Book I and general plane notions

| # | Concept (Euclid / modern) | Where | St. | Definition sketch / notes | Src |
|---|---|---|---|---|---|
| 1 | Point; straight line (Def I.1–4) | throughout | C | `Point`, `Line`. Euclid's "finite straight line" is a pair of points; E's lines are infinite | V (Book I index) |
| 2 | Surface, plane surface (Def I.5–7) | XI | O / N | No content in plane geometry (there is one implicit plane). Becomes a `Plane` sort in XI (row 117) | V |
| 3 | Plane rectilinear angle (Def I.8–9) | I.9 on | C | `angle a b c`. Non-rectilinear plane angles are out of scope | V |
| 4 | Right angle, perpendicular (Def I.10, Post. 4) | I.11 on | C | `right_angle`, `perpendicular_if`/`_onlyif` | V |
| 5 | Obtuse / acute angle (Def I.11–12) | I.Def 21, II.12–13, VI.7 | D | `angle a b c > right_angle` / `< right_angle` | V |
| 6 | Boundary, figure (Def I.13–14) | everywhere | D / N | A figure is not an object in E. Rectilinear figures are definable (row 10); curvilinear figures (circle, segment, sector) need N (row 134) | V |
| 7 | Circle, centre (Def I.15–16) | I.1 on | C | `Circle`, `is_centre`, `on_circle`, `inside_circle`. E's circle is a curve plus an "inside" predicate, not a region | V |
| 8 | Diameter of a circle (Def I.17) | III, IV, XII | D | `diam p c q α := is_centre c α ∧ on_circle p α ∧ on_circle q α ∧ between p c q`. **Trap:** the definition's clause "and such a straight line also bisects the circle" is a theorem. Asserting it needs circle areas or arcs (rows 46, 134), so never make it an axiom | V |
| 9 | Semicircle (Def I.18) | II.14, III.31, VI.13, XI Def 14 | D | As a configuration: a segment on a diameter (row 40). As an area: N (row 134) | V |
| 10 | Rectilinear figure: trilateral, quadrilateral, multilateral (Def I.19) | I.45, II.14, VI.18–25, X | D | Triangle = 3 noncollinear points with `area`. An n-gon = a list of points plus simplicity/convexity conditions; its area = the sum of fan-triangle areas. **Trap:** independence of the triangulation is a theorem that nobody proves (Euclid assumes it; it is the De Zolt issue). Either state results relative to a given decomposition, as I.45 does (it splits ABCD into ABD + DBC), or prove well-definedness before using a function `polyarea` | V (J:I.45) |
| 11 | Equilateral / isosceles / scalene; right / obtuse / acute triangle (Def I.20–21) | I.1, I.5, II.12–13, IV.5 Cor | D | Length and angle conditions | V |
| 12 | Square, oblong, rhombus, rhomboid, trapezium (Def I.22) | square: I.46 on | D | Only "square" is used (Joyce's Book I guide). Square = 4 equal sides + right angles | V |
| 13 | Parallel lines (Def I.23) | I.27 on | D | `par L M := L ≠ M ∧ ¬ intersects_line L M`. In 3D a coplanarity clause is needed (row 123) | V |
| 14 | Postulates 1–5, Common Notions 1–5 | I | C | HANDOFF §4.6 | V |
| 15 | Equality by coincidence (CN 4) for triangles | I.4, I.8 | C | `superposition` (errata form). Circles, circle segments and solids need more (rows 47, 124) | V |
| 16 | "Triangle equals triangle" (area) | I.4, I.35–48 | C | `area`, `area_congruence` | V |
| 17 | Angle sums of two or four right angles | I.13, I.15 Cor, I.32 | C | These are sums in the abstract `Angle` type. Geometric angles are ≤ 2R (`angle_range`); larger sums exist only abstractly (see row 85 and trap T9) | V |
| 18 | Exterior, interior, alternate, vertical angles | I.15–16, I.27–29 | D | Configurations built from `between`/`same_side` | V |
| 19 | Parallelogram ("parallelogrammic area"; never defined) | I.34 on | D | `pgram a b c d := par(ab, cd) ∧ par(ad, bc)` (lines through those points). Area := △abc + △acd. **Trap:** "the diameter bisects it" (I.34) is proved. Don't import LeanEuclid's `parallelogram_area`/`sum_parallelograms_area` axioms (HANDOFF §4.5 already excludes them); prove from I.34 that both diagonals give the same sum | V (J:I.34) |
| 20 | Diameter (diagonal) of a parallelogram | I.34, I.43, II, VI.24–26 | D | Segment ac | V |
| 21 | "In the same parallels", "on the same/equal bases", "on the same side" | I.35–41, VI.1 | D | Bases on line L; apexes on a line M with `par L M` | V |
| 22 | Double, triple, n times | I.41, II, X, XIII | C | `mmul n x` | V |
| 23 | Parallelograms about the diameter; complements | I.43, II Def 2, VI.24, VI.26–29 | D | A point k on diagonal ac, with lines through k parallel to the sides. The complements are the two parallelograms off the diagonal | V (J:I.43) |
| 24 | "Apply to a line, in an angle, a parallelogram equal to a figure" | I.44–45, VI.25, VI.27–29, X | D | A relation `applied P ab θ F`: P is a parallelogram on ab with angle θ and area(P) = area(F). Existence is I.44, a theorem | V (J:I.44) |
| 25 | Square on a line | I.46–48, II, III.35–37, VI, X, XIII | D | Relation `sq_on a b A`: "A is the area of a square on ab". A function `sq : Segment → Area` comes only after I.46 (existence) and uniqueness (squares on equal lines are equal, from I.4/I.34). The function also needs a description principle (`constructive_indefinite_description` or `ClassicalDescription`), which is a logical axiom; staying relational avoids it | V (J:I.46–47 statements) |
| 26 | Problems ("to construct", Q.E.F.) | everywhere | C | ∃-conclusions | V |

### 1.2 Book II

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 27 | Rectangle contained by two lines (II Def 1) | II.1–14, III.35–37, VI.16–17, X passim, XIII | D | `rect s t A`: "A is the area of a rectangle with adjacent sides equal to s and t". Joyce (J:II.1 guide): "any rectangle constructed with two sides equal to the two given sides". **Trap (known):** not a product. II.1 *is* distributivity, II.4 is (a+b)², and commutativity `rect s t = rect t s` is a congruence argument. A function `rect` only after a uniqueness lemma, and never with a bilinearity axiom | V (J:II.1) |
| 28 | Gnomon (II Def 2) | II.5–8, VI.27–29 | D | Area of the three pieces (one parallelogram about the diameter + two complements), as a sum of triangle areas. This avoids subtraction | V (J:VI.28 uses "the remainder, the gnomon") |
| 29 | "Cut at random", "cut into equal and unequal segments", "added in a straight line" | II.2–10 | D | `between`, midpoint | V |
| 30 | "Cut into any number of segments" | II.1 | D | Lists of points along a line, plus recursion on the list. First appearance of finite sequences in geometry (row 135) | V (J:II.1) |
| 31 | Square equal to a rectilinear figure (quadrature) | II.14 | D | Needs row 10 (polygon area) and row 25 | V (J:II.14) |
| 32 | Generalised Pythagoras (II.12–13) | II.12–13 | D | `rect` + the foot of a perpendicular | V |

### 1.3 Book III

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 33 | Equal circles (Def III.1) | III.26–29, VI.33 | D | `eqcirc α β := ∃ a b c d, centre a α ∧ on b α ∧ centre c β ∧ on d β ∧ ab = cd`. Joyce: "should not be a definition but a postulate or a theorem". **Trap:** III.26 uses "the whole circle equals the whole circle" as figures. Equal *as areas* needs row 134; don't merge the two meanings | V (J:Def III.1, J:III.26) |
| 34 | Line touches circle (Def III.2) | III.16 Cor–19, III.32, III.36–37, IV.3–4, IV.7, IV.12 | D | `touches L α p := on_line p L ∧ on_circle p α ∧ ¬ intersects_circle L α`. Our `intersects_circle` means a transversal crossing (`intersections_circle_line` yields two distinct points), so the definition is right. Proving III.16–18 from E's rules (`intersection_circle_line_2`: a point of L inside α forces a crossing) looks feasible; check early | V statements / I feasibility |
| 35 | Circles touch (Def III.3), internally or externally | III.6, III.11–13 | D | A common point ∧ ¬`circles_intersect` ∧ α ≠ β. Internal/external via the inside/outside of points | V / I |
| 36 | Equally / more distant from the centre (Def III.4–5) | III.14–15 | D | Length from the centre to the foot of the perpendicular (I.12) | V |
| 37 | Segment of a circle (Def III.6) | III.21–34, XII.2 | D as configuration; N as area | Data: (α, a, b, side point s), meaning the points of α on s's side of line ab. As a figure with a size (III.24 "equal", XII.2 "segments less than the excess"), it needs curvilinear area (row 134) | V (J:III.24, J:XII.2) |
| 38 | Angle of a segment (Def III.7) | III.16, III.31 | O | Mixed angle; already scoped out | V |
| 39 | Angle in a segment (Def III.8) | III.21–22, III.31–34 | D | ∠apb with `on_circle p α ∧ same_side p s (ab)`. **Trap:** "the" angle is well-defined only by III.21 | V |
| 40 | Semicircle as a segment | III.31, VI.8, VI.13 | D | Row 37 with ab a diameter | V |
| 41 | Angle stands on a circumference (Def III.9) | III.20, III.26–27, VI.33 | N | Arcs: see ARCS.md | V |
| 42 | Sector (Def III.10) | (not used in Joyce's text of VI.33) | D config; N area | Little use in the *Elements* proper | V def / I usage |
| 43 | Similar segments (Def III.11) | III.23–24, III.26 | D | Joyce: "hardly a proper definition considering that III.21 has yet to be proved". Define with "some angle in each segment is equal" and prove the "every angle" form after III.21 | V (J:Def III.11) |
| 44 | Circle cuts circle at most at two points; touches at one | III.10, III.13 | C (statable) | E's rules; these are theorems | V |
| 45 | Concave / convex circumference (from an external point) | III.8 | D | Near/far intersection points, via `between` | V |
| 46 | Circumference (arc) as a magnitude; equal, bisected, "a fifteenth of the circle" | III.26–30, IV.11, IV.15–16, VI.33, XIII.8–10 | N | ARCS.md. Joyce (Book I guide): arcs of *equal* circles form one kind; arcs of unequal circles are different kinds | V |
| 47 | Superposition of circle segments | III.24 → III.26 | N | "If the segment AEB is superposed on CFD … coincides." A new superposition rule for circles and segments. Overlaps ARCS.md; III.26's proof uses segment *areas* to get arc equality (row 134) | V (J:III.24, J:III.26) |
| 48 | Find the centre; complete a circle from a segment | III.1, III.25 | C (statable) | Theorems | V |
| 49 | Rectangles of chord segments, tangent–secant | III.35–37 | D | Needs `rect`/`sq_on` (rows 25, 27) | V (J:III.35) |

### 1.4 Book IV

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 50 | Rectilinear figure inscribed in / circumscribed about a rectilinear figure (Def IV.1–2) | (definitions only) | D | Vertices on sides / sides through vertices, for a fixed n | V |
| 51 | Figure inscribed in / circumscribed about a circle (Def IV.3–4) | IV.2–16, XII.1–2, XII.16, XIII | D | Vertices `on_circle` / each side `touches` (row 34) | V |
| 52 | Circle inscribed in / circumscribed about a figure (Def IV.5–6) | IV.4–5, IV.8–9, IV.13–14 | D | | V |
| 53 | Line fitted into a circle (chord) (Def IV.7) | IV.1, IV.16 | D | | V |
| 54 | Equiangular triangles | IV.2–3, VI.4 | D | Three angle equalities under a vertex correspondence | V |
| 55 | Regular ("equilateral and equiangular") pentagon, hexagon, 15-gon | IV.11–16, XIII | D | Fixed-size tuples, or lists (row 135). Interior angles need convexity so that ∠ at each vertex is the interior angle (< 2R) | V |
| 56 | Centre inside / on / outside the triangle | IV.5 Cor | D | Inside a triangle = `same_side` with respect to all three side lines | V |

### 1.5 Book V

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 57 | Magnitude, kind (Def V.1–3) | V on | C | `Magnitude M` instance; kind = type | V |
| 58 | Part (measures), multiple (Def V.1–2) | V, X | D | `measures y x := ∃ n ≥ 1, x = mmul n y` | V |
| 59 | Equimultiples; V.1, V.2, V.3 | V | C | `mmul`. V.1 = `mmul_madd`, V.2 = `mmul_add_n`, V.3 = `mmul_mul`, already proved by induction (proved, not assumed: fine) | V / code |
| 60 | "Have a ratio" (Def V.4): Archimedes | V.8 on, X.1, XII | P | Axiom, one per kind (or Segment only, with the others derived; Joyce's Def V.4 guide suggests "make it a postulate that straight lines are comparable" and prove the rest). Deriving it for `Area` from the Segment axiom via I.38 equimultiples looks feasible (I) | V (J:Def V.4) |
| 61 | Same ratio (Def V.5), proportional (Def V.6) | V–XIII | P | Definition, across kinds | V |
| 62 | Greater ratio (Def V.7) | V.8–10, V.13, V.20–21 | P | Definition | V |
| 63 | Trichotomy of ratios (unstated) | V.10, V.18, XII.2 | D (theorem) | Joyce: Euclid uses it unproved; it needs Def V.4. Must be proved, never assumed. Not in the HANDOFF yet | V (J:Def V.4, Book V guide) |
| 64 | Ratio as an object (Def V.3) | V.11 on | P | Setoid only after V.11 (HANDOFF) | V |
| 65 | Proportion in three terms; continued proportion (Def V.8) | V.9–10, VI.8 Cor, VIII | D | a:b :: b:c; a list form for VIII | V |
| 66 | Duplicate / triplicate ratio (Def V.9–10) | VI.19–20, XI.33, XII.8, XII.12, XII.18 | P | Relation: x:y is the duplicate of a:b := ∃ c (same kind as a, b), a:b :: b:c ∧ x:y :: a:c. Existence of c is a theorem per kind (VI.11 for lines) | V |
| 67 | Antecedent / consequent (Def V.11) | — | D | Terminology only | V |
| 68 | Alternando (Def V.12; V.16) | VI, X, XII.2 | D | **Trap:** valid only when all four magnitudes are of one kind (a:c must make sense) | V / I |
| 69 | Invertendo (V.7 Cor), componendo (Def V.14; V.18), separando (Def V.15; V.17), convertendo (Def V.16; V.19 Cor) | V–XIII | D | State with explicit sums: separando as (w+x):x :: (y+z):z ⇒ w:x :: y:z. Then no subtraction is needed | V |
| 70 | Ex aequali (Def V.17; V.22), perturbed (Def V.18; V.23) | VI.19–23, XI, XII | D | V.22 is for "any number": lists + induction. V.23 is for three | V |
| 71 | Remainder / excess / "subtract" (CN 3, V.5–6, V.19, Def V.15–16, X.1) | V, X.1, XII | N (small) | `Magnitude.v` has cancellation but **no difference existence** (x < y → ∃ d, x + d = y). Geometric kinds get differences by construction (I.3, I.23, figures), but abstract Book V and X.1 ("that which is left") need it. Adding it to the class is low-risk: it holds in ℝ≥0 and the ADM soundness argument for quantifier-free facts is unaffected (I). Decide: add the axiom, or always carry the remainder explicitly | V (J:V.5) / code |
| 72 | Existence of an n-th part of any magnitude | V.5 proof | N, avoid | J:V.5: "Make CG so that EB is the same multiple of CG …". Joyce: "Such constructions cannot be made for all kinds of magnitudes, in particular, angles and arcs", and alternative proofs exist. Use one; do **not** add divisibility | V (J:V.5) |
| 73 | Existence of a fourth proportional | V.18 proof, XII.2, XII.5, XII.10–12, XII.18 | N, avoid where possible | J:V.18: assumed, not constructed; Joyce gives a proof of V.18 without it. XII.2's Lemma uses it essentially ("let it be contrived that S : circle ABCD = circle EFGH : T"). As an axiom on `Area` it is a completeness principle; the model must then be over ℝ (risk: medium). Prefer reformulating XII via Def V.7 directly (I) | V (J:V.18, J:XII.2) |

### 1.6 Book VI

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 74 | Similar rectilinear figures (Def VI.1) | VI.4–31, XII.1 | D | Vertex correspondence, equal angles, proportional adjacent sides. Triangles now; n-gons need lists | V |
| 75 | Reciprocally proportional (Def VI.2) | VI.14–15, XI.34, XII.9, XII.15 | D | Sides: a:b :: d:c. Bases/heights across kinds: base:base :: height:height (XI.34) | V |
| 76 | Extreme and mean ratio (Def VI.3) | VI.30, XIII.1–9, XIII.17 | D | `emr a c b := between a c b ∧ ab:ac :: ac:cb` | V |
| 77 | Height of a figure (Def VI.4) | VI.1, XI–XII | D | Perpendicular from the apex to the base line | V |
| 78 | Compound ratio | VI.23, VIII.5 | D | There is no Def VI.5 on Joyce (the page 404s; it is spurious). J:VI.23 builds K, L, M with K:L = BC:CG and L:M = DC:CE, so K:M is the compound. Define it as a relation by ex aequali. **Trap:** not a product of ratios. Needs fourth proportionals (VI.12) for lines | V (J:VI.23) |
| 79 | Third, fourth, mean proportional | VI.11–13, VI.17, X | D | Existence theorems for segments | V |
| 80 | "Similar and similarly situated / described" | VI.18–29 | D | Order- and orientation-respecting correspondence (`same_side` conditions) | V |
| 81 | Application with defect / excess (falling short / exceeding by a figure similar to a given one) | VI.27–29, X.17–18, X.33 | D | Configuration: a parallelogram on part of a line, completed parallelogram, gnomon | V (J:VI.28) |
| 82 | Figures described on the sides (general similar figures) | VI.19 Cor, VI.20, VI.22, VI.31 | D | Needs lists (row 135) | V |
| 83 | Prescribed part of a line | VI.9 | D | A theorem (construction), so no divisibility axiom for segments | V |
| 84 | Triangles and parallelograms under the same height are as their bases | VI.1 | D | Cross-kind proportion (Segment : Area) | V (J:VI.1) |
| 85 | Angles proportional to circumferences | VI.33, XIII.8–10 | N + trap | Arcs (ARCS.md). **Trap:** the proof takes "any number" of equal consecutive angles at the centre, so "angle BGL" is n·∠BGC and can exceed 4R, then compares it via III.27, which covers only geometric angles. `mmul n (angle …)` exists abstractly, but no transfer rule ties it to an arc. Needs a reformulated proof | V (J:VI.33) |

### 1.7 Books VII–IX (numbers)

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 86 | Unit, number (Def VII.1–2) | VII–X | P | `nat`; numbers ≥ 2, unit = 1 (HANDOFF) | V |
| 87 | Part, parts, multiple (Def VII.3–5) | VII.4–10, VII.37–39 | D | Part: n = k·m for some count k. Parts: m = j·u ∧ n = k·u with j < k, not a part | V |
| 88 | Even, odd (Def VII.6–7) | IX.21–34 | D | Euclid gives two definitions of odd; their equivalence is a theorem | V |
| 89 | Even-times-even, even-times-odd, odd-times-odd (Def VII.8–10) | IX.32–34 | D | "measured by an even number according to an even number" | V |
| 90 | Prime, relatively prime, composite, relatively composite (Def VII.11–14) | VII.1 on | D | Own definitions. Coq stdlib `prime`/`Nat.gcd` come with proved facts that are Euclid's theorems | V |
| 91 | Multiplication of numbers (Def VII.15) | VII.16 on | D | Exactly repeated addition, i.e. `mmul` on `nat`. **Trap (verified):** `lia` proves `a*b = b*a` (VII.16) and `a*(b+c) = a*b+a*c` outright on `Nat.mul` | V (J:VII.16) + local test |
| 92 | Plane / solid numbers and their sides (Def VII.16–17) | VIII, IX | D | | V |
| 93 | Square / cube numbers (Def VII.18–19) | VIII.11–27, IX.1–10, X.9 | D | | V |
| 94 | Proportional numbers (Def VII.20) | VII.11 on | D | By same multiple / part / parts (Joyce: "given by cases"). **Trap:** not ad = bc, which is VII.19 | V (J:Def VII.20) |
| 95 | Unproved facts about number proportion (V.7, V.9, V.11 analogues) | VII.19 on | D (prove) | Joyce: VII.19's proof uses facts "neither stated nor proved" for numbers. Prove them, or prove Def VII.20 ⇔ Def V.5 on numbers once and transfer Book V | V (J:VII.19) |
| 96 | Similar plane / solid numbers (Def VII.21) | VIII.18–27, IX.1–2, X.9 Lemma | D | | V |
| 97 | Perfect number (Def VII.22) | IX.36 | D | Sum of the proper parts (lists) | V |
| 98 | Antenaresis, greatest common measure, least common multiple | VII.1–3, VII.34–39, X.2–4 | D | Recursion on `nat`. Termination uses the well-foundedness of `nat`, which Euclid assumes silently (J:VII.2 guide: a "descending chain condition" is needed) | V (J:VII.2) |
| 99 | Least numbers in a given ratio | VII.20–22, VII.33, VIII.1–4 | D | | V |
| 100 | Continued proportion "as many as we please", beginning from a unit | VIII, IX.8–13, IX.35–36 | D | Lists + induction | V |
| 101 | "More than any assigned multitude of primes" | IX.20 | D | ∀ list, ∃ prime not in it | V |
| 102 | Euclid's lemma; every composite has a prime factor | VII.30–32, IX.14 | D (theorems) | Prove; don't import from the stdlib | V |

### 1.8 Book X (incommensurables)

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 103 | Commensurable / incommensurable (Def X.1) | X | P | ∃ u, a = m·u ∧ b = n·u | V |
| 104 | Commensurable / incommensurable in square (Def X.2) | X, XIII | D | The squares (row 25) commensurable as areas | V |
| 105 | Assigned ("rational") line; rational / irrational lines and areas (Def X.3–4) | X.19 on, XIII.6, XIII.11, XIII.16–17 | D | Relative to a parameter ρ. Rational line = commensurable with ρ in length **or in square only**. Rational area = commensurable with sq(ρ). Irrational line = side of an irrational area. **Trap:** not the modern ℚ | V |
| 106 | Ratio of a number to a number | X.5–9 | D | `numratio x y m n := mmul n x = mmul m y`, or x:y :: m·u : n·u. Joyce (J:X.5): "the proof here assumes … V.Def.5 and VII.Def.20 are compatible". Prove that bridge | V (J:X.5) |
| 107 | Side of an area (the square equal to it) | X.21 on | D | Exists for rectilinear areas by II.14 | V |
| 108 | Breadth produced by applying an area to a line | X.20, X.22, X.60–65, X.97–102, X.112–113 | D | I.44 with a right angle, plus a uniqueness lemma | V |
| 109 | "The square on the greater exceeds the square on the less by the square on a line commensurable with it" | X.14, X.17–18, Defs X.II–III | D | Via I.47 and the X.14 lemma | V |
| 110 | Medial line / area | X.21–28 | D | Side of a rectangle on rational lines commensurable in square only | V |
| 111 | The 13 irrationals: medial; binomial, 1st/2nd bimedial, major, side of a rational plus a medial area, side of the sum of two medial areas (X.36–41); apotome, 1st/2nd apotome of a medial, minor, that which produces with a rational area a medial whole, that which produces with a medial area a medial whole (X.73–78) | X, XIII.6, XIII.11, XIII.16–17 | D | Nested definitions over rows 103–110 | V |
| 112 | First–sixth binomial; first–sixth apotome (Defs X.II.1–6, X.III.1–6) | X.48–65, X.85–102 | D | | V |
| 113 | "Divided at one point only"; "annex" | X.42–47, X.79–84 | D | Uniqueness statements | V |
| 114 | X.1 (subtract more than half repeatedly) | X.1, XII | P (theorem) | From Archimedes + differences (row 71) + "greater than its half". Joyce (J:X.1): Def V.4 doesn't literally justify the first step | V (J:X.1) |
| 115 | Square numbers whose sum is / is not square | X.29 Lemmas, X.33 | D | Number theory | V |

### 1.9 Books XI–XIII (solids)

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 116 | Solid, face (Def XI.1–2) | XI on | N | A representation of polyhedra (vertex lists + faces) | V |
| 117 | Plane in space; incidence; two planes meet in a line; dimension 3 | XI.1–3 on | N (high risk) | J:XI.1/XI.3: "there are no postulates for solid geometry"; XI.3 needs a dimension axiom ("there is no postulate limiting space to three dimensions"). New axioms with no paper behind them, so a model is needed (HANDOFF §6) | V (J:XI.1, J:XI.3) |
| 118 | Plane geometry inside every plane | XI.1 on, XII.17 (circles in several planes) | N (design) | Euclid applies Books I–VI in arbitrary planes and compares lengths/angles across planes. Proposal (I): for each plane P, build a `SystemE` instance whose points lie in P, with **shared** Segment/Angle/Area types and functions, so every Book I–VI theorem transfers. Needs cross-plane superposition (copying a triangle into another plane) | V (J:XII.17) / I |
| 119 | Line at right angles to a plane (Def XI.3) | XI.4–19, XII, XIII | D (after 117) | ∀ M in P through the foot, right angle. Existence is XI.11–12 | V |
| 120 | Plane at right angles to a plane (Def XI.4) | XI.18–19, XII.17 | D | | V |
| 121 | Inclination of a line / plane to a plane; similarly inclined (Def XI.5–7) | (few uses) | D | A plane `Angle`, not a new kind | V |
| 122 | Parallel planes (Def XI.8) | XI.14–17, XI.24 on | D | Planes that don't meet | V |
| 123 | Parallel lines in space | XI.6–10 | D | **Trap:** Def I.23 says "being in the same plane". In 3D, "do not meet" is not enough (skew lines); require coplanarity | V |
| 124 | Similar solids; "equal and similar" solids (Def XI.9–10) | XI.25–XII | N (axiom) + trap | J:XI.28: Def XI.10 is the justification of a conclusion ("since the faces … are congruent, the prisms are equal"), i.e. used as an axiom, including for mirror images. Restrict to the convex prisms/pyramids actually used (I: for nonconvex solids, congruent faces don't determine the solid). Risk: medium | V (J:XI.28, J:XI.25 guide) |
| 125 | Solid angle (Def XI.11); "equal" solid angles | XI.20–26, XIII.18 remark | D | Apex + ≥ 3 non-coplanar rays. Equality (XI.26) is never defined; use congruence of the face angles (trihedral). **Not a magnitude kind:** never added; only compared through face-angle sums (XI.21) | V / I |
| 126 | Pyramid, prism (Def XI.12–13); parallelepiped (undefined, from XI.24) | XI.24–39, XII.3–9 | D (after 116) | | V |
| 127 | Sphere: centre, axis, diameter (Def XI.14–17) | XII.17–18, XIII.13–18 | N | Defined by rotating a semicircle, but XII.17 uses "plane sections through the centre are circles" without proof. Represent as a locus (a new sort or predicate on points). The rotation definition is unavailable (there are no motions) | V (J:XII.17) |
| 128 | Cone, cylinder, axis, base; similar cones/cylinders (Def XI.18–24) | XII.10–15 | N | Solids of revolution; need a volume (row 130) and exhaustion | V |
| 129 | Cube, octahedron, icosahedron, dodecahedron; pyramid (tetrahedron) (Def XI.25–28) | XIII.13–18 | D (after 116–117) | Vertex configurations; "comprehended in a sphere" = all vertices on it | V |
| 130 | Volume as a magnitude kind | XI.25 on, XII | N | A `Volume` type with a `Magnitude` instance, volume of polyhedra (additivity, the congruence axiom of row 124), and of cone/cylinder/sphere. Cross-kind proportions with Area/Segment (XI.25, XI.32, XI.34) are already allowed by Def V.5 | V (J:XI.25) |
| 131 | Method of exhaustion | XII.2, 5, 10–12, 16–18 | P + N | X.1 + Archimedes (planned), plus curvilinear "whole > part" (circle > inscribed polygon; circle < circumscribed square; segment < parallelogram, all used in J:XII.2), plus row 73 as Euclid writes it | V (J:XII.2) |
| 132 | Inscribe a polygon / polyhedron avoiding a concentric circle / sphere | XII.16–17 | D (theorem) | | V |
| 133 | Regular pentagon angle = "a right angle and a fifth"; only five regular solids | XIII.18 lemma and remark | D | 5·x = 6·R via `mmul`; needs XI.21 | V (J:XIII.18 / Book XIII index) |

### 1.10 Cross-cutting and implicit notions

| # | Concept | Where | St. | Sketch / notes | Src |
|---|---|---|---|---|---|
| 134 | Area of curvilinear plane figures (circle, segment, semicircle, sector) in the **same** kind as rectilinear area | Def I.17, III.24, III.26, XII.2 | N (medium–high risk) | XII.2 compares circles with polygons ("the circle ABCD is greater than the polygon inscribed in it"), so this is the same kind as `Area`, not a new one. New functions `circ_area α`, `seg_area …`, with transfer rules (circle = inscribed polygon + segments; segment < containing parallelogram) and congruence. **Consistency:** a model must give circle areas, i.e. contain π: an ℝ-model with Jordan measure, not "any ordered field" | V (J:XII.2, J:III.24) |
| 135 | Finite sequences ("any number of", "as many as we please") | II.1, V.1, V.12, V.22, VI.20, VII.3, VII.12, VIII, IX, XII.2 | D | `list` + recursion; counting with `nat` is allowed (HANDOFF §4.1) | V |
| 136 | Induction-like "and so forth" / "doing this repeatedly" | V.22, IX.8–13, IX.35, X.1, XII.2 | C | Coq `nat` induction. Euclid never states induction (I) | V |
| 137 | Well-ordering of numbers (descending chains stop) | VII.1–2, VII.31 | C | `nat` is well-founded; J:VII.2 notes it is an unstated assumption | V (J:VII.2) |
| 138 | Continuity (circles and lines meet) | I.1, I.22, III | C | E's intersection rules; nothing more is needed until XII (row 73) | V |
| 139 | Zero magnitudes | — | C (deviation) | E has 0, Euclid doesn't (HANDOFF §4.2) | — |
| 140 | Angles beyond two right angles | I.15 Cor, VI.33, XI.21 ("less than four right angles") | C abstractly / trap | Abstract `Angle` sums are unbounded; geometric angles are ≤ 2R. Fine for I.15 Cor and XI.21; not fine for VI.33 (row 85) | V |
| 141 | "Given" (a given line, angle, figure) | everywhere | C | Hypotheses. The *Data* is not part of the *Elements* | I |
| 142 | Horn / mixed angles | III.16, III.31, Def III.7 | O | Already scoped out; would need a separate non-Archimedean kind | V |

---

## 2. Book-by-book: what each book needs beyond current coverage

Listed in order of first need. (D) means definable, (N) new primitive or axiom, (P) planned.

**Book I.** Through I.33 everything is covered or definable in one line (acute/obtuse, parallel, exterior angles). Then:
1. (D) **Parallelogram** and its area as △abc + △acd, at I.34. "Diameter bisects" is I.34 itself, so the area must not come from an axiom.
2. (D) "Same parallels / same base" (I.35–41) and "double" (I.41, `mmul 2`).
3. (D) Complements about the diameter (I.43) and "apply in an angle" (I.44).
4. (D) **General rectilinear figure** and its area (I.45). This is the first need for lists and decompositions; decide the representation now.
5. (D) **Square on a line** (I.46–48): relational until the uniqueness lemma is proved.

**Book II.**
1. (D) **Rectangle contained by**, as a relation with no bilinearity (known).
2. (D) Lists of points for II.1.
3. (D) Gnomon (as sums).
4. II.14 needs I.45's polygon area.

**Book III.**
1. (D) Diameter, equal circles (III.1 on).
2. (D) Touching circles (III.6, III.11–13).
3. (D) Distance from the centre (III.14–15).
4. (D) Tangent lines (III.16 Cor on), minus the horn-angle clause.
5. (D) Angle in a segment and similar segments (III.21–24; their well-definedness is III.21).
6. (N) **III.24: superposition of segments plus segment areas**, then III.26 onward: **arcs** (ARCS.md).
7. (D) III.35–37 need `rect`.

**Book IV.**
1. (D) Inscribed/circumscribed definitions and polygon tuples.
2. (N) IV.11, IV.15–16 need arcs via III.26–30 (ARCS.md).
3. (D) Regular polygons need convexity so that vertex angles are interior angles.

**Book V.**
1. (P) Archimedes; Def V.5 and V.7.
2. (D) Prove trichotomy of ratios.
3. (N, small) Difference existence in `Magnitude`, or carry remainders explicitly.
4. Avoid divisibility (V.5) and fourth-proportional existence (V.18) by using alternative proofs.
5. (D) Lists for V.12 and V.22.

**Book VI.**
1. (D) Similar figures (triangles first, then lists), height, reciprocal proportion, extreme and mean ratio.
2. (D) Compound ratio as a relation (VI.23).
3. (D) Application with defect/excess (VI.27–29).
4. (N) VI.33 needs arcs and a reformulated proof (the angle multiples go beyond 2R).

**Books VII–IX.**
1. (D) All definitions are definable.
2. Main issue: a **discipline** on `nat` multiplication (Def VII.15 = repeated addition; VII.16 commutativity, VII.17–19 and VII.30 are theorems).
3. Prove the number-proportion facts Euclid omits (VII.19 guide).
4. (D) Lists for VIII and IX.

**Book X.**
1. (D) Everything, once squares, rectangles, application of areas (I.44), side of an area (II.14) and the number↔magnitude ratio bridge (X.5) exist.
2. X.1 needs Archimedes plus differences.
3. The 13 irrationals are nested definitions relative to a parameter line ρ.

**Book XI.**
1. (N) `Plane` sort, incidence, a dimension axiom, and per-plane SystemE instances with shared magnitudes.
2. (D) Perpendicular to a plane, parallel planes, coplanar parallels.
3. (N) `Volume` kind and solids (polyhedra).
4. (N) Def XI.10 as a congruence axiom for (convex) solids.
5. (D) Solid angles as configurations, not magnitudes.

**Book XII.**
1. (N) **Curvilinear areas** (circle) in the Area kind, with transfer rules.
2. (N) Volumes of cones, cylinders and spheres.
3. (N) Sphere as a primitive.
4. Fourth-proportional existence: an axiom, or reformulated exhaustion proofs.
5. Consistency needs an ℝ-based model (π).

**Book XIII.**
1. (D) Nothing new beyond Books IV, VI, X, XI and XII: regular solids as configurations, "comprehended in a sphere", extreme and mean ratio, the irrationals.
2. XIII.8–10 go through VI.33 (arcs).

---

## 3. Faithfulness traps

Each item is a shortcut that would turn something Euclid proves into a definition or an axiom.

| # | Tempting shortcut | Why it's wrong | Where Euclid proves it |
|---|---|---|---|
| T1 | `rect a b := a * b`, or a primitive `rect` with bilinearity (LeanEuclid's `rectangle_area`) | Distributivity, the binomial square and the like are Book II's content | II.1–10 (J:II.1) |
| T2 | `sq_on`/`rect` as functions from the start | Uniqueness ("any square on equal lines is equal") is a congruence theorem, and a function needs a description axiom | I.46–47 + I.4/I.34 |
| T3 | LeanEuclid's `parallelogram_area` / `sum_parallelograms_area` axioms | "The diameter bisects the parallelogram" | I.34 (J:I.34) |
| T4 | Polygon area as a well-defined function of the vertices | Independence of the triangulation is assumed by Euclid and proved by no one in the *Elements* (De Zolt) | (I.45 decomposes ad hoc) |
| T5 | Def I.17's "the diameter bisects the circle" as an axiom | It is a theorem (needs areas or arcs) | (Heath: Thales; not proved in the *Elements*) (I) |
| T6 | Equal arcs ⇔ equal chords, or arcs measured by their chords or central angles by definition | III.26–29 prove these | ARCS.md |
| T7 | Similar segments / angle in a segment taken as well-defined by definition | Equality of all angles in a segment is III.21 | III.21 (J:Def III.11 guide) |
| T8 | "Equal circles" also meaning equal areas | Def III.1 is about radii; area equality would need XII-style theory | J:Def III.1 |
| T9 | VI.33 via `mmul n (angle …)` treated as a geometric angle | Geometric angles are ≤ 2R; III.27 applies only to those | VI.33 (J:VI.33) |
| T10 | `Ratio` as an uninterpreted object, or a setoid before V.11 | Transitivity of "same ratio" is V.11 | V.11 (HANDOFF §7) |
| T11 | Compound / duplicate ratio as a product or square of ratio objects | They are relations via ex aequali with constructed intermediates | VI.23 (J:VI.23), Def V.9 |
| T12 | Trichotomy of ratios assumed (e.g. a decidable `Ratio` order) | Needs Archimedes, and Euclid uses it unproved | J:Def V.4 guide |
| T13 | Adding n-th-part existence (divisibility) or fourth-proportional existence to `Magnitude` | Unneeded for V.5 and V.18 (alternative proofs); for areas it is a hidden completeness axiom | J:V.5, J:V.18 |
| T14 | Alternando across kinds | V.16 needs all four of one kind | V.16 |
| T15 | Number multiplication = `Nat.mul` with `lia`/`nia`/stdlib lemmas | `lia` proves commutativity and distributivity (verified locally: both goals close), which are VII.16 and VII.5–8/17-type results. HANDOFF §7 says "`lia` is fine here"; restrict it to additive facts over an opaque Euclid multiplication defined by Def VII.15 | VII.16 (J:VII.16) |
| T16 | Number proportion defined as ad = bc | That is VII.19; the definition is by part/parts (Def VII.20) | VII.19 (J:VII.19, J:Def VII.20) |
| T17 | Stdlib `prime`, `Nat.gcd`, `Nat.Prime` facts | They carry VII.1–3, VII.30–32 and IX.14 as library lemmas | VII.1–3, VII.30–32 |
| T18 | Magnitude ratio = number ratio by definition | X.5 assumes Defs V.5 and VII.20 agree; that must be proved | J:X.5 |
| T19 | Euclid's "rational" = ℚ-multiple of ρ | It includes "commensurable in square only" | Def X.3 |
| T20 | Archimedes for every kind as separate unproved axioms | Possibly derivable from Segment alone (Joyce's suggestion); fewer axioms means less consistency risk | J:Def V.4 guide |
| T21 | Sphere / cone / cylinder by rotation, or plane sections of a sphere being circles by definition | Choose the locus definition and state the section property as a theorem or an explicit axiom, not silently | J:XII.17 |
| T22 | Def XI.10 ("equal and similar solids") applied to any solids | Used as an axiom; restrict to convex polyhedra, mirror images included | J:XI.28 guide |
| T23 | 3D "parallel" = not meeting | Def I.23 requires coplanarity | Def I.23 |
| T24 | X.1 assumed as a primitive exhaustion principle | It is a proposition (from Def V.4) | J:X.1 |

---

## 4. New magnitude kinds (beyond Segment, Angle, Area)

| Kind | Needed from | Why it must be separate | Notes |
|---|---|---|---|
| **Arc** (circumference) | III.26 | Not comparable with segments (no rectification in Euclid). Arcs of *unequal* circles are different kinds (Joyce, Book I guide), so the type is indexed by the circle or radius class | ARCS.md |
| **Volume** (solid) | XI.25 | Euclid never adds a solid to an area or a line; cross-kind relations go only through Def V.5 proportions (XI.25, XI.32, XI.34) | New axioms; needs a 3D model |
| **Number** | VII | Numbers are counts of units; X.5 links them to magnitudes only through ratios. Not a `Magnitude` instance in the geometric sense; `nat` with Euclid's own multiplication | HANDOFF: `nat`; see T15 |
| *(not a kind)* Curvilinear area | XII.2 | Must be the **same** kind as `Area`: Euclid compares circles with polygons | New functions into `Area` (row 134) |
| *(not a kind)* Ratio | V | Compared but never added (Joyce, Book I guide) | Setoid after V.11 |
| *(not a kind)* Solid angle | XI.11 | Only "equal" (XI.26) and face-angle sums; never added | A configuration |
| *(out)* Horn / mixed angle | III.16 | Non-Archimedean | Out of scope |

---

## 5. Prioritised gap list (what blocks soonest)

1. **Rectilinear figure / polygon representation and its area**: blocks I.34–I.45 (still Book I). Decide between lists and fixed tuples, convexity conditions, and decomposition-relative statements (T3, T4).
2. **Square-on and rectangle-contained-by as relations with uniqueness lemmas**: blocks I.46–48, all of Book II, III.35–37, VI.16–17, X (T1, T2).
3. **Finite lists of points and magnitudes**: II.1, I.45 for n-gons, V.12, V.22, VI.20, VIII–IX.
4. **Tangency, touching circles, angle in a segment, similar segments**: Book III from III.6. All definable, but check early that E's rules can prove III.16–19 without new axioms.
5. **Arcs plus circle-segment superposition** (III.24 → III.26–30 → IV.11/15/16, VI.33, XIII.8–10): ARCS.md. Coordinate on III.26, whose proof goes through segment *areas*.
6. **Book V foundations**: the Archimedes axiom (planned); decide on **difference existence** in `Magnitude` (missing today); prove trichotomy; commit to avoiding divisibility and fourth proportionals (T12, T13).
7. **Book VI relations**: compound/duplicate ratio as relations; similar n-gons; VI.33's angle-multiple problem (T9, T11).
8. **Number-theory discipline** before Book VII: define multiplication by Def VII.15, ban `lia`/`nia`/stdlib on products, define proportion by Def VII.20 (T15–T17). This contradicts HANDOFF §7's "`lia` is fine here".
9. **Book X bridge**: number ratio ↔ magnitude ratio (X.5), commensurability in square, side of an area, breadth of an applied area (T18, T19).
10. **Curvilinear area** in `Area` (circle, segment) with transfer rules: needed in a weak form by III.24/26 and fully by XII.2. A consistency model must contain π (row 134).
11. **3D**: `Plane` sort, dimension axiom, per-plane SystemE instances with shared magnitudes, `Volume`, convex-solid congruence (Def XI.10), sphere. The largest new axiom surface (HANDOFF §6).
12. **Fourth-proportional existence for Book XII**: reformulate the exhaustion proofs, or add a completeness-type axiom on Area/Volume.

---

## Pages read

**Book indexes** (all definitions, postulates, common notions and proposition statements): `bookI/bookI.html` … `bookXIII/bookXIII.html` under https://mathcs.clarku.edu/~djoyce/elements/.

**Proposition and definition pages consulted** (proof and guide):
- I.34, I.43, I.44, I.45
- II.1, II.14
- III.24, III.26, III.35
- IV.16
- V.5, V.18
- VI.1, VI.23, VI.28, VI.33
- VII.2, VII.16, VII.19
- X.1, X.2, X.5
- XI.1, XI.3, XI.25, XI.28, XI.31
- XII.2, XII.17
- XIII.18
- Def III.1, Def III.11, Def V.4, Def VII.20

These follow the pattern `bookN/propNk.html` and `bookN/defNk.html`. Def VI.5 and the Def XI.10 / Def I.17 pages return 404 under that naming. The claim about Def XI.10 rests on the J:XI.28 and J:XI.25 guides.

**Local check:** `lia` proves `forall a b : nat, a*b = b*a` and `a*(b+c) = a*b+a*c` (Coq 8.20.1, `rocq-euclid` switch).

Rows marked **I** are inferences. In particular, these were not checked:
- that E proves the tangency facts
- that Archimedes for Area derives from Segment
- the convexity caveat for Def XI.10
- that difference existence is low-risk
