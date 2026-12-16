# Plan: Book I, Props. 34–48 (research only, nothing edited or compiled)

Sources read: docs/HANDOFF.md (§4.1, 4.1a, 4.5, 7, 9), src/Polygon.v, src/Figures.v,
src/Tactics.v (header, normalisation, cases), Book1_Prop14/16/22/23.v, SystemE_Core.v
(area rules, lines_intersect), LeanEuclid Book/Prop26–48.lean, SystemE/Theory/*.lean,
SystemE/Meta/Smt/EuclidTheory.lean.

## 0. Key observation: hidden uses of banned axioms

LeanEuclid's SMT theory (Meta/Smt/EuclidTheory.lean, lines 356–908) contains **all** the banned
extras: intersection_lines_common_point, parallel_line_unique, intersection_symm,
parallelogram_same_side, flat_angle_if/onlyif, parallelogram_area, sum_parallelograms_area,
rectangle_area. So any `euclid_finish` or `euclid_apply` side condition in Props. 34–48 may
use them without naming them. Grepping the .lean files finds only the explicit ones. The
implicit ones I inferred are marked (impl).

Replacements available now:

| Banned | Replacement |
|---|---|
| parallelogram_same_side | `form_parallelogram_pgram` + the `cquad` fields, `cquad_diag_opposite`, `cquad_distinct` (Polygon.v §3–4) |
| intersection_lines_common_point | `lines_meet_intersect` (Polygon.v §2) |
| intersection_symm | negative form `not_intersects_sym` (Polygon.v). Positive form needs L ≠ M known, because line equality is not decidable constructively; in practice use `intersection_lines` to get the point |
| parallelogram_area, sum_parallelograms_area | theorems of the same names in Polygon.v (same statements, same `form_parallelogram`) |
| extend_point_longer (+ I.3) | circle construction as in Book1_Prop16/22/24: `circle_from_points` + `intersection_circle_line_extending_points` (or I.2′ then a circle) |
| point_between_points_shorter_than | lemma in Book1_Prop5.v |
| rectangle_area | **dropped**: I.47/I.48 restated with areas of squares (§3 below) |
| flat_angle_* | not needed in 34–48 if every "two right angles" comes from I.13/I.29/I.14 |
| **parallel_line_unique (Playfair)** | **GAP: needs new lemmas, see L1/L2** |

**New lemma L1 (Playfair, transversal form)**: used (impl) in I.39, 40, 42, 44, 46, 47 and
LeanEuclid's I.30.

    Lemma parallel_transversal_meets L M N p :
      L <> M -> ~ intersects_line L M -> on_line p L -> on_line p N -> N <> L ->
      intersects_line N M.

Proof sketch from E:
1. Pick q on M and the line PQ.
2. If N = PQ, done (`lines_meet_intersect`). Avoid deciding this: pick x ≠ p on N off PQ, or
   handle it via `point_eq_dec`.
3. Take y on L on x's side of PQ, and z opposite q w.r.t. L.
4. Split with `same_side_pigeon_hole` (a constructive disjunction):
   - x on q's side of L: x is inside the angle y p q, so ∠xpq < ∠ypq. I.29 gives
     ∠ypq + ∠pq(·) = 2R, so `lines_intersect` (Post. 5) applies.
   - Otherwise: use the point x′ of N beyond p, which lies on the other side of PQ, with the
     ray of L opposite y.

**First check whether the I.16–33 agent already proves this for I.30**: LeanEuclid's I.30
calls `intersection_lines EF GK` where GK meets CD ∥ EF. That is the same lemma.

**L2 (Playfair proper, if needed)**: `parallel_unique`: p ∉ M, L and N through p, neither
meeting M ⇒ L = N. Constructive route as in Book1_Prop14:
- pick x ≠ p on N and y ≠ p on L;
- prove `area p y x = 0m` by `euclid_by_contra` (the goal becomes False, so case splits are
  free), using L1;
- then `degenerated_area_if` and `two_points_determine_line`.

## 1. Infrastructure needed before I.34 (Tactics.v; coordinate with the I.16–33 agent)

**T1. Area normalisation in `euclid_normalize`.**
- Today only segments and angles are normalised; Tactics.v line 64 says "area symmetries are
  not normalised".
- I.34–48 are mostly area equations over 4–12 points. `mag_linear` matches atoms
  syntactically, so without this almost every `euclid_finish` fails.
- Add: when `area x y z` and any permutation of it both occur, rewrite the permutation into the
  first one. `area_symm_1`/`_2` are unconditional; `area_swap12`/`area_swap23` are in Polygon.v.

**T2. Unfolding `form_parallelogram`.**
- It is defined in Polygon.v, which Tactics.v does not import, so `euclid_intros` will not
  unfold it.
- Recommended: Tactics.v does `Require Import Polygon` (no cycle: Polygon needs only
  SystemE_Core + MagnitudeTactic) and adds `form_parallelogram` to its unfold list.
- No Polygon.v edit is needed. I checked for name clashes (ss_off_l, lines_meet_intersect,
  triangle, …): none.

**T3. Diagram bridge lemmas for parallelograms (new Book1 helper file or Book1_Prop34.v).**

    Lemma fp_facts a b c d AB CD AC BD :
      form_parallelogram a b c d AB CD AC BD ->
      same_side c d AB /\ same_side d b AC /\ same_side a b CD /\ same_side a c BD /\
      a<>b /\ a<>c /\ a<>d /\ b<>c /\ b<>d /\ c<>d /\ AB<>CD /\ AC<>BD /\
      (forall BC, on_line b BC -> on_line c BC -> opposite_sides a d BC) /\
      (forall AD, on_line a AD -> on_line d AD -> opposite_sides b c AD).

Proof: `form_parallelogram_pgram` (vertices a b d c), `cquad_distinct`, and
`cquad_diag_opposite` on the original and the rotated quadrilateral. These are exactly what
LeanEuclid's `parallelogram_same_side` plus SMT gave for free.

Also `fp_intro`: build `form_parallelogram` from the sides, i.e. `pgram_intro` with the
same-side clause from `same_side_of_parallel`. I.42, I.44, I.45 and I.46 all need it.

**T4. Diagonal intersection in vertex order a b d c** (`cquad_diagonals_cross` re-indexed),
for I.35, I.43 and I.47.

## 2. Per proposition

Notation: FP = `form_parallelogram` (LeanEuclid order a,b,d,c: a,b on AB; c,d on CD; a,c on
AC; b,d on BD).

**Constructivity rule.** Area, angle and segment equations, `<`, and negations are decidable
goals (`euclid_by_contra`), so LeanEuclid's `by_cases` port directly. This covers I.35′, 36′,
37′, 39, 40 and 41. Existential goals (I.42, 44, 45, 46) must avoid case splits: use E's
disjunction rules (`same_side_pigeon_hole`, `between_points`). LeanEuclid has no `by_cases` in
42/44/45/46, so this is OK.

### I.34
- **LeanEuclid:** FP a b c d + line BC ⇒ ab = cd, ac = bd, ∠abd = ∠acd, ∠bac = ∠cdb,
  △abc = △dcb. Proof: I.29‴ twice (alternate angles along BC), I.26 (ASA). Also 34′ without
  BC.
- **Banned (impl):** parallelogram_same_side, needed for `opposite_sides a d BC` (I.29‴), the
  triangles' nondegeneracy, and c inside ∠abd for the angle sums (`sum_angles_if`).
- **Replace:** T3 `fp_facts`.
- **Euclid:** same proof.
- **Polygon.v:** provides everything the statement needs (FP verbatim). It does **not** need
  editing. Polygon.v cannot import Book files, so put the Euclid-reading corollaries in
  Book1_Prop34.v:
  `pgram_bisect : pgram_area_is a b c d A -> A = area a b c + area a b c`
  (and the same for `quad_area_bd`). This retires COVERAGE trap T3 / HANDOFF §4.1a row.
- **Difficulty:** low–medium. Needs I.26 and the I.29‴ variant from the other agent.

### I.35 (+35′)
- **LeanEuclid:** FP a d b c and FP e f b c on the same parallels AF ∥ BC, with between a d e,
  between d e f, and g = CD∩EB; then △abd + △dbc = △ebc + △ecf. Proof: 34′ ×2, ad = ef, ae = df
  (adding de), I.29⁗ (corresponding angle), I.4 (△aeb ≅ △dfc), `euclid_finish`.
- **Banned (impl):** parallelogram_area / sum_parallelograms_area and parallelogram_same_side
  in the final area step.
- **Euclid (Joyce):** triangles EAB = FDC (I.4); subtract the common triangle DGE, so the
  trapezia ABGD = EGCF; add GBC.
- **Recommended:** Euclid's own route, which is formalisable with only `sum_areas_if` (6
  uses):
  - △eab = △abd + △dbe (d between a,e); △dbe = △dbg + △dge (g between b,e);
  - △fdc = △dce + △ecf (e between d,f); △dce = △dge + △gce (g between d,c);
  - so △abd + △dbg = △gce + △ecf (subtract dge: `mag_linear` cancellation);
  - add △gbc: △dbg + △gbc = △dbc (g between d,c) and △gbc + △gce = △ebc (g between b,e).

  Diagram facts needed:
  - g between d and c: e is between d and f, so d and f are opposite w.r.t. EB; f and c are on
    the same side (fp_facts); so d and c are opposite.
  - g between b and e: a and b are on the same side of CD; d is between a and e, so a and e
    are opposite.
- **35′ cases** (LeanEuclid's 4 branches):
  - the non-overlapping case: 35;
  - the overlapping case (e between a and d, or e = d): direct, via I.4 + `sum_areas_if`;
  - a = e: trivial;
  - the mirror cases.

  The goal is an area equation, so case splits are constructive.
- **Difficulty:** high (most diagram bookkeeping of the block).

### I.36 (+36′)
- **LeanEuclid:** equal bases bc = fg on BG, same parallels. Proof: join BE, CH; 34′ (bc = eh);
  I.33 makes EBCH a parallelogram; 35′ twice. 36′ splits on `same_side e b CH` (OK, the goal
  is an area equation).
- **Banned (impl):** parallelogram_same_side, for the `euclid_assert formParallelogram e h b c`.
- **Replace:** `fp_intro` + I.33's conclusion.
- **Euclid:** same.
- **Difficulty:** medium.

### I.37 (+37′)
- **LeanEuclid:** △abc = △dbc when AD ∥ BC and d is on c's side of AB. Proof:
  - I.31 twice; BE ∥ AC meets AD at e, CF ∥ BD meets AD at f;
  - 35′ on EBCA, DBCF; I.34 twice (halves); "halves of equals" is x+x = y+y ⇒ x = y, which
    `mag_linear` handles.
- **Banned (impl):** intersection AD∩BE: AD ∥ BC and BE meets BC at b, so L1 is needed (with
  BE ≠ BC, since BE ∥ AC, which meets BC). Also needs building the FP hypotheses of 35′
  (`fp_intro`).
- **Euclid:** same.
- **Difficulty:** medium.

### I.38
- As I.37 with 36′ (equal bases).
- **Banned (impl):** L1 ×2.
- **Difficulty:** medium.

### I.39
- **LeanEuclid:** converse of I.37: ¬ AD∩BC. Proof by contradiction (the goal is a negation:
  intro, then False; case splits are free):
  - AE ∥ BC through a meets BD at e (**L1**: AE ∥ BC, BD meets BC);
  - △ebc = △abc = △dbc (I.37), so e = d (the less equals the greater: `sum_areas_if` and
    positivity on b,e,d), so AE = AD; contradiction.
  - Euclid's omitted case (c, d on opposite sides of AB) is handled by symmetry.
- **Euclid:** "the less equal to the greater".
- **Difficulty:** medium.

### I.40
- As I.39 with I.38. Omitted case a = f.
- **Banned (impl):** L1.
- **Difficulty:** medium.

### I.41
- **LeanEuclid:** FP a d b c + e on AE ∥ BC ⇒ △abc + △acd = △ebc + △ebc. Proof: 37′ + I.34.
  Case a = e.
- **Euclid:** same.
- **Difficulty:** low–medium.

### I.42 (+42′, 42″, 42‴)
- **LeanEuclid:** a parallelogram equal to a triangle with a given angle. Proof:
  - I.10 midpoint e; I.23′ angle at e;
  - I.31 AG ∥ BC; f = AG∩EF; CG ∥ EF; g = CG∩AG;
  - FP; I.38 (abe = aec); I.41.
  - 42″/42‴ first copy the triangle onto the given line (extend_point_longer + I.3, I.23, I.4).
- **Banned:** extend_point_longer (explicit, in 42″ and 42‴), to be replaced by circle
  constructions. Two intersections need L1. FP needs `fp_intro`.
- **Statement change:** LeanEuclid's 0 < ∠ < 2R does **not** give a genuine angle in E (see
  Book1_Prop23.v header). Use `form_rectilinear_angle d1 d2 d3 D12 D23 /\ D12 <> D23`, as our
  I.23 does.
- **Euclid:** same.
- **Difficulty:** medium–high (four variants, existential conclusions, no case splits).

### I.43
- **LeanEuclid:** the complements are equal. Proof:
  - I.34 ×3;
  - `sum_areas_if` ×6;
  - `parallelogram_area` ×2 (explicit, now a Polygon.v theorem, OK to use);
  - two area asserts.
- **Banned (impl):** parallelogram_same_side, for
  - k strictly between a and c;
  - e between a,b; g between b,c; f between d,c;
  - the nondegeneracy hypotheses of `sum_areas_if`.

  These must be derived as diagram lemmas from FP (fp_facts, Pasch). This is the main work.
- **Euclid:** "from equals (ABC = ACD) subtract equals (AEK = AHK, KGC = KFC)": the same
  algebra.
- **Difficulty:** medium–high.

### I.44 (+44′)
- **LeanEuclid:**
  - 42″ (parallelogram BEFG on the extension of ab);
  - I.31 AH; I.30; h = AH∩FG (L1);
  - k = HB∩EF via I.29⁗⁗ (co-interior angles = 2R, so the smaller sum < 2R, then E's
    `lines_intersect`). This is Euclid's own Post. 5 step;
  - KL ∥ AB; l, m (L1);
  - I.43; I.15.
- **Banned:** extend_point_longer (via 42″); L1 ×3 (impl); parallelogram_same_side (impl) for
  the FP hypotheses of I.43, and `between` facts on the diameter HK.
- **Euclid:** same.
- **Difficulty:** high (existential; long diagram chain).

### I.45
- **LeanEuclid:** only the quadrilateral ABCD cut by DB:
  - 42 on △abd; 44′ on △dbc applied to gh;
  - I.29⁗⁗, I.14 ×2 (straight lines kh-hm, fg-gl);
  - 34′ ×2; I.30; I.33.
- **Banned (impl):** sum_parallelograms_area (to add the two parallelograms; now a Polygon.v
  theorem), parallelogram_same_side.
- **Euclid:** same, for ABCD, with "similarly for any rectilinear figure".
- **Recommended:** prove
  - **(a)** a merge lemma `p45_merge`: FP f g k h with angle θ, plus a triangle t ⇒ a
    parallelogram f l k m with angle θ whose area is the old one plus △t. This is LeanEuclid's
    proof body;
  - **(b)** `proposition_45` verbatim (two triangles) as a corollary;
  - **(c)** the general Euclid statement via Figures.v:

        Theorem proposition_45_figure ps T A e1 e2 e3 E12 E23 :
          figure_area_via ps T A -> form_rectilinear_angle e1 e2 e3 E12 E23 -> E12 <> E23 ->
          exists f l k m FL KM FK LM, form_parallelogram f l k m FL KM FK LM /\
            angle f k m = angle e1 e2 e3 /\ area f k m + area f l m = A.

    Proof: induction on T, using `dissected_tris_nondeg`, `dissected_nonnil` and
    `figure_area_via_sum`; base case I.42 (needs nondeg → form_triangle, which is easy); step
    `p45_merge`. Only the list of nondegenerate triangles is used, so no De Zolt (Figures.v
    design holds).
- **Difficulty:** high.

### I.46 (+46′)
- **LeanEuclid:**
  - I.11″, extend_point_longer + I.3 (ad = ab);
  - I.31 ×2; e = DE∩BE (L1: BE ∥ AD, which meets DE at d);
  - 34′, I.29.
- **Banned:** extend_point_longer, to be replaced by a circle with centre a through b meeting
  the line AC (Book1_Prop16 pattern); L1.
- **Euclid:** same.
- **Statement:** keep LeanEuclid's (FP + 4 sides + 4 right angles), and add `sq_on_exists`
  (§3).
- **Difficulty:** medium.

### I.47
- **LeanEuclid statement:** |bc|·|bc| = |ba|·|ba| + |ac|·|ac|. This is real multiplication and
  cannot be expressed here (HANDOFF §4.1).
- **Proof:**
  - 46′ ×3, squares on the far side;
  - 6 "missed by Euclid" facts: I.17, I.13, I.16;
  - AL ∥ BD (I.31), I.30, l, l′ (L1);
  - I.14 ×2 (CA, AG in a straight line);
  - I.4 ×2 (△abd ≅ △fbc, △ace ≅ △bck);
  - I.41 ×4;
  - **rectangle_area ×3 (explicit)**, sum_parallelograms_area, parallelogram_area.
- **The rectangle_area steps only translate triangle sums into products.** Dropped. LeanEuclid's
  last assert, already in our vocabulary, is the real content:
  △bde + △bec = △gfb + △gba + △kca + △kah.
- **Euclid:** same proof: BL = 2·ABD = 2·FBC = GB; CL = HC; add.
- **Statement:** see §3.
- **Difficulty:** very high. LeanEuclid itself needed maxHeartbeats 0. Expect `mag_linear`
  FM blowups with about 20 area atoms: split into many `euclid_assert` steps and pass
  `mag_linear` only the relevant equations (cap memory).

### I.48
- **LeanEuclid:**
  - I.11″, extend_point, extend_point_longer + I.3 (d opposite b w.r.t. AC, with ad = ab);
  - squares by multiplication; I.47; "|dc| = |bc|" from equal squares (real arithmetic);
  - I.8.
- **Banned:** extend_point_longer, to be replaced by a circle construction. The real-arithmetic
  step becomes lemma S3 below.
- **Euclid (Joyce/Heath):** the same, and Euclid silently assumes "equal lines have equal
  squares" and the converse. Here both are lemmas S2 and S3.
- **Difficulty:** medium–high (S3).

## 3. Squares: how to state I.46–48 faithfully without rectangle_area

Euclid, Def. I.22: a square is equilateral and right-angled. Put this in a new file
`src/Squares.v` (after Book1_Prop46; Book II reuses it):

    Definition square a b c d :=   (* cyclic order, Polygon.v's pgram convention *)
      parallelogram a b c d /\ length a b = length b c /\ length b c = length c d /\
      length c d = length d a /\ angle d a b = right_angle /\ angle a b c = right_angle /\
      angle b c d = right_angle /\ angle c d a = right_angle.
    Definition sq_on a b (A : Area) := exists c d, square a b c d /\ A = area a b c + area c d a.

`sq_on` stays relational, per HANDOFF §4.1a ("Square on as function": I.46 + uniqueness).

**Lemmas:**
- **S0 `sq_on_exists`** (from I.46): a ≠ b ⇒ ∃A, sq_on a b A, and a version with the square on
  a chosen side.
- **S1 `sq_on_unique`**: sq_on a b A → sq_on a b B → A = B, plus `sq_on_sym` (a b ↔ b a).
  - Each half-triangle is a right isosceles triangle with legs = ab.
  - I.4 (SAS) gives all six congruence facts, and `area_congruence` gives equal areas. Works
    whichever side and diagonal.
  - `pgram_area_diag_indep` covers the other diagonal.
- **S2 `sq_on_eq`**: ab = cd → sq_on a b A → sq_on c d B → A = B. Same proof.
- **S3 `sq_on_inj`**: sq_on a b A → sq_on c d A → ab = cd.
  - Via `sq_on_lt`: ab < cd ⇒ A < B.
  - Move both right-isosceles halves to a common corner (I.3, I.4): △pxy with legs s, △px′y′
    with legs t, where x is between p and x′ and y is between p and y′.
  - △px′y′ = △pxy′ + △xx′y′ and △pxy′ = △pxy + △xyy′ (`sum_areas_if`), and △xx′y′ > 0.
  - Then use trichotomy on lengths (`mlt_em`). Constructive.

**Statements:**
- I.47: `form_triangle a b c AB BC AC /\ angle b a c = right_angle -> forall A1 A2 A3,
  sq_on b c A1 -> sq_on b a A2 -> sq_on a c A3 -> A1 = A2 + A3`.
  - Proof: build the outward squares (46′), run Euclid's/LeanEuclid's argument to the
    triangle-sum equation, then apply S1.
  - Also keep `proposition_47_tri`, the LeanEuclid-shaped version with explicit squares and the
    triangle-sum conclusion.
- I.48: `form_triangle a b c AB BC AC /\ sq_on b c A1 /\ sq_on b a A2 /\ sq_on a c A3 /\
  A1 = A2 + A3 -> angle b a c = right_angle`. Proof uses S0, S2, I.47, S3, I.8.

## 4. Design decisions (with recommendations)

**D1. Parallelogram area in statements.** Keep LeanEuclid's form: hypotheses use
`form_parallelogram`, and conclusions are explicit two-triangle sums. Port step for step.
Add Euclid-reading corollaries with Polygon.v's `pgram_area_is` only where cheap:
- I.34 bisection;
- I.35/I.36 ("parallelograms are equal");
- I.41;
- I.45.

Do not introduce a parallelogram-area function.

**D2. FP unfolding.** Tactics.v imports Polygon.v and unfolds `form_parallelogram` (T2).
Polygon.v is left unchanged. The alternative is moving the definition to Tactics.v Vocabulary,
which needs a Polygon.v edit.

**D3. Area normalisation in `euclid_normalize`** (T1). This is mandatory; do it first.

**D4. Genuine-angle hypothesis for I.42–45.** Use `D12 <> D23`, as in our I.23, instead of
0 < ∠ < 2R.

**D5. Squares.** Use relational `square`/`sq_on` in a new `src/Squares.v`. Prove I.47/I.48 as
area statements, plus S1–S3. Reuse it for the Book II "rectangle contained by" (rect = same
with two side lengths).

**D6. I.45 scope.** Give both LeanEuclid's two-triangle version and the Figures.v general
version (recommended as the headline theorem).

**D7. Playfair.** Prove lemmas L1 (and L2 if needed) once, in a shared file. Reuse the I.30
agent's version if one exists. Never add an axiom.

## 5. Order of work

1. T1, T2, T3/T4. Coordinate with the I.16–33 agent: Tactics.v is shared. Then L1, unless I.30
   already provides it.
2. Then, in order: I.34 → 41 → 35 → 36 → 37 → 38 → 39 → 40 → 43 → 42 (needs 38, 41) → 44 (42″,
   43, 30, 15) → 45 (+merge lemma, Figures.v version) → 46 → Squares.v S0–S3 → 47 → 48.
3. I.41 depends on 37′, so in practice: 34, 35, 36, 37, 38, 39, 40, 41, 43, 42, 44, 45, 46, S,
   47, 48.

## 6. Risks

1. **Hidden SMT uses of banned axioms.**
   - Playfair (L1) and parallelogram_same_side are needed implicitly in about 10 props.
   - Every diagram fact LeanEuclid's `euclid_finish` got from them must be derived by hand.
   - The largest cases are I.35′'s four configurations, I.43's betweenness facts, and I.44's
     chain.
2. **`mag_linear` blowup on many-area goals** (I.43, I.45, I.47 with 10–20 triangles), and no
   area normalisation yet.
   - Keep to the memory cap.
   - Feed `mag_linear` only the relevant equations: `clear -` as in Polygon.v, or small
     `euclid_assert` steps.
3. **Constructivity of existential props** (I.42, 44, 45, 46, Squares S0).
   - LeanEuclid has no `by_cases` there, but its SMT steps may rely on case reasoning.
   - Each diagram split must come from a disjunctive E rule (`same_side_pigeon_hole`,
     `between_points`). Positive `same_side` goals must use the pigeonhole pattern.
   - Also: S3 (equal squares ⇒ equal sides) is new mathematics that Euclid assumed, and it is
     needed for I.48.
