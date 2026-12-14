# Arcs (circumferences) as magnitudes: research note

**Date:** 2026-12-13. **Status (updated 2026-12-14): implemented.** The class is `src/Arcs.v` (`EArcSig`, `EArcs`, and the bundle `SystemEArcs` over `SystemE`). The R² model is `model/Arcs.v` (arcs by central angle; all six axioms proved; `SystemEArcs_consistent`). Tests are in `tests/ArcsTests.v`. The axioms are A1–A6 of §6.1, unchanged. The draft `drafts/arcs_sketch.v` was deleted. §8 is kept for the record.

**Question.** System E has no arcs. Euclid treats the "circumferences" of circles as magnitudes in III.24–30, IV.11–16, VI.33, XII and XIII. How should a purely synthetic Coq formalization add them, staying faithful to Euclid's proofs?

**Answer in one paragraph.** Add a fourth magnitude type, `Arc`, with a function `arc α b c p`. It denotes "the circumference of α cut off by the chord bc, on p's side of the line bc". Add a constant `circumference α` and six axioms (§6.1):
- symmetry;
- dependence only on the side;
- two complementary arcs make up the circle;
- positivity;
- a point on an arc splits it into a sum;
- a superposition rule: congruent inscribed triangles cut off equal circumferences.

That last rule is the content of Common Notion 4 that Euclid's III.24 relies on. With it, III.24 and III.26–30 become theorems, proved by Euclid's own proofs; so do IV.11, IV.12, IV.15 and IV.16. Some cases Euclid's proofs never covered need supplements, which Heath already supplies (§6.3). `mag_linear` works on `Arc` unchanged; this is verified in the draft. Consistency comes from an analytic model in which arcs are measured by central angle. A second model, in which arcs are measured by length, shows the axioms say nothing about comparing arcs of unequal circles, as in Euclid (§7).

---

## 0. Sources and what was verified

| Source | Used for | How |
|---|---|---|
| D. Joyce, *Euclid's Elements* (Heath translation), <https://mathcs.clarku.edu/~djoyce/elements/> | the text of every proposition in Books III, IV, VI, XII and XIII, and the Book III definitions | All 122 pages were downloaded with `curl` and searched for "circumference", "segment", and citations of III.23–30 and VI.33. The relevant proofs below were read in full. |
| T. L. Heath, *The Thirteen Books of Euclid's Elements*, vol. 2 (Dover 1956), <https://www.math.mcgill.ca/alapierre/math228/books/%5BHeaII56%5D.pdf> | commentary on III.20, 21, 23, 24, 26–30 and VI.33 | Downloaded; `pdftotext`; the passages quoted below were read. |
| Avigad, Dean, Mumma, "A formal system for Euclid's *Elements*" (local text `avigad.txt`; <https://arxiv.org/abs/0810.4315>) | the scope claim | They claim E "captures all the essential features of the proofs found in Books I to IV". There is no mention of arcs or circumference magnitudes. III.1, III.2 and III.10 are the only Book III propositions discussed. |
| Mao et al., "Does the Proof Prove It That Way? Faithful Formalization of Elements Proofs" (Pistis), arXiv:2608.15432, <https://arxiv.org/abs/2608.15432> | prior art | PDF read (App. H). |
| Beeson, Narboux, Wiedijk, "Proof-checking Euclid", arXiv:1710.00787, <https://arxiv.org/abs/1710.00787> | prior art | PDF searched. It covers Book I only, with no arcs. |
| Beeson, "A constructive version of Tarski's geometry", arXiv:1407.4399, <https://arxiv.org/abs/1407.4399> | prior art | PDF read (§14.2 on Book III, and the closing remark on arcs). |
| Beeson, "Constructive Geometry" (Proc. 10th Asian Logic Colloquium, 2009), <https://www.michaelbeeson.com/research/papers/ConstructiveGeometry.pdf> | prior art | PDF read (its definition of `Arc`). |
| GeoCoq, <https://github.com/GeoCoq/GeoCoq> (commit 87e8f9c, 2026-10-18) | prior art | Cloned and searched with `grep`. |
| M. A. Amer, "Foundations of Trigonometry", arXiv:1610.07867, <https://arxiv.org/abs/1610.07867> | a remark on the gap in III.26 | PDF read (§II.4). |

**Not verified.** These were searched for but not opened, so nothing here relies on them:
- Hartshorne, *Geometry: Euclid and Beyond*, and how he treats arcs;
- Mumma's Eu, and Miller's FG system (as far as I know both cover Book I only);
- Northrop's work;
- any Isabelle or Mizar formalization of Book III.

LeanEuclid (the local clone) has no arcs and covers Book I only. That claim comes from the task brief and was not re-checked here.

---

## 1. Inventory: where Euclid uses arcs

Euclid's word is περιφέρεια, "circumference". It means the whole circle line, or any part of it. Uses fall into three kinds:
- **M (magnitude):** arcs are compared, added, subtracted, bisected or multiplied. This needs a new sort.
- **P (positional):** "the circumference BCD" only says *where* something is: which side of a chord, or which segment. E already expresses this with `same_side` relative to the chord's line.
- **X (out of scope):** horn or mixed angles, the angle between a line and a circumference.

### 1.1 Magnitude uses (kind M)

| Prop. | What is used | Operations on arcs | Cites | How Euclid argues |
|---|---|---|---|---|
| **Def. III.1** | equal circles: equal diameters or radii | (prerequisite) | | A definition. |
| **Def. III.9** | an angle *stands on* the circumference its sides cut off | (naming) | | A definition. |
| **Def. III.11** | similar segments of circles "admit equal angles" | (naming) | | A definition, in terms of angles, not arcs. |
| III.23 | two similar, *unequal* segments on one chord, on one side, are impossible | none: "unequal" means "not coinciding" (Simson's rewording; Heath, note on III.23) | Def. III.11, I.16 | The angle in the outer segment equals the angle in the inner one, against I.16 (exterior angle). In E this needs no arcs. |
| **III.24** | similar segments on equal chords are *equal* | equality, by coincidence | III.23, III.10, C.N. 4 | **Superposition:** "if the segment AEB be applied to CFD … A on C … AB on CD … B will also coincide with D … the segment AEB will also coincide with CFD". If it didn't, it would fall inside or outside (III.23) or cross (III.10). Heath: the inside/outside cases are a "tacit reference" to III.23. Joyce: "uses the method of superposition which was also used for I.4 and I.8". |
| III.25 (remark) | "the segment ABC is less than a semicircle, because the centre E happens to be outside it" | order against a semicircle | | Read off the diagram. |
| **III.26** | in equal circles, equal angles (at the centres or at the circumferences) stand on equal circumferences | equality, subtraction from the whole | I.4, Def. III.11, III.24, III.20 implicitly | I.4 gives equal chords BC = EF. The segments BAC and EDF are similar (Def. III.11) on equal chords, so equal (III.24). "But the whole circle ABC is also equal to the whole circle DEF; therefore the circumference BKC which remains is equal to the circumference ELF". So: **whole circumference minus the arc of the segment** (C.N. 3). |
| **III.27** | converse: equal circumferences take equal angles | order (whole greater than part), equality | I.23, III.26, III.20 | If ∠BGC > ∠EHF, make ∠BGK = ∠EHF (I.23). Then arc BK = arc EF = arc BC (III.26), "the less to the greater: which is impossible" (C.N. 5). Angles at the circumference are halves (III.20). |
| **III.28** | in equal circles equal chords cut off equal circumferences, greater to greater and less to less | equality, subtraction from the whole | III.1, I.8, III.26 | Equal central angles by I.8, so equal minor arcs by III.26. The major arcs are the remainders of the whole. |
| **III.29** | equal circumferences are subtended by equal chords | equality | III.1, III.27, I.4 | Equal central angles by III.27, then I.4. |
| **III.30** | to bisect a given circumference | bisection, order against a semicircle | I.10, I.11, I.4, III.28 | Bisect the chord AB at C and raise the perpendicular CD. Then AD = DB (I.4), so by III.28, and "each of the circumferences AD, DB is less than a semicircle", arc AD = arc DB. |
| **IV.11** | regular pentagon in a circle | equality, **addition**, arcs greater than a semicircle | IV.10, IV.2, I.9, **III.26, III.29, III.27** | The five angles are equal, so the five arcs AB … EA are equal (III.26), so the five chords are equal (III.29). Equal angles: "the circumference AB is equal to DE; let BCD be added to each; therefore the whole circumference ABCD is equal to the whole circumference EDCB". Then ∠AED and ∠BAE stand on them, so they are equal (III.27). **ABCD is three-fifths of the circle, a major arc.** |
| **IV.12** | regular pentagon about a circle | equality | III.27 | "since the circumference BC equals CD, the angle BFC also equals the angle CFD" (angles at the centre). |
| **IV.15** | regular hexagon | equality, addition, major arcs | I.5, I.32, I.13, I.15, **III.26, III.29, III.27** | Same pattern as IV.11. The whole FABCD equals the whole EDCBA (major arcs), so ∠AFE = ∠DEF. |
| **IV.16** | regular fifteen-gon | **fractions of the whole, subtraction, bisection** | IV.2, IV.11, **III.30**, IV.1 | AC is the side of the inscribed triangle, so a third of the circle; AB is the side of the pentagon, so a fifth. "Of the equal segments of which there are fifteen … five in ABC … three in AB … in the remainder BC there will be two". Bisect BC at E (III.30); "BE, EC is each a fifteenth"; then fit equal chords round the circle (IV.1). Formally: 3·AC = whole, 5·AB = whole, AC = AB + BC, BC = 2·BE, therefore 15·BE = whole. |
| **VI.33** | angles in equal circles are as the circumferences they stand on | **ratio** (Def. V.5), **multiples** | III.27, V Def. 5, V.15, III.20 | Takes "any number of consecutive circumferences CK, KL equal to BC" and equimultiples of the angles. If the multiple arc BL equals, exceeds or falls short of EN, so does the angle BGL relative to EHN (III.27). |
| XII.16 | between two concentric circles, inscribe a polygon in the greater that does not touch the lesser | bisection repeated until **less than a given arc** | X.1, III.30 | "bisecting the circumference BAD, bisecting the half of it, and doing this repeatedly, we shall leave a circumference less than AD": **the Archimedean property for arcs.** |
| XII.17 | polyhedron inscribed in a sphere | equality in equal semicircles | III.27 (cited), I.26 | |
| XIII.8–10 | pentagon and decagon lemmas | multiples ("five times", "quadruple", "double"), subtraction, ratio | VI.33, III.26, III.28 | XIII.9: "the circumference ACB is five times BC … AC is quadruple CB", so by VI.33 the angle AEC is quadruple CEB. |
| XIII.11, XIII.12 | the side of a pentagon or triangle as a fraction of the circumference | fractions, subtraction | | XIII.12: "the circumference BEC is a third part of the circumference … BE is a sixth part". |

Joyce's guide to VI.33 says: "In the Elements Euclid restricted his study of lengths of arcs to circles of the same radius. He did not compare arcs of different sized circles."

**Count.**
- **Book III:** 6 propositions use arcs as magnitudes: III.24, 26, 27, 28, 29, 30. III.24 states equality of segments, and III.26 turns that into equality of circumferences. III.25 adds a one-line order remark.
- **Book IV:** 4 propositions: IV.11, 12, 15, 16.
- **Book VI:** VI.33 only.
- **Books XII–XIII:** XII.16 and XII.17; XIII.8, 9, 10, 11, 12. Arc bisection is also used as a construction (III.30) in XII.2, 10, 11, 12 and XIII.16.

So **10 propositions in Books III–IV** use arcs as magnitudes, or 11 counting III.25's remark.

### 1.2 Positional uses only (kind P), already expressible in E

| Where | Text | Rendering in E |
|---|---|---|
| III.20 | angles at the centre and at the circumference "have the same circumference BC as base" | the vertex at the circumference is on the side of line BC opposite the arc |
| III.21, III.22 | "angles in the same segment BAED", "segment BADC" | `same_side` relative to the chord line |
| III.8 | "concave / convex circumference" | betweenness along the secant |
| III.32 | "take a point C at random on the circumference BD" | a point on α, on a given side of BD |
| III.2, 13, 16, 36, 37; IV.4, 13 | "on the circumference" meaning on the circle | `on_circle` |

### 1.3 Out of scope (kind X)

The following clauses stay excluded, as in HANDOFF §4.7 and §7:
- III.16's horn angle ("the angle of the semicircle … greater than any acute rectilinear angle");
- the last clause of III.31 (the angles of the greater and lesser segments);
- Definition III.7.

Pistis also drops III.31 entirely for this reason.

### 1.4 Heath's caveats about the limits of Euclid's own proofs

All four are verified in Heath vol. 2, and each matters for faithfulness.

1. **III.20 and III.21 cover only segments greater than a semicircle.** Heath (note on III.20–21): Euclid's III.20 "takes no account of the case where the segment is less than a semicircle", because the "angle at the centre" would then exceed two right angles. "Under the restriction … Euclid's proof of this proposition [III.21] only applies to the case of a segment greater than a semicircle." Heron, and later Simson, supply the missing case.
2. **III.26 and III.27** carry the same restriction. On III.26, Heath (note on III.26): "if Euclid's proof is to cover all cases, it requires us to take cognisance of 'angles at the centre' which are equal to or greater than two right angles. Otherwise we must deal separately with the cases where the angle at the circumference is equal to or greater than a right angle." The obtuse case reduces to the acute one through III.22. On III.27: "the remarks about the method of treating the different cases apply here also." **IV.11 and IV.15 apply III.27 to major arcs** (three fifths and two thirds of the circle), which is exactly the uncovered case.
3. **III.28:** the case where the chord is a diameter is "scarcely worth giving".
4. **VI.33:** the equimultiples of an arc can go past the whole circle, and those of an angle past two (even four) right angles. Heath (note on VI.33) quotes De Morgan's "the angle breaks prison". His own view: "Euclid deliberately took no cognisance of the case in which the multiples of the angles in question would be greater than two right angles."

Amer (arXiv:1610.07867, §II.4) notes a related gap. III.24 really proves that the *segments* (regions) are equal, and III.26 then passes to the *circumferences*. Euclid's step "the whole circle equals the whole circle, therefore the remaining circumference …" mixes the two readings. Under superposition the gap disappears: coinciding segments have coinciding arcs. That is why we read III.24's "equal" as equality of the arcs (§6.2).

---

## 2. Prior art

| Work | Arcs? | Notes |
|---|---|---|
| **Avigad–Dean–Mumma, System E** (2009) [arXiv](https://arxiv.org/abs/0810.4315) | No | Claims Books I–IV. Their language has no arc sort and no circle superposition. |
| **LeanEuclid** (Murphy et al. 2024) | No | Book I only. |
| **Pistis** (Mao et al., Aug 2026) [arXiv:2608.15432](https://arxiv.org/abs/2608.15432) | Identified the gap, did not fill it | Lean, on top of LeanEuclid's System E, Books I–III. App. H: "We complete 30 of the 37 propositions of Book III. The remaining 7 (Props. 24, 26–31) each require extending … System E with a new primitive: an arc-length (circumference) measure for Props. 26–30, a circle-superposition rule for Prop. 24, and a horn angle for Prop. 31 … adding such primitives was decided to be out of scope." This independently confirms our diagnosis: one magnitude, one superposition rule, and horn angles kept out. It also confirms III.25 can be done without arcs. |
| **Beeson–Narboux–Wiedijk**, "Proof-checking Euclid" (2019) [arXiv:1710.00787](https://arxiv.org/abs/1710.00787) | No | Book I (235 theorems), Coq and HOL Light. GeoCoq's `Elements/OriginalProofs` contains Book I only (verified: `proposition_01.v` … `proposition_48A.v`). |
| **Beeson**, "Constructive Geometry" (2009) [PDF](https://www.michaelbeeson.com/research/papers/ConstructiveGeometry.pdf) | As **point sets** only | He lists Euclid's data types as "Point, Line, Circle, Segment, and Arc". He defines `on(P, Arc(A,C,Q))` as: P on Circle(C,A), with AC = CQ, and the intersection of lines AQ and CP lying on segment AQ. That is a closed *minor* arc with centre C, with no measure, used nowhere. |
| **Beeson**, "A constructive version of Tarski's geometry" (2015) [arXiv:1407.4399](https://arxiv.org/abs/1407.4399) | No | §14.2, "Euclid Book III in Tarski geometry", proves III.18, III.31 and the last two propositions of Book III; nothing on III.24–30. His last section says the points-only theory has "conservative extensions with variables for angles, segments, and arcs". |
| **GeoCoq** [GitHub](https://github.com/GeoCoq/GeoCoq) | No | `Main/Elements_statements/Book_3.v` states only III.2, 3, 4, 5, 6, 9, 11–12 and 18. `Main/Annexes/inscribed_angle.v` proves inscribed-angle facts (III.20–22 and III.31 in modern form, with angles as triples, `CongA`, `SumA`), with no arcs. `grep` finds no arc notion anywhere. Its angle sums are bounded ("SAMS": sum at most straight), so there is no ready-made group of angles past two right angles. |
| **Amer**, "Foundations of Trigonometry" [arXiv:1610.07867](https://arxiv.org/abs/1610.07867) | Discussion | Points out the segment/arc shift in III.26. Proposes III.26′ (equal sectors) and VI.33′. Defines arc length as the supremum of inscribed polylines, which is analytic and unusable here. |
| Hartshorne; Mumma (Eu); Miller (FG); Isabelle and Mizar | **Not verified** | Not opened. No Book III arc treatment turned up in searches. |

**Conclusion:** no existing formal system has arcs as magnitudes with Euclid's proofs of III.24–30. The design below is new and needs its own consistency argument.

---

## 3. Subtleties any design must handle

1. **Naming.** Euclid names an arc by two points (AB, meaning the obvious one, usually minor) or three (BKC, "through K"), and sometimes more (ABCD). Two points do not determine an arc; a chord plus a side does. Proposal: `arc α b c p`, where p is any point off the line bc, chosen on the side of the wanted arc. Euclid's "circumference BKC" is `arc α b c k` with k on α, and his "circumference AB" (minor) is `arc α a b p` for any p on the side away from the centre. Allowing p off α avoids having to construct a point on the arc just to name it.
2. **Major and minor arcs, semicircles.** Arcs larger than a semicircle are essential: III.28 ("the greater to the greater"), IV.11 (ABCD), IV.15, and the IV.16 remainders. Any reduction of arcs to `Angle`, whose values in E are at most two right angles, has to treat them specially.
3. **"Less than a semicircle".** III.25 and III.30 use it. A semicircle is the arc on a diameter. The fact that a segment is less than a semicircle exactly when the centre lies outside it (III.25) should be a *theorem*. It follows from the sum and positivity rules (§6.4).
4. **Equal circles versus the same circle.** III.26–29 are stated for *equal circles* (Def. III.1: equal radii). Heath: "The propositions III. 26–29 are of course equally true if the same circle is taken instead of two equal circles."
   - **Name clash:** `SystemE_Core.v`'s field `equal_circles` is not Def. III.1. It is E's diagram-segment rule 2: same centre and equal radius imply the same circle. Def. III.1 needs its own definition, `eq_circles` in the draft, with no new axiom.
   - E has no axiom saying every circle has a centre. Euclid gets centres by III.1, which E proves as ∃a. is_centre(a, γ) (Avigad et al. §4.2). III.26–29 cite III.1 ("take the centres K and L"), so they need III.1 first.
5. **"The whole circle equals the whole circle."** Euclid uses this in III.26 and III.28 as if it were evident. Making the circumference a primitive arc, `circumference α`, lets that step be stated. That equal circles have equal circumferences should be a *lemma*, not an axiom (§6.4).
6. **Comparing arcs of unequal circles.** With a single `Arc` type, the formula "arc of a small circle = arc of a big circle" can be written, although Euclid never compares such arcs. The axioms must leave it undecided. They do (§7).
7. **What "equal segments" means in III.24.** Heath: "equal" there means "coincide". E's `Area` covers only rectilinear figures, so the curvilinear area of a segment cannot be stated. We read III.24's conclusion as equality of the arcs, and record that as an interpretive choice (§6.2).
8. **VI.33's multiples** go past the circle (§1.4 item 4). In our system `mmul n x` always exists as an abstract magnitude, so the statement makes sense. Euclid's *construction* of the multiple arc does not, and the proof needs a supplement (§9).
9. **The Archimedean property for arcs** is used in XII.16 (through X.1). It must hold for `Arc` once Book V adds Archimedes.

---

## 4. Design options

### (a) `Arc` as a new magnitude type, with transfer rules and a superposition rule (recommended)

- **New primitives:**
  - the sort `Arc`, with `Magnitude Arc`;
  - `arc : Circle → Point → Point → Point → Arc`;
  - `circumference : Circle → Arc`.
- **New axioms:** two diagram–arc transfer rules (side-invariance, and splitting at a point); two metric-style rules (complement, positivity); symmetry; and one superposition rule. Its two variants differ only in that rule:
  - **(a1) congruence form:** if the triangles abe and a′b′e′, inscribed in α and β, have their three sides equal, then arc(α,a,b,e) = arc(β,a′,b′,e′).
  - **(a2) copying form,** shaped like E's §3.7 rule: a circle carrying a chord and an arc can be applied to a given ray on a given side, and the copy has an equal arc. Euclid's III.23/III.10 argument then shows the copy *is* the target circle.

  With E's triangle superposition and "three points determine a circle", (a1) and (a2) are equivalent. (a1) is shorter and easier to check against a model. (a2) mirrors III.24's wording more literally.
- **Theorems:** III.23 (no arcs needed), III.24 (Euclid's proof: superposition, then III.23/III.10, then C.N. 4), III.26–30, IV.11, 12, 15, 16, and with a supplement VI.33. Only the transfer facts (what Euclid reads off the diagram) and C.N. 4 for segments are axioms. That is exactly the split E already uses for segments and angles.
- **Faithfulness cost:** small. The one new superposition rule replaces Euclid's appeal to "coinciding" in III.24, just as E's §3.7 rule replaces it in I.4 and I.8.
- **Automation:** `Arc` is just another `Magnitude` instance, and `mag_linear` is generic, so it applies unchanged. That is verified: the draft proves the III.26 remainder step and the IV.16 arithmetic (15·BE = whole) by `mag_linear` alone. The diagram side needs the new transfer rules registered with `euclid_finish`. The forward direction suffices (see the note on the converse in §6.1).
- **Consistency:** an easy analytic model (§7). A Tarski/GeoCoq model is not available off the shelf.

### (b) Arcs reduced to angles at the centre

- **Idea:** define "arc bc equals arc ef" as "∠bgc = ∠ehf, with g and h the centres", and handle major arcs by complements ("4R − θ", as Heron does) or by pairs (side, angle).
- **Primitives:** none, only definitions. No consistency risk.
- **Problems:**
  - **III.26 and III.27 at the centre become definitions.** That is exactly the kind of shortcut the brief forbids.
  - Major arcs cannot be an `Angle` value at all: the geometric angles in E are at most 2R. One would need a second type of "generalized angles" (Heron's sums of angles) with its own addition, which is a new magnitude type anyway.
  - "The whole circle" would be "four right angles", which is not Euclid's statement.
  - Arc addition in IV.11 and IV.15 becomes angle addition at the centre, past 2R for major arcs, so it is not provable with E's `sum_angles` rules, which work only within a straight angle.
  - The definition ignores the radius, so arcs of unequal circles become comparable, which Euclid never does.
  - VI.33 becomes partly trivial.
- **Automation:** `mag_linear` on `Angle` would work only for minor arcs.
- **Verdict:** rejected. It makes Euclid's theorems true by definition and cannot handle the major arcs IV.11 and IV.15 need.

### (c) Arcs reduced to chords plus a side

- **Idea:** define arc(α,b,c,p) ≡ arc(β,e,f,q) as "bc = ef, α and β equal circles, and the centre on the same side relative to p and q".
- **Problems:**
  - **III.28 and III.29 become definitional**, the shortcut the brief names explicitly.
  - Worse, arcs cannot be *added* this way: the chord of a sum is not a function of the chords under `+` on `Segment`. So IV.11 ("add BCD to each"), IV.16 (thirds, fifths, fifteenths), VI.33 (multiples) and XII.16 (Archimedes) would each need a separate "sum relation" defined through constructions. That rebuilds option (a) as a setoid, without `mag_linear`.
- **Consistency:** free.
- **Verdict:** rejected.

### (d) One arc type per circle (`Arc : Circle → Type`)

- **Idea:** make comparisons of arcs of different circles ill-typed.
- **Problem:** Euclid *does* compare arcs of different but *equal* circles (III.26–29, VI.33). Those comparisons would then need an explicit transport, `ArcOf α → ArcOf β` when `eq_circles α β`, plus axioms that it is additive and order-preserving. The result is heavier than (a), and type classes are awkward over a dependent family.
- **Gain:** only syntactic hygiene, because (a)'s axioms already leave cross-radius comparisons undetermined (§7).
- **Verdict:** not worth it. A lint rule ("compare arcs only with an `eq_circles` hypothesis in scope") gets most of the benefit.

### (e) Taking III.26–29 as axioms

This is the minimal-effort route, and it is not acceptable: four of Euclid's proved propositions would become axioms. It is listed only to make the comparison explicit.

### Comparison

| | (a) Arc magnitude + superposition | (b) central angles | (c) chords + side | (d) per-circle types | (e) axiomatize III.26–29 |
|---|---|---|---|---|---|
| New sorts | `Arc` | none (or a generalized-angle sort) | none | `ArcOf α` | `Arc` |
| New axioms | 6 (1 superposition, 2 transfer, 3 metric) | 0 | 0 | 6 + transport rules | 4+ |
| III.24 proved as Euclid does | yes | no (unstatable) | no | yes | no |
| III.26–29 proved as Euclid does | yes (with Heath's supplements) | III.26 and III.27 definitional | III.28 and III.29 definitional | yes | no |
| Major arcs (IV.11, IV.15) | yes | needs angles past 2R | yes | yes | yes |
| Arc sums, fractions (IV.16, VI.33, XIII) | `+`, `mmul` | no | no (sum relation needed) | yes | yes |
| `mag_linear` | unchanged | minor arcs only | n/a | per circle | unchanged |
| Consistency work | analytic model (easy); Tarski (hard) | none | none | model | model |
| Faithfulness | high | low | low | high | low |

---

## 5. Not needed

- **A `semicircle` primitive:** semicircles are arcs on a diameter.
- **A converse "if the arcs add up, the point lies on the arc" rule:** the naive converse of A5 is **false** (§6.1).
- **An "equal circles have equal circumferences" axiom:** it is provable (§6.4).
- **Arcs in `Area`:** curvilinear areas (sectors, Def. III.10; the areas of segments in III.24) are not needed for Books III–IV in our reading.

---

## 6. Recommendation: option (a1)

### 6.1 Axioms

These are stated as in `src/Arcs.v` (originally in the now-deleted `drafts/arcs_sketch.v`). `chord α b c L` abbreviates `on_circle b α ∧ on_circle c α ∧ b ≠ c ∧ on_line b L ∧ on_line c L`.

```coq
Class EArcSig `{ESignature} := {
  Arc : Type;
  arc_magnitude :: Magnitude Arc;
  arc : Circle -> Point -> Point -> Point -> Arc;   (* arc α b c p *)
  circumference : Circle -> Arc
}.

Class EArcs `{EArcSig} := {
  (* A1 symmetry (cf. metric 3) *)
  arc_symm : forall α b c p, arc α b c p = arc α c b p;

  (* A2 only the side matters (transfer; cf. diagram-angle 4) *)
  arc_same_side : forall α b c p q L,
    chord α b c L -> same_side p q L -> arc α b c p = arc α b c q;

  (* A3 the two circumferences on a chord make up the circle (metric) *)
  arc_complement : forall α b c p q L,
    chord α b c L -> opposite_sides p q L ->
    arc α b c p + arc α b c q = circumference α;

  (* A4 positivity (metric; cf. metric 1) *)
  arc_pos : forall α b c p L,
    chord α b c L -> ~ on_line p L -> 0m < arc α b c p;

  (* A5 a point on the arc splits it (transfer; cf. diagram-segment 1,
        diagram-angle 2).  q marks the part be away from c, r the part
        ec away from b. *)
  arc_sum : forall α b c e p q r L M N,
    chord α b c L -> chord α b e M -> chord α e c N ->
    same_side e p L -> opposite_sides q c M -> opposite_sides r b N ->
    arc α b c p = arc α b e q + arc α e c r;

  (* A6 superposition of segments of circles (C.N. 4, as in III.24) *)
  arc_superposition : forall α β a b e a' b' e',
    on_circle a α -> on_circle b α -> on_circle e α ->
    on_circle a' β -> on_circle b' β -> on_circle e' β ->
    a <> b -> b <> e -> e <> a ->
    length a b = length a' b' -> length b e = length b' e' ->
    length e a = length e' a' ->
    arc α a b e = arc β a' b' e'
}.
```

**In E's prose style:**
- A2: if bc is a chord of α on L and p, q are on the same side of L, then the circumference bc toward p equals the circumference bc toward q.
- A3: the two circumferences on a chord together make up the whole circumference.
- A4: every circumference cut off by a chord is greater than zero.
- A5: if e lies on α on p's side of bc, then the circumference bc is the sum of be and ec.
- A6: segments of circles on congruent inscribed triangles coincide when applied to each other, so they cut off equal circumferences.

**Design notes.**
- **A6 needs no "equal circles" hypothesis.** Congruent inscribed triangles force equal circumradii, so A6 is sound across circles, and the same-circle case is β = α. A6 is *not* III.24: III.24's hypotheses give equal angles in the segments, not congruent triangles. Getting from one to the other is Euclid's III.23/III.10 argument (§6.2).
- **The converse of A5 is false as a naive statement.** If bc is a diameter, the sum on the right equals the semicircle whichever side e is on. So no `_onlyif` half is added. Where a converse is needed, assume it holds for non-diameter chords and derive it as a lemma from A2–A5 and trichotomy. This still needs checking (§9).
- **Unconstrained terms:** `arc α b c p` for degenerate arguments (b = c, p on the line bc, b off α) is constrained by nothing except A1. This mirrors E's `angle` on degenerate triples. A1 holds in the model unconditionally.
- **Definitions, adding no axioms:**
  - `eq_circles` (Def. III.1);
  - `stands_on` (Def. III.9: the vertex is on the opposite side of the chord line from the arc);
  - `similar_segments α a b e β c d f := angle a e b = angle c f d` (Def. III.11), with the usual distinctness hypotheses. III.21 shows the definition does not depend on the chosen e and f.
  - `semicircle α`: any `arc α b c p` whose chord passes through the centre (well defined by §6.4).
- **Archimedes:** when Book V adds the Archimedean axiom, state it so that it covers `Arc` too, because XII.16 uses it. Whether it can be *derived* for arcs from Archimedes for `Angle` is open (§9).

### 6.2 Status of the propositions under (a1)

| Prop. | Status | Proof outline (Euclid's, plus any supplement) |
|---|---|---|
| III.20, III.21 | theorem, no arcs | Euclid's proof covers the segment greater than a semicircle. **Supplement (Heath, Simson):** the case of a segment at most a semicircle. |
| III.22 | theorem, no arcs | Euclid. |
| III.23 | theorem, no arcs | Restated (after Simson) as: circles α ≠ β through a and b, with points e ∈ α and f ∈ β on the same side, cannot have ∠aeb = ∠afb. The proof is Euclid's (I.16), with III.10 to place one segment inside the other, as Simson notes. |
| **III.24** | **theorem** | Euclid: apply segment AEB to CFD. E's §3.7 superposition copies the triangle aeb onto cd on f's side, giving e′. If e′ were not on β, the III.23 argument (I.16 with III.21), or III.10 in the crossing case, gives a contradiction. So the copy coincides, and A6 with A2 gives equal arcs (C.N. 4). Conclusion read as **equal arcs** (§3 item 7). |
| III.25 | theorem | No arcs, except the closing remark, which is derivable (§6.4). |
| **III.26** | **theorem** | Euclid: I.4, so BC = EF; Def. III.11 and III.24 give equal arcs of the segments; then "whole minus segment" by A3, the lemma on equal circumferences, and cancellation (`remaining_circumference` in the draft, by `mag_linear`). Euclid's proof covers angles at the centre and acute angles at the circumference (Euclid uses III.20 implicitly). **Supplement (Heath):** right and obtuse angles at the circumference, the obtuse ones through III.22. |
| **III.27** | **theorem** | Euclid: I.23, III.26, then "less equals greater" through A5 and A4 (`arc_part_lt` in the draft). The circumference case through III.20 covers only arcs up to a semicircle. **Supplement:** for major arcs, pass to the complementary minor arcs (A3, cancellation), then use III.22. IV.11 and IV.15 need this case. |
| **III.28** | **theorem** | Euclid: III.1, I.8, III.26, remainder by A3. **Supplement (Heath):** the chord is a diameter. "Greater to greater" means matching each arc to the one on the same side relative to the centre. |
| **III.29** | **theorem** | Euclid: III.1, III.27, I.4. Major arcs through the complement. |
| **III.30** | **theorem** | Euclid: I.10, I.11, I.4, III.28. "Each of AD and DB is less than a semicircle" becomes a diagram lemma: the centre is on line CD, on B's side of AD (§6.4). |
| **IV.11** | **theorem** | Euclid: III.26 (acute 36° angles), III.29, arc addition (A5 twice: "add BCD to each"), III.27 for the major arcs ABCD and EDCB (with the supplement). |
| **IV.12** | **theorem** | III.27 at the centre (minor arcs). |
| **IV.15** | **theorem** | As IV.11. |
| **IV.16** | **theorem** | IV.2, IV.11, A5 and A3 (the triangle side cuts off a third, the pentagon side a fifth), arithmetic by `mag_linear` (`fifteenth` in the draft), III.30. Then fit chords (IV.1) with III.28 and III.27. The fifteenth chord closes the figure because the arc left after 14 steps is whole − 14·BE = BE. Euclid elides this last part. |
| VI.33 | theorem with a supplement | Proportion by Def. V.5 on `Arc` and `Angle`. Euclid's multiple arcs may wrap past the whole circle (Heath). **Supplement:** to compare m·x with n·y, halve both k times, with 2^k > m and 2^k > n (I.9 for angles, III.30 for arcs, both commuting with III.26/27), so every multiple stays within one circle. That needs no Archimedes. |

### 6.3 Gaps to annotate (`(* euclid_gap *)`, as Pistis does)

- the III.20/21 small-segment case;
- the III.26/27 right and obtuse angles at the circumference, and major arcs;
- the III.28 diameter case;
- the VI.33 multiples past the circle;
- IV.16's closing of the fifteen-gon.

All are Heath-documented except IV.16's closure, which is my reading of the text.

### 6.4 Lemmas to prove early (expected derivable, not yet proved)

1. **Semicircles are equal.** Let be be a diameter, c ∈ α off it, and x the antipode of c. Then ec = bx and cb = xe (I.4 with vertical angles at the centre), so A6 on the triangles (b,e,c) and (e,b,x), with A1, gives arc(α,b,e,c) = arc(α,b,e,x). Hence circumference α = 2·semicircle.
2. **Equal circles have equal circumferences.** Copy an inscribed right triangle on a diameter from α to β using the central angle (I.23, I.4, I.13), then apply A6 and lemma 1. This turns Euclid's "the whole circle equals the whole circle" into a theorem.
3. **Minor exactly when the centre is opposite (III.25's remark).** If the centre o is on the side of bc away from p, the semicircle from b to its antipode on p's side contains c. So arc(b,c,p) < semicircle by A5 and A4.
4. **III.1:** existence of the centre, already a theorem in E (Avigad et al. §4.2).

---

## 7. Consistency

### 7.1 Analytic model (recommended; quarantined file)

Take the planned analytic model of E: points in F² for a Euclidean ordered field F, or Coq's `R` for a first version. Extend it as follows:
- **`Arc`** is the same magnitude carrier as `Angle`. In an `R` model that is the nonnegative reals.
- **`arc α b c p`** = θ if the centre o and p are strictly on opposite sides of bc; π if o is on the line bc; 2π − θ if o is on p's side. Here θ = ∠boc ∈ (0, π) is the central angle. Degenerate inputs map to 0.
- **`circumference α`** = 2π.

Checking each axiom:
- A1 and A2 hold by construction.
- A3: θ + (2π − θ) = 2π, and π + π in the diameter case.
- A4 holds because b ≠ c.
- A5 is additivity of central angles (the one real lemma: an atan2 or rotation argument).
- A6 holds because congruent triangles have equal circumradius, so equal chords give equal θ. The angle at e determines which side of the chord the centre lies on.

Over a general Euclidean field F, angle and arc measures are not elements of F. Both `Angle` and `Arc` then need an ordered abelian group of "rotation amounts with winding" (pairs (n, u) with n ∈ ℤ and u on the unit circle over F, ordered lexicographically by the turning order). The planned model already needs that group for `Angle`, since E's `Angle` must be the nonnegative part of an ordered group containing [0, 2R]. **Arcs add no new model-building problem beyond what `Angle` already needs.**

### 7.2 Independence of comparisons across radii (from the same construction)

A second model sets arc = r·θ (arc *length*), with circumference 2πr. It also satisfies A1–A6: A6 needs equal r, and congruent inscribed triangles have it. In the first model all circumferences are equal; in the second they are not. So **the axioms prove nothing about comparing arcs of unequal circles**, which matches Euclid (Joyce: "He did not compare arcs of different sized circles"). Formal proofs should still carry an `eq_circles` hypothesis whenever they compare arcs of two circles.

### 7.3 Synthetic model (Tarski/GeoCoq)

This is not available off the shelf: GeoCoq has no arcs, and its angle sums stop at a straight angle (`SAMS`). One could interpret `Arc` as congruence classes of "generalized angles at the centre" (a winding number plus an angle), built from `CongA` and `SumA`. That is the same construction the `Angle` magnitude of E needs in a Tarski model, so the main obstacle remains area, as HANDOFF §6 says. Arcs do not make the synthetic route harder in kind.

### 7.4 Smoke test

Per HANDOFF §6, run the derive-`False` smoke test on `SystemE` + `EArcs` when the class is added. Especially check A5's hypotheses: a wrong `same_side` or `opposite_sides` would be unsound in the diameter case.

---

## 8. Draft file (superseded by `src/Arcs.v`)

**2026-12-14:** the draft was turned into `src/Arcs.v` and deleted. The integration decision below went the second way: a separate bundle class `SystemEArcs`, so a Book III file starts with `` Context `{SystemE} `{!SystemEArcs} ``. `remaining_circumference`, `arc_part_lt` and `fifteenth` now live in `tests/ArcsTests.v`; move the first two to a facts file when Book III needs them. Also added: `similar_segments` (Def. III.11) and `semicircle` (Def. I.18, a relation).

`drafts/arcs_sketch.v` contains:
- the classes `EArcSig` and `EArcs` (A1–A6);
- the definitions `chord`, `eq_circles` and `stands_on`;
- three lemmas:
  - `remaining_circumference`, the last step of III.26/III.28, by `mag_linear`;
  - `arc_part_lt`, the key step of III.27, from A5, A4 and `mag_linear`;
  - `fifteenth`, IV.16's arithmetic 3·AC = C, 5·AB = C, AC = AB + BC, BC = 2·BE ⊢ 15·BE = C, by `mag_linear`.

**It compiles** with
`eval $(opam env --switch=rocq-euclid --set-switch); coqc -Q src SystemE drafts/arcs_sketch.v`
on Coq 8.20.1 (exit 0). `Print Assumptions` on the lemmas reports *Closed under the global context*. Build products were removed afterwards, and the file is not in `_CoqProject`. In the file, `Context `{SystemE} `{!EArcSig} `{!EArcs}` binds the arc classes to the `SystemE` signature, with no second signature.

**Integration decision (not made here):** either add `EArcSig` and `EArcs` to `SystemE_Core.v` and the `SystemE` bundle, or keep them in a separate class (`SystemE_Arcs`) that Book III–IV files add to their `Context`. The second keeps Book I's assumptions unchanged and visible in `Print Assumptions`.

---

## 9. Open questions

1. **Converse of A5.** For a non-diameter chord, does "the arcs add up" imply "the point lies on the arc"? Is it derivable from A2–A5 and trichotomy? Placing constructed points in IV.16 and VI.33 needs some version.
2. **(a1) or (a2).** Is the literal copying rule (a2) preferred for faithfulness to III.24's "applied to"? If so, prove (a1) from it, or the other way round, as a sanity check.
3. **Archimedes for `Arc`** (XII.16): state it per magnitude type when Book V adds it, or derive it from `Angle` through III.26/27 and halving?
4. **VI.33 supplement:** the halving argument (§6.2) should be checked in detail against the Def. V.5 proportion as formalized in Book V.
5. **III.24's conclusion.** Equal arcs only (our reading), or also equal curvilinear areas (Amer's III.26′)? The latter would need an area of segments or sectors, outside E's `Area`.
6. **Diagram automation:** registering A2 and A5 with `euclid_finish` (HANDOFF §5.3), and how much diagram reasoning about which side of a chord a point is on III.27 and IV.16 need.
7. **Supplement for III.20/21:** prove the small-segment case Heron's way (sums of angles that "fill up four right angles") or Simson's way. Both are statable in E; Heron's is closer to Greek practice.
8. **Point-on-arc constructions:** Euclid's "make consecutive circumferences CK, KL equal to BC" (VI.33) is not a primitive. It comes from I.23 at the centre and a line–circle intersection. Confirm no new construction rule is needed.
