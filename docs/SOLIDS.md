# Solid geometry (Books XI–XIII): research note and design proposal

**Date:** 2026-12-13. **Status:** research and design proposal only. Nothing in `src/` or `model/` has changed. A compiled draft of the core of the design is in `drafts/solids_sketch.v` (§8).

**Question.** System E is a theory of one plane. Books XI–XIII need planes in space, lines perpendicular to planes, solids, volumes, cones, cylinders and spheres. How should the Coq System E project extend to space, staying synthetic (HANDOFF §4.1), class-based (§4.3) and covered by a machine-checked model (§6)? No paper covers this.

**Answer in one paragraph.** Use **one space signature in which every plane's System E instance is a definition, not an axiom** (option C, §3). Space gets its own sorts (`SPoint`, `SLine`, `Plane`, `SCircle`). E's relations and the functions `length`, `angle`, `area` are declared once, on space points. For each plane P, `plane_sig P : ESignature` is *defined*: its points are the space points in P, and its `Segment`/`Angle`/`Area` types are literally the shared types. So every Book I–VI theorem, proved once under `Context `{SystemE}`, applies in every plane, and lengths from different planes have the same type by conversion, with no casts. The axioms are:
- E's construction, diagrammatic, metric and transfer rules, required in every plane (4 schema fields);
- **20 new fields**: 12 for space incidence and order (Hilbert's I.3–I.7 in E's style), 2 metric rules that act across planes (superposition into any plane; equal triangles have equal area), and 6 for the volume of a pyramid (`vol a b c d`, modelled on E's triangle area).

E's planar superposition is not assumed. It is **proved** from the space rule (compiled). Spheres are a **definition** (a locus), and "a central plane section of a sphere is a circle" is a **theorem** (compiled). Def XI.10 becomes an axiom about pyramids only, where it is true, and a lemma for prisms and parallelepipeds. With this, Book XI, XII.1–9 and Book XIII can be proved Euclid's way, with a known list of supplements (§5.3). Curved solids (XII.2, XII.10–18) need a second layer: areas of circles and their segments, and volumes of cylinders, cones and their segments, about 16 axioms. The sphere's volume (XII.17–18) is the main open problem, for the model rather than for the axioms (§7).

**Consistency.** Extend the analytic model to R³:
1. Per-plane instances are obtained by **transporting `R2_SystemE` along an orthonormal frame of each plane**, a generic transport lemma, so none of the 77 planar rules is reproved.
2. The 20 space fields are linear algebra; pyramid congruence is the Cayley–Menger determinant, the 3D analogue of the Heron identity the R² model already uses.
3. The curved layer needs closed forms and one trigonometric inequality.
4. The sphere needs genuine measure theory, or an ad hoc formulation.

Marking: **[V]** = verified on the source named (page opened and read); **[I]** = inferred (my reading, not checked against a source or a proof).

---

## 0. Sources and what was verified

| Source | Used for | How |
|---|---|---|
| D. Joyce, *Euclid's Elements*, <https://mathcs.clarku.edu/~djoyce/elements/bookXI/bookXI.html>, `bookXII/bookXII.html`, `bookXIII/bookXIII.html` | every definition and proposition statement of XI–XIII | Index pages downloaded and read in full [V]. |
| Joyce, Book XI proposition pages `bookXI/propXI1.html` … `propXI39.html`, and the definition pages `defXI1.html`, `defXI3.html`, `defXI11.html`, `defXI14.html` | proofs, citations and Joyce's guide notes | All 39 proposition pages downloaded (`curl`). XI.1–31 read in full; for XI.32–39, the guides and citation lists were read [V]. `defXI10.html` and the XI.23 lemma page return 404. |
| Joyce, Book XII and XIII proposition pages (`bookXII/propXIIk.html`, `bookXIII/propXIIIk.html`) | exhaustion, spheres, regular solids | Cached copies of all 36 pages (from the ARCS.md research run). XII.2, XII.10, XII.17, XII.18 and XIII.13 read in full; the rest keyword-searched [V]. |
| D. Hilbert, *The Foundations of Geometry* (Townsend tr., 1902), Project Gutenberg, <https://www.gutenberg.org/files/17384/17384-pdf.pdf> | Hilbert's space axioms I,3–7; Theorem 7 (a plane divides space); cross-plane congruence axioms | PDF downloaded, `pdftotext`, §§2, 4, 6, 22 read [V]. (This edition numbers the connection axioms I,1–7; later editions use I.1–8.) |
| GeoCoq, <https://github.com/GeoCoq/GeoCoq>, commit 87e8f9c (2026-10-18): `theories/Axioms/tarski_axioms.v`, `theories/Axioms/hilbert_axioms.v`, `theories/Main/Meta_theory/Dimension_axioms/upper_dim_3.v`, `theories/Axioms/Definitions.v` | Tarski and Hilbert in 3D; equivalent forms of the upper-dimension axiom | Local clone, files read [V]. |
| IsaGeoCoq, theory `Tarski_Neutral_3D`, <https://devel.isa-afp.org/browser_info/current/AFP/IsaGeoCoq/Tarski_Neutral_3D.html> | Isabelle prior art | Page opened [V] (via a fetch-and-summarise tool, so only its summary was seen). |
| Mao et al., "Does the Proof Prove It That Way?" (Pistis), arXiv:2608.15432, <https://arxiv.org/abs/2608.15432> | does it cover solids? | Local text searched [V]: it covers Books I–III only, with no solids. |
| mathlib `EuclideanGeometry.Sphere`, <https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Euclidean/Sphere/Basic.html> | Lean prior art | Page opened [V] (via a fetch-and-summarise tool): a sphere is centre + radius in any metric space, i.e. analytic and dimension-generic. |
| Avigad, Dean, Mumma (2009), local `avigad.txt` | E's rule groups and soundness scope | Already used by the project; E is planar. |
| Repo: `docs/HANDOFF.md`, `docs/COVERAGE.md` (§1.9, §2, T21–T23), `docs/ARCS.md`, `src/SystemE_Core.v`, `src/Magnitude.v`, `model/README.md` | project context | Read. |

**Searched but not found or not opened.** No System E extension to 3D, and no Lean, Isabelle, Mizar or Coq formalization of Book XI–XIII propositions, turned up in a web search ("formalization Euclid Elements Book XI solid geometry …"). The Mizar FORMALIZED MATHEMATICS articles on Tarski's geometry that the search returned were not opened. Heath vol. 3 (the commentary on XI–XIII) was not available locally; Heath's views below come only via Joyce. [I] for the claim that no prior formalization exists.

---

## 1. Inventory: what Books XI–XIII use

### 1.1 Primitives and relations, by first need

"First" is the first proposition whose proof or statement needs the notion. Status codes are as in COVERAGE.md: **C** covered, **D** definable (no axiom), **N** new axiom/primitive, **T** theorem in the proposed design.

| Notion | Euclid | First needed | Later uses | Proposed status | Src |
|---|---|---|---|---|---|
| Plane; point in plane; line in plane | Def I.7 (no solid postulates) | XI.1 | everywhere | **N**: sort `Plane`, `on_plane`; `line_in` defined (all points of L on P) | V (J:XI.1 guide: "there are no postulates for solid geometry") |
| A line partly in a plane is wholly in it | XI.1 (proof incomprehensible, says Joyce) | XI.1 | XI.2, XI.16 | **N**: axiom S3 (Hilbert I,5) | V |
| Two meeting lines / a triangle lie in a plane | XI.2 | XI.2 | XI.4, XI.6, XI.11 ("point and line in one plane"), XII.17 | **T** from S1 + S3 | V (J:XI.2, J:XI.11 guide) |
| Two planes that meet do so in a line | XI.3 (flawed: ignores meeting in one point) | XI.3 | XI.5, XI.7, XI.13, XI.14, XI.16, XI.18–19 | **N**: axiom S5 (upper dimension, Hilbert I,6) | V (J:XI.3 guide: "no postulate limiting space to three dimensions") |
| Points off a plane ("elevated point") | implicit | XI.11–12 | constant | **N**: axiom S4 (lower dimension, Hilbert I,7) | V (J:XI.2 guide suggests "four noncoplanar points") |
| Sides of a plane | implicit ("on the same side") | XI.13 | XI.17, XI.19 | **D** (`plane_same`/`plane_opp`) + **N** axiom S7 (separation), which Hilbert proves as Theorem 7 | V (Hilbert Thm 7; J:XI.3 guide) |
| Plane geometry inside any plane, including I.4/I.8/I.23/I.26 between **different** planes | silent | XI.4 (triangles FAG, FBH in different planes), XI.20 (J: "the angle BAE is constructed in one plane to equal a given angle DAB in a different plane") | XI throughout, XII.17, XIII.13–17 | per-plane E (definitional) + **N** M1 space superposition, M2 area congruence | V (J:XI.4, J:XI.20 guide) |
| Line at right angles to a plane | Def XI.3 | XI.4 | XI.5–19, XII.17, XIII | **D** (`perp_plane`); existence **T** (XI.11–12) | V |
| Plane at right angles to plane | Def XI.4 | XI.18 | XI.19, XII.17 | **D** (needs the common line from S5) | V (J:Def XI.3–5 guide) |
| Inclination of line / plane; similarly inclined | Def XI.5–7 | rarely | — | **D** as a plane `Angle`; well-definedness (independent of the construction) is a lemma | V (J:Def XI.5 guide: "requires that the angle … is independent of the construction") |
| Parallel planes | Def XI.8 | XI.14 | XI.15–17, XI.24 on | **D** (don't meet) | V |
| Parallel lines in space; skew lines | Def I.23 | XI.6 | XI.7–10, XI.15 | **D**: coplanar and not meeting (trap T23). Skew = not coplanar | V |
| Solid angle | Def XI.11 | XI.20 | XI.21–23, XI.26, XIII.18 remark | **D**: apex + ≥ 3 rays, not coplanar; "equal solid angles" (XI.26) as equal corresponding face angles (trihedral). Never a magnitude | V / I |
| Solid; face | Def XI.1–2 | — | — | not formalized: only specific solids are | V (J:Def XI.1 lists the solids used) |
| Pyramid (tetrahedron), prism, parallelepiped | Def XI.12–13; parallelepiped undefined (XI.24) | XI.24 (parallelepiped), XI.28 (prism), XII.3 (pyramid) | XI.25–39, XII.3–9 | **D**: point tuples with incidence and parallel conditions | V (J:XI.24 guide) |
| Volume as a magnitude | — (XI.25 compares solids by Def V.5) | XI.25 | XI.25–39, XII | **N**: new kind `Vol`; `vol a b c d` for pyramids (axioms V1–V4); prisms and parallelepipeds by fixed decompositions | V (J:XI.25 guide) |
| "Equal and similar solids" | Def XI.10 | XI.25 | XI.28, XI.29, XI.31, XII.3, XII.8 | **N** only for pyramids (V4, six edges); **T** for parallelepipeds and prisms (§4.4) | V (J:XI.25, J:XI.28 guides) |
| Similar solids | Def XI.9 | XI.27 | XI.33, XI.37, XII.8, XII.17 Cor | **D** (similar faces, as for parallelepipeds and pyramids) | V |
| Cone, cylinder; axis, base; similar | Def XI.18–24 (rotation) | XII.10 | XII.10–15 | **N** (curved layer, §4.7): right cones and cylinders by base circle + axis point; volumes axiomatized | V |
| Sphere; centre; diameter | Def XI.14–17 (rotation of a semicircle) | XII.17 | XII.18, XIII.13–18 | **D**: locus `on_sphere x c r := cx = cr` (trap T21) | V (J:Def XI.14 guide: "it is not even shown that any two points on the surface … are equidistant from the center") |
| Plane section of a sphere is a circle | used without proof | XII.17 ("Cut the spheres by any plane through the center. Then the sections are circles") | XIII | **T** for central sections (compiled, `central_section`); for other sections, a theorem by XI.11 + I.47 | V (J:XII.17) |
| A point with a right angle on diameter KL is on the sphere ("the semicircle … carried round … passes through F and G") | rotation argument | XIII.13 | XIII.14–16 | **T**: III.31 converse in the plane KFL, then the locus definition | V (J:XIII.13) |
| Area of circle and circle segment (same kind as `Area`) | — | XII.2 | XII.10–12, XII.16 | **N** (curved layer; COVERAGE row 134) | V (J:XII.2) |
| Volume of cylinder, cone, their "segments"; sphere volume | — | XII.10 (cylinder/cone), XII.18 (sphere) | XII.11–15, XII.18 | **N** (§4.7) | V (J:XII.10, J:XII.18) |
| Exhaustion (X.1) | X.1 | XII.2 | XII.5, XII.10–12, XII.16 | Book V/X plan (Archimedes, differences) applied to `Ar` and `Vol` | V |
| Fourth proportional ("as A to B, so C to **some** area/solid S") | assumed | XII.2 | XII.5, XII.11, XII.12, XII.18 | open: axiom or reformulation (trap T13) | V (J:XII.2, J:XII.5 text) |
| A **sphere** of any given smaller size, concentric ("to some less sphere GHK … Let DEF be about the same center with GHK") | assumed | XII.18 | — | open: needs a continuity axiom for ball volume (§7) | V (J:XII.18) |
| Polyhedron inscribed in a sphere is less than it; polyhedron around a sphere is greater | "for it is enclosed by it" | XII.18 | — | **N** (sphere layer, §4.8) | V (J:XII.18) |
| Five regular solids; "comprehended in a sphere" | Def XI.25–28 | XIII.13 | XIII.13–18 | **D**: vertex configurations; all vertices `on_sphere` | V |
| "Only five" (XIII.18 remark) | XI.21 for n faces | XIII.18 remark | — | **T** with a supplement: XI.21 for convex n-hedral angles (J:XI.21 guide) | V |
| Arcs (XII.16–17, XIII.8–12 via VI.33) | | XII.16 | | ARCS.md | V |

### 1.2 Euclid's implicit assumptions and gaps in Book XI, as Joyce records them [V]

| Prop. | Gap (Joyce's guide) | In the proposed system |
|---|---|---|
| XI.1 | "Not only is the proof … unclear, so is the statement." Describing a circle needs a plane first. | Read as "a line with two points in a plane lies in it" = **axiom S3**. Euclid's proof is not reproduced. |
| XI.2 | "Postulates of some sort are needed to justify the existence of planes." | Theorem from S1 + S3. |
| XI.3 | Shows at most that a line joining two common points lies in both planes; "the possibility that their intersection consists of only one point is ignored"; no 3-dimensionality postulate. | **Axiom S5** (Hilbert I,6 in E form). The proposition itself is then a theorem (S5 + S3). |
| XI.6 | Ignores the case where both lines meet the plane at one point; "that is the statement of proposition XI.13 which, therefore, should precede this one." | Prove XI.13 first (it doesn't use XI.6). |
| XI.7 | "This proof assumes that every line lies in a plane"; the proposition would be trivial if Def I.7 meant what moderns mean. | Trivial under coplanar "parallel" (compiled, `XI_7`). `line_in_some_plane` is an axiom (S6). |
| XI.10 | "careful about in which directions the lines head … supplementary instead". | State with same-direction hypotheses (same side of the joining line). |
| XI.11 | Needs the point and line to be in one plane (XI.2) before I.12 applies. | Explicit S1 step. |
| XI.14 | Proof misses "the case … where the given line meets both given planes at a point common to both planes". | Extra case (one line). |
| XI.20 | Constructs an angle equal to one in a different plane: "the rest of the constructions in Book I also apply when their components lie in different planes. Still, the details should be verified." | **Axiom M1** (space superposition) settles it: copy the triangle, then use planar I.23. |
| XI.21 | Proves only the 3-face case; n faces need "Proclus' first corollary to I.32" (convex polygon angle sum). | Supplement, needed by the XIII.18 remark. |
| XI.22 | Joyce: the proof invokes the sufficiency in I.22, "never shown". | In E, I.22 *is* proved, with circle intersection justified by E's intersection rules, so the gap is closed by Book I. [I] |
| XI.23 | "only covers the case when the circumcenter O … lies within that triangle." | Two extra cases (outside, on the boundary) in the "AB > LO" stage only. |
| XI.24 | Hypothesis should be "three pairs of parallel planes"; conclusion should add "similar". | Use Joyce's corrected statement. |
| XI.25 | "Euclid makes no attempt to show" that the greater base gives the greater solid. | Supplement: find a part equal to the other (V4 + additivity), then C.N. 5. |
| XI.28 | The two prisms are **mirror images**: Def XI.10 is used for improper congruence. The diagonals' coplanarity is also unproved. | V4 is stated with six edges, so mirror images are included. Coplanarity via XI.7. |
| XI.37 | "assumed that two ratios are equal if and only if their triplicate ratios are equal." | Book V supplement (Def V.10 via ex aequali). |
| XI.38 | Not shown that KL and MN lie in one plane, or that SU meets DG. | Supplements (diagrammatic). |

Books XII–XIII, from the pages read [V]:
- XII.2, XII.5, XII.11–12 assume fourth proportionals.
- XII.17 assumes central sections are circles.
- XII.18 assumes a concentric sphere of the required size exists.
- XIII.13–16 use rotation ("carried round") to place vertices on the sphere.

---

## 2. Prior art

| Work | Space? | What it offers here | Src |
|---|---|---|---|
| **Hilbert**, *Grundlagen* (1899; Townsend 1902) | Yes. Space axioms are I,3–7: three non-collinear points determine a plane (I,3–4); a line with two points in a plane lies in it (I,5); **two planes with a common point have a second** (I,6, upper dimension); four non-coplanar points (I,7, lower dimension). | The incidence layer S1–S5 is essentially I,3–7. Theorem 7 (a plane divides space into two regions) is **proved** from I and the plane order axioms: "no new space axioms are required in group II". The congruence axioms are **cross-plane**: IV,4 lays off "an angle (h,k) … in the plane α" in "a plane α′", and IV,6 is SAS for any two triangles. That is exactly our M1. §22: a plane geometry embeds in a space geometry only if Desargues holds, which E's Euclidean planes satisfy. | V |
| **Tarski** (via GeoCoq `Tarski_3D`) | Yes. `lower_dim_3` (four points S1–S4 not coplanar, encoded with Bet) and `upper_dim_3` (three points equidistant from three distinct points P, Q, R are collinear). | GeoCoq's `upper_dim_3.v` proves the following equivalent (in neutral Tarski geometry): upper_dim_3; **median planes** ("four points equidistant to two distinct points are coplanar"); **plane intersection** (Hilbert I,6); **space separation** ("two points not on a plane are either on opposite sides or on the same side"); and the orthonormal-family axiom. So our S5 (plane intersection) and S7 (separation) are both forms of the same axiom, and one could be derived from the other. | V |
| **GeoCoq** (Coq) | Dimension-free development, plus `Hilbert_neutral_3D` and `Tarski_3D` classes with mutual interpretations (`tarski_to_hilbert.v`, `hilbert_to_tarski.v`) | `Coplanar`, `TSP`/`OSP` (two sides / one side of a plane), `Orth_at` (perpendicular to a plane) are defined (`Axioms/Definitions.v`), with lemmas in Ch. 11. No Book XI propositions, and no volume. **Not E-style** (Tarski's point-only language); useful as a reference for which incidence facts are derivable. | V |
| **IsaGeoCoq** (Isabelle AFP) | Port of GeoCoq; locale `Tarski_neutral_3D` with the same two axioms | Only the 3D axioms and a non-coplanarity lemma in that theory. | V (summary) |
| **Mizar** (Tarski's geometry in FORMALIZED MATHEMATICS) | dimension axioms discussed | Not opened. | — |
| **mathlib** (Lean) | Euclidean geometry in any finite-dimensional inner product space; `Sphere` = centre + radius | Analytic, not synthetic; no Book XI–XIII development found. Its locus definition of a sphere is the same choice as ours. | V (summary) |
| **LeanEuclid** (Murphy et al., ICML 2024) | No: planar System E, Book I | — | V (HANDOFF) |
| **Pistis**, arXiv:2608.15432 (Aug 2026) | No: Books I–III only | — | V |
| **System E** (Avigad–Dean–Mumma 2009) | No: planar; the paper scopes itself to Books I–IV | — | V |

**Conclusion.** No prior work gives an E-style (diagrammatic plus magnitude) system for space, or a volume theory with Euclid's Def XI.10, or a formalization of Book XI–XIII proofs. [I, from search] The pieces that exist are Hilbert's incidence axioms and the GeoCoq equivalences of the dimension axiom.

---

## 3. Design options

### 3.1 The three options

**(A) HANDOFF's proposal, read literally: an opaque `SystemE` per plane, plus embeddings.** A space class with `Plane`, `SPoint`, and a function `E : Plane -> SystemE` given as data. To share magnitudes, add equations `Segment (E P) = Seg`. Embeddings `emb P : Point (E P) -> SPoint` need axioms saying that each E relation commutes with `emb`, that `emb` is injective, and that its image is `on_plane · P`.
- *Cost:*
  - Type-level equations force `eq_rect` casts on every magnitude that crosses planes. Alternatively, `Segment` must be a class parameter, which means changing `ESignature`.
  - About 15 coherence axioms (`emb` injective; the image is the plane; `between`, `same_side`, … commute; lines and circles likewise).
  - Every per-plane fact needs an `emb` conversion.
- *Consistency:* the model must supply `E P` and `emb`. The same frame transport as in C works, but the coherence axioms add proof work.

**(B) One 3D system with E's rules relativized.** Replace `SystemE` by a class where every rule carries a plane argument and `on_plane` hypotheses, e.g. `forall P a b c L, on_plane a P -> … -> between a b c -> …`.
- *Cost:*
  - Books I–VI are written against `SystemE`, so either they are re-proved in relativized form, or **from the start** every Book I–VI statement carries a plane parameter. That burdens 300+ propositions for the sake of three books, and diverges from LeanEuclid, which the port follows line for line.
  - Diagrammatic automation must track plane hypotheses everywhere.
- *Benefit:* no subtypes, and a single sort of points.

**(C, recommended) Space signature, planes as definitional instances.** As in the one-paragraph answer: E's relations and magnitude functions live on space points. `plane_sig P` is a definition whose sorts are subtypes `{x | on_plane x P}` and whose magnitude types are the shared ones. The axioms say each `plane_sig P` satisfies E's four non-superposition rule groups. `plane_E P : SystemE` is assembled from those fields plus a **proved** superposition rule.
- *Cost:*
  - Points in a plane are subtype values, so a Book I lemma applied to space points needs `exist _ a Ha` packaging and `on_plane` side conditions. This needs a coplanarity tactic (§6).
  - Subtype equality needs proof irrelevance, which follows from `classic` (verified: the sketch's only assumption is `classic`). Alternatively, boolean incidence avoids even that.
- *Benefits:*
  - Books I–VI apply in every plane unchanged.
  - Magnitudes are shared **by conversion** (verified: `mag_linear` closes a goal mixing lengths from two planes after `cbn`).
  - No coherence axioms.
  - E's superposition is a lemma.
  - The planar rules are consistent per plane by **transport** of the existing R² model.

(D, considered and rejected) A Tarski/Hilbert-style base (GeoCoq), with E's rules derived in each plane. It is the most foundational option, but E's diagrammatic style and area/magnitude sorts would have to be rebuilt on Tarski's language; HANDOFF §6 already notes that area is the obstacle there.

### 3.2 Comparison

| Criterion | (A) opaque per-plane instances | (B) relativized 3D E | (C) definitional per-plane instances |
|---|---|---|---|
| New primitives | Plane, SPoint, `emb`, magnitude-type equations | Plane, `on_plane` (+ re-stated E) | SPoint, SLine, Plane, SCircle, `on_plane`, `cplane`, E's relations on SPoint, `vol` |
| Books I–VI inside a plane | instantiate `E P`, then convert with `emb` | re-prove or pre-relativize | instantiate `plane_E P`; **free** |
| Cross-plane magnitude comparison | casts along `Segment (E P) = Seg` | native | native (conversion) |
| Cross-plane congruence (XI.4, XI.20) | needs a space superposition axiom anyway | an axiom | axiom M1; per-plane superposition is a lemma |
| Extra coherence axioms | ~15 | 0 | 0 |
| Theorems vs axioms | XI.2, XI.3 theorems from incidence axioms | same | same; plus E superposition and sphere sections are theorems |
| Automation | per-plane `euclid_finish` + `emb` rewriting | must thread plane hypotheses into every rule | per-plane `euclid_finish` + a coplanarity tactic |
| Consistency | frame transport + coherence proofs | re-prove all 77 planar rules in R³, or transport each | frame transport (one generic lemma) + 20 space fields |
| Impact on existing `src/` | `ESignature` refactor or casts | large | **none** |

---

## 4. Recommendation: option C

### 4.1 Signature (compiled in `drafts/solids_sketch.v`)

```coq
Class SSig := {
  SPoint : Type; SLine : Type; Plane : Type; SCircle : Type;
  Seg : Type; Ang : Type; Ar : Type; Vol : Type;            (* Vol is new *)
  seg_mag :: Magnitude Seg; ang_mag :: Magnitude Ang;
  ar_mag :: Magnitude Ar;   vol_mag :: Magnitude Vol;
  s_on_line : SPoint -> SLine -> Prop;
  on_plane  : SPoint -> Plane -> Prop;
  cplane    : SCircle -> Plane;                              (* a circle's plane *)
  s_between : SPoint -> SPoint -> SPoint -> Prop;
  s_same_side : SPoint -> SPoint -> SLine -> Prop;           (* within their common plane *)
  s_on_circle s_inside_circle s_is_centre : SPoint -> SCircle -> Prop;
  s_intersects_line : SLine -> SLine -> Prop;
  s_intersects_circle : SLine -> SCircle -> Prop;
  s_circles_intersect : SCircle -> SCircle -> Prop;
  s_length : SPoint -> SPoint -> Seg;
  s_angle  : SPoint -> SPoint -> SPoint -> Ang;
  s_area   : SPoint -> SPoint -> SPoint -> Ar;
  s_right  : Ang;
  vol      : SPoint -> SPoint -> SPoint -> SPoint -> Vol }.   (* pyramid abcd *)

Definition line_in L P := forall x, s_on_line x L -> on_plane x P.
Definition plane_sig (P : Plane) : ESignature := {|
  Point := {x | on_plane x P}; Line := {L | line_in L P}; Circle := {C | cplane C = P};
  Segment := Seg; Angle := Ang; Area := Ar; ...
  between := fun a b c => s_between (`a) (`b) (`c); ...
  length := fun a b => s_length (`a) (`b); ... |}.
```

**Definitions (no axioms):**
- `collinear`, `coplanar`;
- `s_parallel` (coplanar, distinct, not meeting: T23);
- `perp_plane L P a` (Def XI.3);
- `par_planes` (Def XI.8);
- `plane_opp`/`plane_same` (sides of a plane, via a point of P between);
- `on_sphere x c r := s_length c x = s_length c r` and `inside_sphere`;
- later: `perp_planes` (Def XI.4), inclination (Def XI.5–6), solid angle, pyramid/prism/parallelepiped tuples, regular solids.

### 4.2 Axiom list (the 20 new fields, plus the four per-plane schemata)

In E's own rule groups (construction / diagrammatic / metric / transfer / superposition):

| # | Field | Group | Statement (informal; Coq in the sketch) | Source of the idea |
|---|---|---|---|---|
| P1–P4 | `pl_constructions`, `pl_diagrammatic`, `pl_metric`, `pl_transfer` | all four | `forall P, @EConstructions (plane_sig P)`, etc.: E's 77 non-superposition rules hold in every plane | Euclid applies Books I–VI in any plane |
| S1 | `plane_from_points` | construction | any three points lie in some plane | Hilbert I,3; XI.2 |
| S2 | `plane_unique` | diagrammatic | … only one, if non-collinear | Hilbert I,4 |
| S3 | `line_in_plane` | diagrammatic | two points of L in P ⇒ L in P | Hilbert I,5; XI.1 |
| S4 | `point_off_plane` | construction | every plane misses a point (avoiding a finite list) | Hilbert I,7 (lower dim) |
| S5 | `planes_meet_in_line` | construction | distinct planes with a common point a share a line through a | Hilbert I,6 (upper dim); XI.3 |
| S6a | `line_in_some_plane` | diagrammatic | every line lies in a plane | J:XI.7 guide |
| S6b–d | `s_on_circle_plane`, `s_inside_circle_plane`, `s_centre_plane` | diagrammatic | a circle's points, inside and centre lie in its plane | — |
| S6e | `s_same_side_coplanar` | diagrammatic | `s_same_side a b L` ⇒ a, b, L coplanar | — |
| S7 | `plane_separation` | diagrammatic | of three points off P, two are on one side (pigeonhole, as E's same-side 5) | Hilbert Thm 7; GeoCoq `space_separation_axiom` |
| M1 | `s_superposition` | superposition | a triangle can be copied into any plane Q, onto a given ray, on a given side | Hilbert IV,4/IV,6; XI.4, XI.20 |
| M2 | `s_area_congruence` | metric | three equal sides ⇒ equal area, across planes | E metric 9 |
| V1a,b | `vol_symm_1`, `vol_symm_2` | metric | `vol a b c d = vol b a c d = vol b c d a` (these generate all 24 permutations) | E metric 8 |
| V2a,b | `vol_degenerate_if/_onlyif` | transfer | `vol a b c d = 0 ⇔ coplanar a b c d` | E metric 6, transfer area 1 |
| V3a,b | `vol_sum_if/_onlyif` | transfer | a, b, c on L, distinct, with L, d, e not coplanar: `between a c b ⇔ vol a c d e + vol c b d e = vol a b d e` | E transfer area 2 (`sum_areas`) |
| V4 | `vol_congruence` | metric | pyramids with six equal edges are equal | Def XI.10, for pyramids |

**Count:** 20 new fields (S1–S7 = 12, M1–M2 = 2, V1–V4 = 6) plus the 4 schema fields. The schema fields carry no new geometric content: each is "E holds in this plane", and its consistency comes from the existing model by transport (§5).

### 4.3 What is a theorem rather than an axiom

| Fact | Status | How |
|---|---|---|
| E's superposition in each plane | **theorem**, compiled (`plane_superposition`) | M1 with Q = P, plus S3 to turn in-plane non-collinearity into space non-collinearity |
| Book I–VI in each plane | theorem (instantiation) | `plane_E P : SystemE` |
| Cross-plane I.4, I.8, I.23, I.26 | theorem | copy one triangle into the other's plane (M1), apply the planar proposition, read the equalities back |
| Lines through two space points exist and are unique | theorem | S1 + planar `line_from_points`; uniqueness via S6a + S3 + planar `two_points_determine_line` |
| XI.1, XI.2, XI.3 | S3 itself; theorem; theorem (S5 + S3) | Euclid's own proofs are not reproducible (Joyce) |
| XI.7 | theorem, compiled (`XI_7`) | definition of parallel + S3 |
| Space Pasch ("a segment between opposite sides meets the plane") | true by definition of `plane_opp` | — |
| Sphere; central plane section is a circle | definition; theorem, compiled (`central_section`) | E's on-circle transfer rules in the plane |
| Non-central section is a circle | theorem [I] | foot of the perpendicular (XI.11) + I.47 |
| Point with a right angle on a diameter lies on the sphere (XIII.13–16) | theorem [I] | III.31's converse in that plane |
| Def XI.10 for parallelepipeds and prisms | theorem [I] | decompose both into pyramids by the same labelled scheme; corresponding pyramids have six equal edges (V4); add (V3-derived additivity) |
| Whole > part for volumes | theorem | V2 (non-degenerate ⇒ ≠ 0) + V3 |
| Space separation S7 | **kept as axiom**; derivable in principle | Hilbert Thm 7 derives it from the plane axioms; GeoCoq shows it equivalent to plane intersection. Deriving it from S5 + per-plane rules would remove one axiom |

### 4.4 Volume: design notes

- **Pyramid volume as primitive, like E's triangle area.** E has areas of triangles only, with a sum rule; Book I's parallelograms get areas by decomposition (HANDOFF §7, Book I row). The same pattern applies in 3D: `vol a b c d`. A parallelepiped's or prism's volume is a **fixed decomposition** into pyramids, with lemmas that other decompositions agree. This is the 3D analogue of trap T4. The needed lemmas are: (i) splitting at a point on a face or inside, reduced to V3 by cevian lines; (ii) a prism cut by a plane parallel to its ends; (iii) the two triangulations of a triangular prism agree. [I] I expect all three to follow from V3, but this has not been checked. If one fails, the fallback is a stronger additivity rule.
- **Def XI.10 restricted to pyramids (trap T22).** For pyramids, "contained by equal and similar planes" in the right arrangement is equivalent to six equal edges. Six edges determine a pyramid up to a possibly improper isometry, so the rule is true in R³ and includes mirror images, as XI.28 needs. For a non-convex polyhedron, congruent faces do not determine the solid (COVERAGE row 124, [I]). We never state the general form. XI.25, 28, 29 and 31 use it only for parallelepipeds and triangular prisms, all convex, and there it is a lemma.
- **Archimedes for `Vol` is necessary, not optional.** XII.5 (pyramids of the same height are as their bases) is proved by exhaustion, and Dehn's solution of Hilbert's third problem shows that finite cut-and-paste cannot replace it. Concretely [I, sketch not checked]: interpret `Vol` as pairs (Euclidean volume, Dehn invariant) ordered lexicographically. V1–V4 should then hold, since the Dehn invariant is additive and congruence-invariant, and vanishes on flat pyramids. But XII.5 fails, and so does Archimedes. So `Vol` must get the Book V Archimedean axiom (or derive it, cf. trap T20), and difference existence for X.1. Both are already planned generically (HANDOFF §4.2).
- **Cross-kind proportions** (XI.25 base:base :: solid:solid; XI.32; XI.34) need nothing new: Def V.5 already allows two kinds.
- **Fourth proportionals for `Ar` and `Vol`** (XII.2, 5, 11, 12, 18). The decision is shared with trap T13. Either rework these exhaustion proofs with Def V.7, as Joyce suggests for Book V, or add one explicit axiom per kind in the Book V layer. It is true in the R model, so consistency is not the issue; faithfulness is.

### 4.5 Spheres (trap T21): decision

- **Sphere = locus, a definition.** `on_sphere x c r` means cx = cr. There is no sort, no rotation and no axiom. Joyce's complaint that Euclid never shows that the points of a sphere are equidistant from the centre becomes the definition itself. This deviates from Def XI.14 deliberately, as with circles in E, where a circle is also a locus.
- **Central sections** (XII.17's tacit step) are a compiled theorem. **Non-central sections** are a theorem from XI.11 + I.47 [I]. Euclid never needs them, as far as the pages read show.
- The rotation arguments of XIII.13–16 ("the semicircle carried round … passes through F and G") become: F sees KL at a right angle, so F is on the circle on diameter KL in plane KFL (III.31 converse), so FM = KM for the midpoint M of KL, so F is on the sphere. [I]
- What spheres still need is **ball volume** (§4.8). It applies to the locus `ball c r`, so no sphere primitive is needed there either.

### 4.6 Subtypes and proof irrelevance

`Point (plane_sig P)` is `{x | on_plane x P}`. Identifying `exist _ a h1` with `exist _ a h2` needs proof irrelevance. In the sketch it comes from `Classical_Prop.proof_irrelevance`, which is derived from `classic`: `Print Assumptions` lists only `classic`. Books I–VI are classical anyway (HANDOFF §4.8). To keep constructive propositions constructive (Prop. 1–3 currently need no `classic`), there are two alternatives:
- make plane incidence boolean, `on_plane x P = true` (UIP on `bool` is provable, the trick `model/` already uses);
- or make proofs that cross planes reason with `proj1_sig` equalities only.

The second needs no axiom but is less convenient.

### 4.7 Curved layer for XII.2 and XII.10–15 (phase 2; draft signatures, not compiled)

Euclid's exhaustion needs, for circles, cylinders and cones alike, the same four facts:
- the figure is inscribed-polygon (or prism, or pyramid) plus "segments";
- complementary segments make up the whole;
- each segment is less than the parallelogram (or prism, or parallelepiped) on its chord with the tangent side ("the segment of the circle is less than the parallelogram");
- equal figures on equal data are equal.

These mirror ARCS.md's arc axioms. All of them are verified in J:XII.2 and J:XII.10.

```coq
Class SCurvedSig `{SSig} := {
  disc   : SCircle -> Ar;                                   (* the circle as an area *)
  cseg   : SCircle -> SPoint -> SPoint -> SPoint -> Ar;     (* segment of α on chord bc, p's side *)
  cyl    : SCircle -> SPoint -> Vol;                        (* right cylinder: base α, axis end t *)
  cylseg : SCircle -> SPoint -> SPoint -> SPoint -> SPoint -> Vol;
  cone   : SCircle -> SPoint -> Vol;                        (* right cone: base α, vertex v *)
  coneseg: SCircle -> SPoint -> SPoint -> SPoint -> SPoint -> Vol }.
```

**Axioms, per figure family (plane: `disc`/`cseg`; cylinder; cone):**

| Name | Content | Euclid |
|---|---|---|
| `*_complement` | the two segments on a chord make up the whole: `cseg α b c p + cseg α b c q = disc α` (p, q opposite sides of bc) | XII.2 "the remainder, the polygon …" |
| `*_split` | for e on α on p's side: `cseg α b c p = area b e c + cseg α b e q + cseg α e c r`; for cylinders, `area b e c` becomes the prism on bec of the same height (a sum of three pyramids); for cones, the pyramid `v b e c` | XII.2, XII.10 |
| `*_pos` | segments are not nothing | X.1 needs remainders > 0 |
| `*_in_parallelogram` | with e the midpoint of the arc (be = ec), `cseg α b c p < area b e c + area b e c`, and likewise for the prism and pyramid forms | J:XII.2 "the segment is less than the parallelogram", J:XII.10 "the segments of the cylinder are less than the parallelepipedal solids" |
| `*_congruence` | circles with equal radii have equal discs (cf. Def III.1, trap T8); equal chord triangles give equal segments (ARCS `arc_superposition` pattern); right cylinders and cones with equal radii and equal axes are equal | XII.13, XII.11 |
| `cyl_stack` | a right cylinder cut by a plane parallel to its base is the sum of the two cylinders | XII.13 |

That is about 5 × 3 + 1 = **16 axioms**. "Circle less than the circumscribed square" (XII.2) is then a theorem: apply `cseg_in_parallelogram` to a diameter. [I]

### 4.8 Sphere layer for XII.17–18 (phase 3; open)

XII.18 needs:
- **(B1)** a polyhedron inscribed in a sphere is less than the ball;
- **(B2)** a polyhedron that encloses a concentric smaller sphere is greater than that ball;
- **(B3)** for S < ball(c, r) there is a concentric ball(c, r′), r′ < r, with S ≤ ball(c, r′). A continuity fact: Euclid takes the sphere GHK exactly equal to S.

Stating B1 and B2 needs "polyhedron" as a finite fan of pyramids from the centre with pairwise disjoint interiors. That relation is not quantifier-free and is hard to state synthetically. Two candidate routes:
- **(R1)** a general region layer: a sort of solid figures with `content : Fig3 -> Vol`, a part-of relation and a splitting relation (Euclid's cut-and-paste common notions), with constructors for pyramids, balls, cylinders, … This would also subsume §4.7.
- **(R2)** an ad hoc schema for exactly XII.17's polyhedron (pyramids on quadrilaterals cut by meridian planes).

See §7.

---

## 5. Book XI–XIII: what becomes provable

### 5.1 Book XI

Key: **E** = provable as Euclid proves it, given the axioms of §4.2 and Books I–VI; **E+** = Euclid's proof plus a stated supplement; **A** = the content is an axiom; **R** = Euclid's proof replaced. [I] for the classification, from the pages read; citations [V].

| Prop. | Class | Note |
|---|---|---|
| XI.1 | A | = S3; Euclid's proof is not reproducible |
| XI.2 | R | S1 + S3 |
| XI.3 | A/R | = S5 + S3 |
| XI.4 | E | cross-plane I.4, I.8, I.26 via M1; "GEH drawn at random" meets AD and CB by planar Pasch |
| XI.5 | E+ | choose BF on C's side of AB (the planes' common line has two rays) |
| XI.6 | E+ | needs XI.13 for the same-foot case (Joyce) |
| XI.7 | R | trivial by definition (compiled) |
| XI.8, XI.9 | E | |
| XI.10 | E+ | same-direction hypothesis |
| XI.11 | E+ | explicit plane for I.12; the AD-already-perpendicular case |
| XI.12 | E | elevated point from S4 |
| XI.13 | E | sides of a plane (`plane_same`) |
| XI.14 | E+ | missed case |
| XI.15, XI.16 | E | |
| XI.17 | E | needs VI.2, V.11; "let AD meet the plane KL at O" by `plane_opp` |
| XI.18, XI.19 | E | |
| XI.20 | E | cross-plane I.23 via M1 (Joyce's caveat answered) |
| XI.21 | E | three faces; the n-face form is a supplement (for XIII.18) |
| XI.22 | E | I.22 is proved in E [I] |
| XI.23 | E+ | two missing circumcentre cases; the lemma uses I.47, III.31 |
| XI.24 | E+ | Joyce's corrected hypothesis |
| XI.25 | E+ | Def XI.10 lemma for parallelepipeds; supplement for "greater base ⇒ greater solid" |
| XI.26, XI.27 | E | XI.27 needs VI.12, V.22 |
| XI.28 | E+ | mirror-image prisms are covered by V4 through the prism lemma; diagonals coplanar by XI.7 |
| XI.29–XI.32 | E | additivity lemmas (§4.4) |
| XI.33 | E | triplicate ratio from Book V/VI |
| XI.34 | E | |
| XI.35, XI.36 | E | XI.35 is long (Joyce) |
| XI.37 | E+ | "ratios equal iff triplicates equal" (Book V supplement) |
| XI.38 | E+ | coplanarity of KL and MN; SU meets DG |
| XI.39 | E | |

**Summary:** 3 axiomatized or replaced foundations (XI.1–3), 1 trivialized (XI.7), about 22 as Euclid, about 13 with supplements. [I]

### 5.2 Book XII
- **XII.1:** plane; needs similar polygons (Book VI).
- **XII.3–9:** pyramids and prisms. These need the §4.2 axioms, the decomposition lemmas, Archimedes for `Vol` (XII.5) and fourth proportionals (XII.5, T13).
- **XII.2 and XII.10–15:** need the §4.7 curved layer, plus fourth proportionals.
- **XII.16:** arcs (ARCS.md) and X.1.
- **XII.17:** the construction is fully provable with §4.2–4.5, using central sections (theorem), XI.18, XI.6 and arcs. Its corollary (similar inscribed polyhedra are in triplicate ratio) uses XII.8.
- **XII.18:** needs §4.8 (B1–B3).

### 5.3 Book XIII
- **XIII.1–12:** plane geometry; they need Books II, VI and X and arcs via VI.33 (XIII.8–10).
- **XIII.13–17:** need only §4.2 + §4.5 (sphere as a locus, perpendiculars XI.11–12, XI.6, XI.38 for the dodecahedron). No new axioms. [I]
- **XIII.18 remark** ("only five"): needs XI.21 for n faces and the pentagon angle lemma (`mmul 5 x = mmul 6 R`, COVERAGE row 133).

---

## 6. Automation impact
- **Per plane:** `euclid_apply`/`euclid_finish` work unchanged on goals stated in `plane_E P` terms.
- **Packaging.** A tactic `in_plane P` is needed. It builds `exist _ a Ha` arguments, discharges `on_plane` side conditions, and pushes results back to space terms with `cbn` (which unfolds `plane_sig`'s fields to `s_*`).
- **Coplanarity saturation.** A new diagram engine is needed: close the context under S2/S3 (a common plane through three non-collinear points; lines through two in-plane points lie in it) and S6 (circles and same-side facts are planar). Without it, every Book XI proof will spend most of its lines proving `on_plane` facts.
- **Magnitudes:** `mag_linear` works across planes after `cbn` (compiled test `cross_plane_linear`). It matches atoms syntactically, so terms must be normalised to `s_length …` first. `Vol` is one more magnitude type, which `mag_linear` handles unchanged.
- **Proof terms:** quantifiers inside `perp_plane` (∀ lines in P) are unfolded on demand; keep them out of `euclid_finish`'s saturation.

---

## 7. Consistency: model plan

**Goal:** an instance of `SSig`/`Space` over R³ (later `SCurved`), in `model/`, giving `Space_consistent`.

1. **Sorts and canonical forms.**
   - Points: R³.
   - Planes: unit normal with sign-normalised first nonzero coordinate, plus offset.
   - Lines: a canonical point (the foot from the origin) plus a sign-normalised unit direction.
   - Circles: (plane, centre, log-radius).
   - Canonical forms make `=` geometric equality, as in `model/R2.v`.
   - Use boolean incidence to avoid proof irrelevance (`model/README.md` already does this for magnitudes).
2. **Per-plane E rules by transport.** For each plane P, fix an orthonormal frame (o, u, v); φ(x, y) = o + xu + yv is a bijection R² → P. It preserves betweenness, same side, on/inside circle, length, angle and area (isometry), and maps R² canonical lines and circles onto P's.
   - Prove one **generic transport lemma**: if two `ESignature`s have identical magnitude types and bijections on points, lines and circles that preserve every relation and function, then each of `EConstructions`/`EDiagrammatic`/`EMetric`/`ETransfer` transfers. Each field is first-order, so the proof is mechanical (one tactic per field shape).
   - This gives P1–P4 from `R2_SystemE` with **no planar rule re-proved**. [I] Moderate effort: the lemma is long but uniform.
   - Lines must be transported as subtypes, and `avoids` lists via `List.map`.
3. **Space fields.**
   - S1–S7: linear algebra (rank arguments; separation is the sign of the plane's affine form).
   - M1: an explicit isometry onto Q's frame, as `model/Superp.v` does in R².
   - M2: area via |cross|/2, which is a function of the squared sides (same identity as the R² Heron step).
   - V1–V3: vol = |det(b−a, c−a, d−a)|/6; symmetry and coplanarity are standard, and the edge split is linearity of det with sign analysis (as `sum_areas` in R²).
   - **V4: Cayley–Menger:** 288·vol² is a polynomial in the six squared edges, so equal edges give equal volume. This is a fixed polynomial identity, which `ring`/`nsatz` should verify.
   - Estimated effort: comparable to the current R² model. [I]
4. **Curved layer (§4.7).** Use closed forms:
   - disc = πr²; segment = r²(θ − sin θ)/2, with θ the central angle;
   - cylinder pieces = (plane piece) × h; cone pieces = (plane piece) × h/3.
   The cylinder and cone axioms then reduce to the plane ones. The only non-trivial fact is `cseg_in_parallelogram`: (θ − sin θ)/2 < 2 sin(θ/2)(1 − cos(θ/2)) for 0 < θ ≤ π (both sides ~θ³/12 vs θ³/8 near 0; at θ = π, 1.571 < 2). It is elementary real analysis, doable with Coq's `Reals` (`sin_lt_x`-type lemmas). [I]
5. **Sphere layer (§4.8).** ball = 4πr³/3.
   - B3 holds by continuity of r ↦ r³.
   - B1/B2 need: (sum of volumes of interior-disjoint pyramids in the ball) < 4πr³/3. With an arbitrary fan of pyramids, this is genuine measure theory: monotonicity and finite additivity of Lebesgue/Jordan measure in R³, plus the measure of a pyramid = |det|/6 (by Fubini). Coq's standard `Reals` lacks this. MathComp-Analysis has Lebesgue measure and product measures, but uses a different reals library. [I: not checked against the current release]
   - With route R2 (the specific XII.17 polyhedron), one could instead prove the inequality by explicit computation, but that means sums of trigonometric expressions in the number of subdivisions. Neither route is cheap.
6. **Gate.** Keep the space layer in its own class, so `make model` for Books I–X is unaffected until the 3D instance exists. The `False` smoke test (HANDOFF §6 level 3) extends directly: realisable 3D configurations, with `Fail` on attempts to derive `False`.

---

## 8. The draft file

`drafts/solids_sketch.v` (not in `_CoqProject`; checked with `coqc -Q src SystemE`, Coq 8.20.1). It contains:
- `SSig`, the definitions of §4.1, `plane_sig`, and `Class Space` with all 24 fields of §4.2;
- `plane_superposition`: E's superposition in every plane, **proved** from M1 + S3;
- `plane_E P : SystemE`;
- `seg_symm_any_plane`: E's metric rule used in an arbitrary plane;
- `cross_plane_linear`: `mag_linear` across two planes;
- `XI_7`;
- `central_section`: a central plane section of a sphere is a circle of that plane.

`Print Assumptions plane_superposition` lists only `classic`; `central_section` is *Closed under the global context*. The curved and sphere layers (§4.7–4.8) are not in the draft.

---

## 9. Open problems, hardest first

1. **Ball volume (XII.17–18).** Stating "a polyhedron inscribed in the sphere is less than it" synthetically needs a notion of a polyhedron as interior-disjoint pyramids. Modelling it needs measure theory in R³ (§7 step 5). XII.18 also needs a continuity axiom (B3) that Euclid uses silently. Decide between a general region/content layer (R1) and an XII.17-specific schema (R2).
2. **Polyhedral decomposition lemmas.** Does V3 (edge splitting) suffice to prove that prism and parallelepiped volumes do not depend on the decomposition, and the face/interior splitting lemmas? This is the 3D analogue of trap T4. If not, which minimal extra additivity rule is needed? [I]
3. **Fourth proportionals** (XII.2, 5, 11, 12, 18; trap T13). Rework Euclid's exhaustion with Def V.7, or add an explicit axiom per kind. This affects faithfulness, not consistency.
4. **Generic transport lemma for the model.** Unproven, but routine. It decides whether the per-plane design costs a week or a month in `model/`. [I]
5. **Coplanarity automation.** Without it, Book XI proofs drown in `on_plane` obligations.
6. **Is S7 derivable?** Hilbert proves plane separation from plane order; GeoCoq shows it equivalent to S5 in neutral Tarski geometry. Deriving S7 from S5 + the per-plane rules would cut an axiom.
7. **Supplements to write:** XI.21 for n faces; XI.23's two cases; XI.25's inequality; XI.37's triplicate-ratio lemma (Book V).
8. **Dehn-invariant model** (§4.4): checking it would confirm that Archimedes for `Vol` is independent of V1–V4, i.e. that exhaustion in XII.5 is necessary in our system too. It is a nice-to-have, not a blocker.
