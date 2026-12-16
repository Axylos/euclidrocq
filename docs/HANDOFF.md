# Emacs, Rocq & System E: Project Handoff (v2)

**Revised 2026-12-12.** v1 was `Emacs_Rocq_SystemE_Handoff.pdf`. This revision records what was actually installed, corrects several technical claims in v1, and adds the project's foundational design decisions: synthetic only, abstract magnitudes, class-based axioms, and a consistency strategy.

The project: port LeanEuclid (Lean 4 System E, Book I of the *Elements*) to Rocq/Coq, then extend it through the rest of the *Elements*.

---

## 0. What changed from v1

| v1 said | Now |
|---|---|
| `opam install coq coq-smtcoq` | Versions must be pinned: SMTCoq's newest release (2.3) requires exactly Coq 8.20. Installed Coq 8.20.1 + SMTCoq 2.3+8.20. |
| SMTCoq + "EUF + LRA" discharges diagram and metric steps | **SMTCoq has no real arithmetic** (equality, integer arithmetic, bitvectors, arrays only). Its `smt` tactic calls **veriT and CVC4**, not z3. It is no longer the planned main engine; see §5. |
| Lengths, angles, areas in `R`; discharge with `lra` | **No real numbers anywhere.** Magnitudes are abstract types (§4.2), as in System E itself. |
| Global `Parameter`/`Axiom` declarations | All of System E lives in a typeclass `SystemE` (§4.3), so a model can be built later to prove consistency (§6). |
| Predicates are `bool` (for SMTCoq) | Predicates are `Prop`, as in E and LeanEuclid. |
| `ring`/`lra`/`lia` as general-purpose closers | Arithmetic on `nat` is fine; reals, integers and coordinates for geometry, multiplying magnitudes, and shortcuts used before the theorem that justifies them are not (§4.1, §4.1a). |
| Book II via `ring`/`lra`; Book V via an uninterpreted `Ratio` sort | Book II proves distributivity rather than assuming it; Book V defines proportion Eudoxus-style and only later derives `Ratio` (§7). |
| `eval $(opam env)` in `~/.bashrc` | Switch is linked to the project directory instead (§1.2), so the rest of the system keeps the `default` switch. |
| Emacs snippet appended to `init.el` | Lives in its own file; v1's snippet had a bug that left the step keys unbound (§2). |
| Project at `~/projects/rocq-system-e` | Project at `~/code/euclidrocq`. |

---

## 1. Toolchain (as installed)

### 1.1 opam switch `rocq-euclid`

| Package | Version | Why |
|---|---|---|
| OCaml | 4.14.2 | |
| coq | 8.20.1 | Pinned by SMTCoq; itauto and CoqHammer also have 8.20 builds, and Rocq 9.x builds if SMTCoq is ever dropped |
| coq-smtcoq | 2.3+8.20 | Optional engine (§5) |
| coq-itauto | 8.20.0 | SAT-based logic layer; accepts a custom theory tactic |
| coq-hammer-tactics | 1.3.2+8.20 | `sauto`: first-order proof search with named axioms as hints |

Reproduce:

```sh
opam switch create rocq-euclid ocaml-base-compiler.4.14.2 \
  --repos default,coq-released=https://coq.inria.fr/opam/released --no-switch
opam install --switch=rocq-euclid 'coq-smtcoq.2.3+8.20' coq-itauto.8.20.0 'coq-hammer-tactics.1.3.2+8.20'
```

### 1.2 Shell integration

`opam switch link rocq-euclid ~/code/euclidrocq` creates `~/code/euclidrocq/_opam`. With opam's shell hook (already enabled in `~/.bashrc`), any terminal inside the project gets `coqc`, `coqtop` and `coq_makefile`; elsewhere the `default` switch stays active. To unlink, delete `_opam`.

For scripts and agents that don't use an interactive shell: `eval $(opam env --switch=rocq-euclid --set-switch)`.

### 1.3 External solvers (only needed for SMTCoq)

| Binary | Where | Notes |
|---|---|---|
| veriT (snapshot `9f48a98`) | `~/.local/bin/veriT` | The exact build SMTCoq 2.3 requires. Tarball: `https://usr.lmf.cnrs.fr/~ckeller/Documents-recherche/Smtcoq/veriT9f48a98.tar.gz`. Needs `autoconf` first, and extra CFLAGS to compile under GCC 16 (`-std=gnu99 -fcommon` plus `-Wno-error=` for implicit-function-declaration, implicit-int, incompatible-pointer-types, int-conversion, return-mismatch). |
| cvc4 1.6 | `~/.local/bin/cvc4` | Prebuilt static binary. Needs `LFSCSIGS` pointing at SMTCoq's signature files, which are installed at `~/.local/share/smtcoq/lfsc-signatures/`. Emacs sets this itself; terminals need `export LFSCSIGS="$HOME/.local/share/smtcoq/lfsc-signatures/"` in `~/.bashrc`. |
| z3 4.16 | `/usr/bin/z3` (pacman) | Not used by SMTCoq. Used by LeanEuclid, and by a possible future "z3 finds, Coq checks" step (§5.3). |
| cvc5 | not installed | LeanEuclid needs it (`yay -S cvc5-bin`). SMTCoq's `abduce` would need exactly 1.0.7. |

Measured SMTCoq behaviour:
- `cvc4` proves pure logic and uninterpreted-function goals, but fails on anything with integer arithmetic ("Symbol error is not declared"). That is a limit of CVC4 1.6's proof output.
- `verit` and `smt` handle equality plus integer arithmetic.
- No real arithmetic: `smt` on a trivial ℝ goal reports "CVC4 returned sat".

---

## 2. Emacs configuration

The prose/Markdown setup in `~/.emacs.d/init.el` is unchanged. Rocq support is a separate file, `~/.emacs.d/lisp/init-rocq.el`, loaded by one line in `init.el`. Deleting that line turns it all off. Backups: `~/.emacs.d/init.el.bak-2026-12-12` and `~/emacs.d-backup-2026-12-12.tar.gz`.

`init-rocq.el`:
- installs `proof-general` and `company-coq` from MELPA, enabled only in `.v` buffers
- imports the `rocq-euclid` switch's environment (`opam env --shell=sh`; opam 2.6 dropped `--sh`), so Emacs launched from the desktop finds `coqtop` and plugins
- sets `LFSCSIGS`

Fixes to v1's snippet:
- v1 used `with-eval-after-load 'coq-mode`, which never runs, because Proof General's feature is named `coq`. As a result `M-n`/`M-p` were never bound.
- v1 bound `M-.` to `proof-goto-point`, but company-coq's jump-to-definition takes `M-.`. Use `C-c RET` to process up to the cursor.

Verified keybindings:

| Keys | Command |
|---|---|
| `M-n` / `C-c C-n` | step forward |
| `M-p` / `C-c C-u` | undo one step |
| `C-c RET` | process or retract to the cursor |
| `C-c C-b` / `C-c C-r` | process the whole buffer / retract the whole buffer |
| `C-c C-.` | jump to the end of the processed region |
| `C-c C-c` / `C-c C-x` | interrupt / stop coqtop |
| `C-c C-l` | re-tile the script, goals and response panes |
| `C-c C-a C-c` / `C-a C-p` / `C-a C-a` | Check / Print / Search |
| `M-.` | jump to definition (company-coq) |

`~/code/euclidrocq/Hello.v` is a step-by-step Proof General tutorial.

---

## 3. Project layout & build

```
~/code/euclidrocq/
├── _CoqProject          -Q src SystemE  + file list
├── Makefile             generated: coq_makefile -f _CoqProject -o Makefile
├── src/
│   ├── Magnitude.v        abstract magnitude interface (§4.2)
│   ├── MagnitudeFacts.v   derived magnitude lemmas (from the class axioms only)
│   ├── MagnitudeTactic.v  mag_linear: linear reasoning over abstract magnitudes (§5.3)
│   ├── MagnitudeItauto.v  mag_tauto := itauto mag_linear (case splits); optional
│   ├── SystemE_Core.v     Class SystemE: signature + every rule for Books I–IV (§4.3)
│   ├── Tactics.v          euclid_intros / euclid_apply / euclid_finish / euclid_cases (§9)
│   └── Book1_Prop{1,2,3}.v  Book I Props. 1–3 (with 1′ and 2′)
├── tests/                 Magnitude*Tests.v, TacticsTests.v, ConsistencySmoke.v (make smoke)
├── Makefile.local         adds the `make smoke` target
├── docs/HANDOFF.md      this file
├── Hello.v              Proof General tutorial (not built)
└── _opam -> ~/.opam/rocq-euclid
```

Build: `make` in the project root. After changing `_CoqProject`, regenerate the Makefile.

---

## 4. Foundational design decisions

### 4.1 Synthetic only
- **No coordinates and no real numbers.** Points, lines and circles are opaque. Every geometric fact comes from System E's rules.
- **The objection is to anachronistic machinery, not to arithmetic.**

  **Allowed:**
  - Magnitude arithmetic: `+`, `<` and equimultiples. These are Euclid's own Common Notions and Book V.
  - Natural-number arithmetic: `lia`, `ring` on `nat`, and induction, **for counting** (how many times a magnitude is repeated, list lengths, indices).
  - **Correction:** inside Books VII–IX, `lia` is a shortcut, not a neutral tool. It proves `a*b = b*a` (VII.16) and the distributive law (the content of VII.5–8) in one step. So Euclid's numbers should get Euclid's own multiplication: repeated addition, VII Definition 15, which is `mmul` on numbers. Number proportion should be defined by "part/parts" (VII Definition 20), not by ad = bc. Library arithmetic becomes free to use once the propositions that justify it are proved (§4.1a). See `docs/COVERAGE.md` trap T15.

  **Ruled out**, in geometry files:
  1. Reals, rationals, integers or coordinates standing for geometric quantities: no `Reals`, `QArith`, `ZArith` or `Lra`. Euclid has no negatives, fractions or continuum.
  2. Multiplying magnitudes. This is a type error: the "rectangle contained by" two lines is a figure whose area is a different kind of magnitude. So no `Add Ring`/`Add Field` declared on any magnitude type; without one, `ring`/`field` can't run on geometry.
  3. Any tactic or definition whose correctness presupposes a theorem not yet proved (§4.1a).

### 4.1a Shortcuts come after the theorem that justifies them
A convenience that encodes one of Euclid's theorems may be used only once that theorem has been proved Euclid's way. Before that, the shortcut assumes what Euclid proves. Known cases:

| Shortcut | Justifying theorem | Before that, it would… |
|---|---|---|
| `Ratio` as an object, rewriting with ratios | V.11 (proportion is transitive) | assume Book V's foundation |
| Rectangle algebra (distributing) | II.1 and Book II | assume the distributive law |
| Equal arcs ↔ equal chords | III.28–29 (in equal circles; minor with minor, major with major) | make III.28–29 definitional; it also never covers order, sums or ratios of arcs |
| a/b = c/d gives ad = bc | VI.16 (via VI.14) | skip Book VI's parallelogram argument |
| Commensurability is transitive | X.12 | skip a Book X result |
| `Nat.mul_comm`, `lia`, and other library facts for Euclid's numbers | VII.16 (and the theory of parts, VII.5–15) | Bypass Euclid's route through his own definition of multiplication (VII Definition 15). Not unsound or anachronistic. **Decided (2026-12-13):** multiplication is `mmul` on numbers, and Book VII is proved Euclid's way before `nat` library facts are used. |
| Number proportion as ad = bc | VII.19 | make VII.19 definitional; use part/parts (VII Definition 20) |
| Library primes and gcd | VII.1–3, VII.30–32 | contain Euclid's algorithm and his prime results |
| "The diagonal bisects a parallelogram" (area = twice one triangle) | I.34 | assume I.34. Note: LeanEuclid's `parallelogram_area` axiom (either diagonal gives the same total) does **not** assume I.34. It is now a theorem in `src/Polygon.v`, proved from E's rules alone, and so is `sum_parallelograms_area`. |
| Polygon area as a function of its vertices | never proved by Euclid | assume the area doesn't depend on how the figure is cut into triangles. `src/Polygon.v` keeps it a relation: "A is an area of figure ps via this decomposition" (fans of a convex polygon for now). Uniqueness is proved only where it holds, for convex quadrilaterals (`convex_quad_area_unique`); it is never assumed. |
| "Square on" and "rectangle contained by" as functions | I.46 (existence) plus a uniqueness lemma | need a description axiom; stay relational until both are proved |
| "The angle in a segment" as well-defined | III.21 | assume III.21 |
| Equal arcs ↔ equal central angles | III.26–27 | make them definitional; also can't express major arcs |
| Trichotomy of ratios; n-th parts or fourth proportionals exist | proved (trichotomy), or avoidable (Joyce gives proofs without them) | quietly add axioms to Book V/XII |
| Ratio of numbers = ratio of magnitudes | X.5 (the two definitions of proportion agree) | skip the bridge between Books V and VII |

The full list (24 traps) is `docs/COVERAGE.md` §3.

LeanEuclid's `rectangle_area` axiom (multiplying lengths in ℝ) was left out of the port for this reason.

### 4.2 Magnitudes are abstract
Following Avigad, Dean & Mumma (2009) §3.5:
- **Separate types:** `Segment`, `Angle` and `Area` are each a type of magnitude. Magnitudes of different kinds can't be compared or added, as in Euclid.
- **Operations:** each type has `+`, `<` and `0`, with exactly the axioms of the nonnegative part of a linearly ordered abelian group. Those axioms amount to Euclid's Common Notions. There is no subtraction, no negatives, and no multiplication of magnitudes.
- **Right angles:** `right_angle : Angle` is a constant. A straight angle is `right_angle + right_angle`.
- **Equimultiples:** `mmul n x` is x added to itself n times, by recursion on `nat`.
- **Gap: differences don't exist yet.** The class has no subtraction, and nothing guarantees that if x < y then some z has x + z = y. Euclid's "take the less from the greater" needs that (Book V's V.5–6, Book X's X.2–3).
  - **Plan:** a separate class adding the existence of differences.
  - **Proved, not assumed, for each kind:** for segments by cutting off an equal part (I.3); for angles and areas by constructions.
  - **Book V proper** states the requirement for magnitudes in general.
  - **Scope:** Books I–IV are unaffected.
- **Archimedean axiom** (Book V, Definition 4: magnitudes "have a ratio" when some multiple of each exceeds the other). For x > 0 of the same kind as y, some n has `y < mmul n x`. It rules out infinitely small and infinitely large magnitudes.
  - **Added at Book V.** Books I–IV don't need it.
  - **Needs `nat`:** it quantifies over all whole numbers, which is fine (§4.1).
  - **Consistency:** it holds in the standard plane.
  - **Used by:** Eudoxus's proportion (Book V), X.1 (Book X), and exhaustion (Book XII).
  - **Why mixed angles stay out of `Angle`:** the horn angle of III.16 is a counterexample, since no multiple of it exceeds an ordinary angle. Mixed angles must never be merged into `Angle`.
- **Zero is kept** because the paper's soundness proof covers that version. Strictly positive magnitudes, as in Euclid, are a possible later variant that would need its own consistency check (§6).

**Why nothing is lost:** the paper notes that the quantifier-free facts true of ⟨ℝ⁺, 0, +, <⟩ are exactly the consequences of these ordered-group axioms. Any linear argument a solver could make over ℝ is therefore available over the abstract types. The only cost is that we supply our own linear-reasoning tactic (§5.2), because `lra` works only on ℝ and ℚ.

### 4.3 Axioms live in a class
- **No global axioms:** there are no global `Axiom`/`Parameter` declarations. The signature and every rule are fields of `Class SystemE`, and downstream files start with `Context `{SystemE}.`
- **What theorems mean:** every theorem then holds in every model of the axioms, and `Print Assumptions` on a theorem should list no axioms (classical logic excepted).
- **Why:** a consistency proof is one Coq instance of the class (§6). Global axioms would rule that out later.

### 4.4 How `SystemE_Core.v` is organised
- **Layers:**
  - `ESignature` holds the sorts, relations, magnitude functions and `right_angle`.
  - The rule groups are separate classes: `EConstructions` (20 rules), `EDiagrammatic` (30), `EMetric` (9), `ETransfer` (18; each "if and only if" is split into `_if`/`_onlyif`) and `ESuperposition` (1).
  - `Class SystemE` bundles them all. Field names are LeanEuclid's names in snake_case. Hypotheses are curried, not bundled with ∧.
- **Relations:** `on_line`, `same_side`, `between`, `on_circle`, `inside_circle`, `is_centre`, `intersects_line` (line–line), `intersects_circle` (line–circle), `circles_intersect`.
- **Functions:** `length`, `angle`, `area`. `length` clashes with `List.length` if both are imported.
- **Helper definitions:** `opposite_sides` and `outside_circle`, plus list-based encodings (`avoids`, `line_not_in`, `circle_not_in`) of the paper's "[distinct from …]" clauses.
- **Two paper rules are proved, not assumed:** `pasch_3` (two lines, from Pasch 1) and `between_not_trans` (betweenness 7, from Pasch 3 and same-side 5, via a line through b off the line abcd). The paper notes betweenness 7 is derivable, and Avigad's errata page reports Pasch 3 is (after B. Northrop). Neither derivation uses the other.
- **Derived lemmas:** some paper items follow from the magnitude class, so they are proved lemmas, not axioms. These are metric items 2, 7 and the lower half of 5 (`segment_gte_zero`, `area_gte_zero`, `angle_nonneg`), and the SAS and SSS forms of superposition (`superposition_sas`, `superposition_sss`).
- **Sanity lemmas** (`Module Sanity`) are proved by hand. `Print Assumptions` on them reports *Closed under the global context*: no axioms, and classical logic not needed so far.

### 4.5 Deviations from the printed paper (recorded in `SystemE_Core.v` comments)
These matter for §6. The paper's soundness proof covers the corrected rules, not the misprints.
1. **§3.4 intersection rule 4 is unsound as printed** ("a on *or inside* α …"). Counterexample: two concentric circles, α large and β small. Put a at the common centre and b inside α but outside β. Every hypothesis holds, yet the circles never meet, so as an axiom it would make the system inconsistent. Ours requires a **on** α, as LeanEuclid does. Then β reaches a point of α's rim while missing b, which lies inside α, so neither disc contains the other and the circles must cross. This misprint is **not** on Avigad's errata page.
2. **§3.3 points rule 6** has a typo in its conclusion. Ours follows LeanEuclid's reading.
3. **§3.7 superposition** follows Avigad's published errata (`euclid_notes.htm`, after Cramer & Schüller): the printed SAS rule cannot prove I.4, so both rules are replaced by one combined rule.
4. **The paper's "fresh variables" condition on superposition can't be enforced in Coq;** the rule is an ordinary existential. This is still sound, since copying a triangle is true in every Euclidean plane, but less restrictive than the paper.
5. **§3.6 angle rule 2:** the paper's "a ≠ q" is read as a ≠ b, the same typo LeanEuclid reads that way.
6. **§3.6 angle rule 5 (the parallel postulate) has a misprint:** "a and d are on the same side of **N**", but d lies on N, so the printed rule could never apply. Ours uses **M**, as in the paper's Figure 6 and in LeanEuclid. Found by the audit (`docs/AUDIT.md`), which reports no mismatches and nothing false in the plane. The audit's z3 checks for the angle rules weren't reproducible from its saved scripts (they return "unknown"), but this no longer matters: the analytic model (§6) proves every rule, angle rules included, in Coq.

**Where LeanEuclid differs from the paper:**
- **Kept the paper's version over LeanEuclid's:**
  - metric 4 hypotheses (the paper's are slightly stronger)
  - the same-side 5 formulation
  - the parallel postulate's form (the two are derivable from each other)
  - the superposition statement (LeanEuclid's is stronger)
- **Added two rules LeanEuclid lacks:** intersection rules 2 and 7.
- **Left out LeanEuclid extras that aren't in the paper:**
  - Constructions: `point_between_points_shorter_than`, `extend_point_longer`, `point_on_line_same_side`.
  - Diagrammatic: `intersection_lines_common_point`, `parallel_line_unique` (Playfair), `intersection_symm`, `parallelogram_same_side`.
  - Transfer: `flat_angle_if`/`_onlyif`, `parallelogram_area`, `sum_parallelograms_area`, `rectangle_area`. The last multiplies two lengths, which has no synthetic meaning.
  - **To watch:** if the port needs one of these, prove it as a lemma rather than adding it as an axiom.

### 4.6 Euclid's own postulates and common notions in E
Every one of Euclid's stated postulates and common notions has a counterpart. Some are axioms and some are proved; field and lemma names are from our code. But they are a minority of E's rules (§4.7).

| Euclid | In our system | Form |
|---|---|---|
| Post. 1: a line can be drawn between any two points | `line_from_points` (construction). Its uniqueness, which Euclid assumes silently, is `two_points_determine_line` | axiom |
| Post. 2: a straight line can be extended | the point-extension constructions (`extend_point…`). E's lines are already infinite, while Euclid's "straight lines" are segments | axiom |
| Post. 3: a circle can be drawn with any centre and radius | `circle_from_points`: centre a, through b. Like Euclid's, it is a "collapsing compass" (it can't carry a distance elsewhere); I.2 proves distance transfer, and Prop. 2 in this repo does the same | axiom |
| Post. 4: all right angles are equal | absorbed into the language: there is one constant `right_angle`, and `perpendicular_if`/`_onlyif` link Euclid's Definition I.10 to it | axiom (transfer) |
| Post. 5: the parallel postulate | `lines_intersect`, in Euclid's own form (angles summing to less than two right angles), not Playfair's | axiom (transfer) |
| CN 1: things equal to the same thing are equal | Coq's `=` on magnitudes | built in |
| CN 2: equals added to equals are equal | `+` is a function, so this is just rewriting | built in |
| CN 3: equals subtracted from equals are equal | `madd_cancel_r`/`_l`, proved from the class axioms | lemma |
| CN 4: things that coincide are equal | the superposition rule (and `superposition_sas`/`_sss`), used for I.4 and I.8 | axiom + lemmas |
| CN 5: the whole is greater than the part | `mle_add_r` and "0m < y → x < x + y" for magnitudes; transfer rules turn a diagram "part" (a point between, an angle inside, a sub-triangle) into a `+` | lemma + transfer axioms |
| Definitions | Some become rules: circle (Definition I.15) via the on-circle transfer rules, right angle (I.10), parallel (I.23) as "doesn't intersect". Descriptive ones ("a point is that which has no part") have no formal content; points, lines and circles are simply opaque | mixed |

### 4.7 What E adds that Euclid never stated
Most of E's rules are what Euclid read off the diagram without stating them:
- **Betweenness and order:** 7 rules.
- **Same-side:** 5 rules.
- **Pasch:** 4 rules.
- **Triple incidence:** 3 rules.
- **Circle facts:** for example, that the centre is inside the circle.
- **When lines and circles intersect:** the classic gap is I.1, where Euclid assumes his two circles meet.

This is the diagrammatic layer. E's contribution is making it explicit while keeping proofs shaped like Euclid's. Where Euclid's own argument depends on a diagram fact that is false in some configurations, the formal proof needs an extra case or hypothesis. LeanEuclid's paper (Appendix B) lists the errors they found this way.

**Not carried over:**
- **Zero magnitudes:** E includes 0, Euclid doesn't (§4.2).
- **Finite lines:** Euclid's lines are finite, E's are infinite.
- **Curvilinear angles:** Euclid's horn angles (III.16) are outside E, which handles rectilinear angles only.

### 4.8 Logic
- **Predicates are `Prop`.** Classical logic is allowed, because E is classical: Euclid's proofs case-split on diagram configurations.

---

## 5. Automation: replacing LeanEuclid's `euclid_finish`

### 5.1 What LeanEuclid does, and why it can't be copied directly
- **LeanEuclid:** `euclid_apply` and `euclid_finish` send the proof context plus all of System E's axioms (with real arithmetic and quantifiers) to z3/cvc5, and trust the answer. Its README acknowledges that this breaks soundness.
- **Coq has no trusted equivalent** worth adopting:
  - MirrorSolve (trusted SMT calls) requires Coq 8.15 and is unmaintained.
  - Sniper (makes SMTCoq work on `Prop`) stops at Coq 8.16.
  - Either would mean pinning the project to a 2022-era Coq or keeping a separate sandbox switch.

### 5.2 Measured options (Coq 8.20)

| Tool | Handles | Result |
|---|---|---|
| SMTCoq `verit`/`smt` | equality + integer arithmetic; quantified lemmas passed by name | Works only with `bool` predicates, a `CompDec` instance per sort, and rules written as disjunctions. The same rule written as an implication failed. No reals. |
| itauto (`Cdcl.NOlra`, tactic `smt`) | logic + equality + real arithmetic, fully checked in Coq | Passed betweenness-sum, case-split and Prop. 1 goals on `Prop` predicates. Needs rule instances supplied up front. Its arithmetic is ℝ-only, but itauto accepts any theory tactic, so it can be paired with `mag_linear` instead. |
| CoqHammer `sauto use: rules` | quantified first-order rules, no arithmetic | Passed a goal needing two chained betweenness rules, starting from the raw axioms. |
| CoqHammer `hammer` | selects relevant axioms, sends them to Vampire/E/z3, rebuilds a checked proof with `sauto` | Not tested (needs Vampire or E). Closest in spirit to `euclid_finish`. Diagram reasoning only. |

### 5.3 Chosen architecture
1. **Choose rule instances:** an Ltac2 tactic instantiates the universally quantified diagram and transfer rules on the points, lines and circles in context (v1's "quantifier-grounding" idea), with `sauto use: …` as a fallback.
2. **Magnitudes: `mag_linear`** (built, `src/MagnitudeTactic.v`).
   - **How it works:** it is a Fourier–Motzkin procedure written in Gallina, proved correct once, so its proofs are checked by reflection. Its only steps are scaling a fact by a natural number, adding two facts, cancelling common terms, and "the whole is at least the part". It succeeds when it reaches a strict fact L < 0m.
   - **Handles:** =, <, <=, >, >= in goals and hypotheses; conjunctions; `False`; `~`; `<>` in hypotheses (as a case split); `+`, `0m`, and `mmul` with a literal count. It works across several magnitude types, keeping each type separate.
   - **Gaps:** atoms are matched syntactically, not up to conversion, and it doesn't handle general disjunctions.
   - **Tests:** `tests/MagnitudeTests.v` has 21 goals that must pass and 6 that must fail.
   - **Speed:** about 0.02–0.06 s on 10-atom problems.
   - **Axioms:** its proofs use no axioms at all.
3. **Logic and case splits: `mag_tauto := itauto mag_linear`** (built, `src/MagnitudeItauto.v`). It handles disjunctions and Euclid-style case splits on x < y or x = y. Its proofs depend on Coq's primitive 63-bit integer axioms (`PrimInt63`/`Uint63`), which come from itauto's internal checker. That dependency is harmless, but it is not "no axioms". Inside the plugin, the decidability instances had to be stated at `Type@{Magnitude.u0}` to avoid universe errors.
4. **Later, "z3 finds, Coq checks":** send the context and all axioms to z3 the way LeanEuclid does, but use only the unsat core (the facts z3 needed) to choose rule instances, then replay them through steps 1–3. This gives LeanEuclid's convenience without its soundness hole.

**Rule:** proofs never mention the backend. They call `euclid_apply`/`euclid_finish`-style tactics only, so backends can be swapped without editing any proof.

SMTCoq stays installed but is optional. If it ends up unused, dropping it removes the Coq 8.20 pin and allows moving to Rocq 9.x.

---

## 6. Consistency

**Why it matters.** Coq trusts every axiom. If the axioms contradict each other, `False` is provable and so is every "theorem". Automation will find proofs that go through the contradiction silently. One typo, such as a missing `a ≠ b`, is enough. **Axioms are consistent exactly when they have a model.**

**Three levels of argument:**
1. **Paper.** Avigad, Dean & Mumma prove E sound for ruler-and-compass geometry: every rule holds in the Euclidean plane. This covers our Books I–IV axioms only to the extent that they are a faithful transcription. It does not cover transcription errors, deliberate changes (strictly positive magnitudes), or new axioms (Archimedes for Book V, anything 3D). It also doesn't cover the printed paper's own misprints. Intersection rule 4 is unsound as printed, so the corrections in §4.5 and Avigad's errata page are part of the argument.
2. **Machine-checked model.** Build an instance of `Class SystemE` and prove every field as a lemma. If it compiles, the axioms are consistent relative to Coq itself.
   - **Analytic model:** points as pairs over an ordered field. This is the easiest route. It lives in its own file, and the Book proofs can't see it, because they are written against the abstract class. Coordinates there only show that a model exists; they are never used to prove a proposition.
   - **Synthetic model:** interpret E inside GeoCoq's Tarski axioms (lines as classes of point pairs, segment magnitudes as congruence classes). This shows E is consistent if Tarski's system is, and it is roughly the route of the paper's completeness proof. It is much harder, and area is the obstacle: Tarski's axioms have no area, and GeoCoq support for area is unverified.
3. **Continuous smoke test.** Whenever the axiom files change, try to derive `False` automatically (`hammer`/`sauto`, or z3/Vampire on an SMT-LIB export). Success means a bug, and the proof shows which axioms clash. Failure is only reassurance; no finite model exists, so model finders can't confirm consistency.

**What adds risk:**
- **Definitions add none.** Proportion (Definition V.5), greater ratio (V.7), equimultiples and the `Ratio` setoid are all definitions.
- **Only axioms add risk.** Book V adds one, Archimedes (Definition V.4).
- **Books XI–XIII carry the real risk.** Their 3D axioms are new design with no paper behind them, so a checked model matters most there.

**Status (2026-12-13): done for Books I–IV.** The analytic model in `model/` (Reals allowed only there; never imported by `src/`) builds an instance `R2_SystemE : SystemE` with every one of the 78 rules and 8 magnitude axioms proved true in the coordinate plane. No admits.
- **Theorem:** `SystemE_consistent : ~ (forall H : SystemE, False)` in `model/Consistency.v`.
- **Assumptions:** Coq's three standard real-number axioms (`sig_not_dec`, `sig_forall_dec`, `functional_extensionality_dep`) plus excluded middle. So the axioms are consistent if Coq with classical reals is.
- **Build:** `make model`, about 10 s. Status of every field is in `model/README.md`.
- **Model choices:**
  - Points are pairs of reals. Lines and circles are stored in a standard form, so `=` is plain equality.
  - Angle is the `acos` of the normalised dot product, and degenerate angles are 0.
  - Area is |det|/2, and right_angle is π/2.
  - Superposition is a rotation or reflection plus a translation.
- **Independent cross-check:** a line-by-line audit against the paper (`docs/AUDIT.md`) found no transcription errors. It also found the parallel-postulate misprint (§4.5 item 6).
- **Keep it green:** any change to the axioms must keep `make model` passing. New axioms (arcs, Archimedes, differences, 3D) need the model extended when they're added.

**Plan:**
- **Now:** class-based axioms (§4.3), careful transcription of Books I–IV with LeanEuclid differences documented, and the `False` smoke test.
- **When axioms are added beyond the paper:** build a model. Analytic or Tarski-based is an open decision.

---

## 7. Roadmap across the *Elements* (revised)

**Proof style (unchanged from v1).** Write declarative, Fitch-style scripts: linear `assert (H : …). { … }` blocks and bullets, not proof trees. Constructions are explicit steps; diagram and metric gaps are closed by automation.

| Books | Subject | Faithful strategy |
|---|---|---|
| I | Lines, triangles, parallels, areas | Port LeanEuclid's 48 propositions on top of `Class SystemE`. Diagram gaps via §5.3; metric steps via `mag_linear`. **Gap from I.34 on:** parallelograms and polygon areas. E has areas of triangles only. Define a parallelogram's area as the sum of two triangles, with the diagonal bisecting it proved as I.34, not taken from LeanEuclid's `parallelogram_area`. I.45 also needs finite lists of points ("any rectilinear figure"), and I.46–48 need "square on" (Book II row). |
| II | Geometric algebra | "The rectangle contained by two segments" is an **area built from a constructed figure**, not a product. Define it as the sum of triangles pqr and prs for any rectangle pqrs with those sides. Proving that it is the same for every such rectangle is a theorem (congruence, I.34). Do the same for "the square on a line" (I.46). II.1 is essentially the distributive law, and Euclid proves it by cutting the figure up, so bilinearity must not be assumed. A custom rewriting tactic is allowed after II.1 (§4.1a). **Status: decided, not implemented.** |
| III–IV | Circles, tangents, inscribed figures | Mostly covered by E's circle sort and rules. The paper never discusses arcs, tangents, or any proposition after III.10. **Arcs:** see `docs/ARCS.md`.<br>• **Decided (2026-12-13), provisionally:** a fourth magnitude type `Arc`, in a **separate class** (not in `SystemE`), so Books I–II assume nothing about arcs. Design:, named as `arc α b c p` (the arc of α cut off by chord bc on p's side), plus `circumference α`. Six axioms: symmetry; only the side matters; complement (the two arcs sum to the circumference); positivity; splitting (a point on an arc splits it into a sum); and **superposition for segments of circles** (equal chord triangles give equal arcs), Euclid's own method in III.24. **Implemented (2026-12-14):** `src/Arcs.v` (bundle class `SystemEArcs`), with its model in `model/Arcs.v`.<br>• **What it enables:** proving III.24 and III.26–30 and IV.11, 12, 15, 16 Euclid's way, with Heath's supplements for cases Euclid skips (major arcs in III.26–27, which IV.11 and IV.15 need; diameters in III.28). `mag_linear` works on `Arc` unchanged.<br>• **Consistency:** done. `model/Arcs.v` measures arcs by central angle, and `SystemEArcs_consistent` has the base model's assumptions only.<br>• **Prior art:** an Aug 2026 Lean System E effort ([arXiv:2608.15432](https://arxiv.org/abs/2608.15432)) skipped III.24 and III.26–31 for these same reasons.<br>• **Watch out:** the existing `equal_circles` rule says a centre and radius fix one circle. It is **not** Euclid's Definition III.1 ("equal circles" = equal radii), which needs its own definition.<br>• **Also definable without new axioms:** tangency ("touches" = shares a point but doesn't cross; whether E's rules can prove III.16–19 should be tested early), the angle in a segment, and similar segments.<br>• **Mixed angles** (between a straight line and an arc, Definition III.7) appear only in III.16, where the horn angle is smaller than every acute rectilinear angle, and in the last clause of III.31 (the angle of a segment). Both clauses are left out of scope. If ever added, mixed angles must be a separate magnitude type, because they are non-Archimedean and would contradict Definition V.4 if mixed into `Angle`. |
| V | Eudoxus's proportion | Add the **Archimedean axiom** (Definition V.4). **Define** `a : b :: c : d` by Definition V.5 (for all m, n, m·a compared to n·b matches m·c compared to n·d) and greater ratio by V.7, allowing the two pairs to be of different kinds. Prove Book V by hand; universally quantified multiples are beyond decision procedures. **Only after V.11** (transitivity of proportion) introduce `Ratio` as a setoid of proportional pairs, which v1's uninterpreted `Ratio` sort skipped to. Compounded and duplicate ratio (Definition V.9, VI.23) are defined from proportion. |
| VI | Similar figures | Diagram reasoning as in Book I, plus setoid rewriting with ratios. |
| VII–IX | Number theory | Euclid's numbers are counts of units, with 1 not a number: `nat` with a "≥ 2" condition. Multiplication is repeated addition (VII Definition 15) and number proportion is part/parts (VII Definition 20). `lia`, `ring` and library gcd/prime lemmas are used only after the propositions that justify them (§4.1). |
| X | Incommensurables | **No irrational numbers.** Book X is about magnitudes and adds almost no axioms.<br>• **Definitions:** commensurable (X Definition 1) is a definition, `exists u m n, a = mmul m u /\ b = mmul n u`. "Commensurable in square" (X Definition 2) uses the square-on-a-line area from Book II.<br>• **Rational and irrational are relative to an assigned line,** a fixed `Segment` parameter. Euclid's "rational" (*rhetos*) includes lines commensurable only in square, so a line √2 times the assigned line is "rational" for him. Using modern irrationals would contradict his definitions.<br>• **The 13 classes** (medial, binomial, apotome, …) are definitions built from these, squares, rectangles and application of areas (VI.28–29).<br>• **Key results:** X.1 (from the Archimedean axiom); X.2–3 (repeated subtraction; needs the difference requirement, §4.2); X.5–8 (commensurable means in the ratio of a number to a number); X.9 (squares in the ratio of square numbers). With Book VIII, these give the incommensurability of the side and diagonal of a square (Heath's appendix proposition 117).<br>• **Book XIII depends on Book X** (for example XIII.11). |
| XI–XIII | Solids | **New axiom design.** System E has no 3D. **Researched: `docs/SOLIDS.md`, sketch `drafts/solids_sketch.v` (compiles).**<br>• **Recommended design:**<br>&nbsp;&nbsp;– A space layer whose sorts are points, lines, planes and circles in space. E's relations and its length, angle and area are declared once there.<br>&nbsp;&nbsp;– Each plane's System E is a *definition*, with the same Segment/Angle/Area types for every plane, so Books I–VI apply in every plane and lengths compare across planes.<br>&nbsp;&nbsp;– Planar superposition is proved from one spatial "copy a triangle into any plane" rule.<br>&nbsp;&nbsp;– Spheres are a definition, and "a central plane section is a circle" is a theorem.<br>• **Size:** 4 fields (E holds in every plane) + 20 new: 12 incidence/dimension (Hilbert I,3–7), 2 cross-plane, and 6 pyramid-volume including XI Definition 10 restricted to pyramids. Curved figures (XII.2, XII.10–15) need about 16 more. Volume needs its own Archimedes (Hilbert's third problem).<br>• **Coverage:** about 22 of XI.1–39 go through as Euclid proves them; about 13 need supplements.<br>• **Hardest open problems:** sphere volume (XII.17–18, plus a continuity assumption in XII.18); whether prism volumes are independent of how the prism is cut up; fourth proportionals (XII.2, 5, 11, 12, 18); a tactic for coplanarity bookkeeping.<br>• **Model:** an R³ instance that carries `R2_SystemE` onto each plane; volume is |det|/6, plus a Cayley–Menger step. Only the sphere layer needs measure theory.<br>• **Earlier notes, still valid:**<br>• **Needed:** a `Plane` sort, an axiom limiting space to three dimensions (XI.3), spheres, and a `Volume` magnitude type.<br>• **Proposal:** one `SystemE` instance per plane, sharing Segment/Angle/Area, so Books I–VI apply in every plane.<br>• **Watch out:** "equal and similar solids" (XI Definition 10) only works for convex solids, and in space "parallel" means more than "don't meet" (skew lines).<br>• **Book XII:** exhaustion uses X.1, with no limits. Curved areas (circles, circle segments) go into the existing `Area` type, because XII.2 compares circles with polygons. The consistency model then needs π, so it must be built over the reals. Euclid's exhaustion proofs assume fourth proportionals exist for areas; either rework them with V Definition 7 or add that as an explicit axiom. |

---

## 8. Multi-agent workflow (revised gates)

Roles are as in v1: Claude designs signatures, tactics and proof skeletons (with `admit.` milestones); worker models fill in `admit`s.

Every edit must pass all of these before it's accepted:
1. `cd ~/code/euclidrocq && eval $(opam env --switch=rocq-euclid --set-switch) && make`, **always run under a memory cap** (see the box below).
2. **No anachronistic numbers in geometry:** `grep -rnE 'Reals|Lra|R_scope|Rplus|QArith|Q_scope|ZArith|Z_scope|Add (Ring|Field)' src/` returns nothing. `lia` and `ring` on `nat` are allowed (§4.1).
3. **No new axioms:** `Print Assumptions` on changed theorems lists no axioms beyond the `SystemE` context, classical logic, and (only where `mag_tauto`/itauto is used) the `PrimInt63`/`Uint63` primitive-integer axioms.
4. **No `admit`/`Admitted`** in files marked complete.
5. **If axiom files changed:** run the `False` smoke test (§6).

**Memory cap (added 2026-12-13).** Never run `coqc` or `make` uncapped. An uncapped run on a Prop. 11 draft nearly exhausted the machine's 31 GB. The likely cause: `mag_linear`'s Fourier–Motzkin elimination can grow exponentially on large contexts. Use:

```
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 timeout 600 coqc ...
```

Wrappers in the repo: `tools/capped.sh <cmd>` (4 GB / 10 min per command, inside the 10 GB slice `euclidrocq.slice`) and `tools/capped_make.sh [target]` (lock, `make -j4`, each `coqc` capped via `COQC=tools/capped.sh coqc`). See CLAUDE.md rules 1 and 7.

When several agents share the tree, wrap every full `make` in `flock` on a single lock file, so only one build runs at a time. If a proof step hits the cap, break it into smaller steps (`euclid_assert` the intermediate fact, `euclid_apply` the specific rule); never raise the cap. Peak for Prop. 11 is about 650 MB. `make TIMED=1` doesn't work on this machine (no `/usr/bin/time`).

**Learning plan (v1 §6.2), revised.** Days 1–7 are unchanged: Software Foundations Vol. 1, Chapters 1–6, then decision tactics. Week 2 now targets Book I Props. 1–5 on the new class-based core using `euclid_finish` and `mag_linear`, not the old ℝ draft.

---

## 9. Status & next steps

**As of 2026-12-14** (verified: clean capped `make`, every gate in §8 passes):

| Piece | Status |
|---|---|
| `Class SystemE`, Books I–IV rules | Done. 78 rule fields plus derived lemmas; deviations listed in §4.5 |
| `mag_linear`, `mag_tauto` | Done. `tests/MagnitudeTests.v` and `tests/MagnitudeItautoTests.v` pass. **2026-12-13:** `fm` (in `MagnitudeTactic.v`) now drops duplicate constraints after each elimination and gives up when a step would exceed `fm_budget` (3000) constraints. Giving up just means "not proved", so this is sound, and a blowup now fails fast instead of eating RAM. The full build was unaffected |
| `euclid_intros` / `euclid_apply` / `euclid_finish` / `euclid_cases` | First version in `src/Tactics.v`; `tests/TacticsTests.v` passes |
| Book I | **Props. 1–48 proved (all of Book I)** (2026-12-14), with LeanEuclid's variants (1′, 2′, 5′, 9′, 11′–11‴, 22′/22″, 23′, 29′–29′′′′′). Each file's header lists the steps LeanEuclid's SMT `euclid_finish` found on its own that had to be written out here. Every theorem reports *Closed under the global context*: no axioms, no classical logic. No LeanEuclid extra axiom is used: `extend_point_longer` and I.3 shortcuts are replaced by Euclid's circle-and-line constructions (I.16, 20, 22, 24). **Playfair is not used:** `parallel_transversal_meets` (`Book1_Prop30.v`) says a line through a point of L, other than L, meets every parallel of L; it is proved from Post. 5 (`lines_intersect`) and I.29. Statement deviations: Prop. 2′ splits on `point_eq_dec`; Prop. 14 argues by contradiction on `area b c d = 0m`; **I.23/23′ add `CD <> CE`** (the given angle is not straight). That is Euclid's Def. I.8, and E cannot fix the size of a straight angle without LeanEuclid's banned `flat_angle` axioms, so 23′ concludes `same_side f x AB`. `euclid_cases` also splits a known `A \/ B`. Full rebuild about 7.5 min. **I.34** (`Book1_Prop34.v`): LeanEuclid's statements unchanged. Bridge lemmas `fp_facts`, `fp_diag_bc`/`fp_diag_ad`, `fp_diag_cross`, `fp_intro` (proved from `Polygon.v`) replace LeanEuclid's `parallelogram_same_side`. Euclid's reading: `pgram_bisect` and `pgram_area_is_twice`. **Tactics (with I.34):** `euclid_intros` unfolds the parallelogram/quadrilateral definitions; `euclid_normalize_area` makes a triangle with a repeated vertex 0m and identifies vertex orders. Props. 17–33 are about 5% slower; a full Book I rebuild is about 6.5 min. **I.35–41** (2026-12-14): statements as LeanEuclid's; all closed. I.35's area step is Euclid's own (six `sum_areas_if`); 35′ via `p35_core`. Playfair-free via `parallel_transversal_meets`. Fixes needed vs the drafts: I.35 `p35_core` moved I.29⁗ into the branches and proved `between e d f` (pasch_4, pigeonhole, lengths); I.37′ added `not_intersects_sym`. **Gotcha:** `euclid_cases (A \/ B \/ C)` makes only two goals (A, and B \/ C), so nest it. **I.42–43** done 2026-12-15. **I.44–45** done 2026-12-15. **I.46–48** done 2026-12-15: **Book I complete** |
| Consistency smoke test | `make smoke` (about 1 min). Four realisable configurations, four engines each, every attempt wrapped in `Fail`, with positive controls first |
| **Consistency proof** | **Done.** `make model` builds `R2_SystemE : SystemE` and `SystemE_consistent` (§6). Audit: `docs/AUDIT.md` |
| Polygon areas (`src/Polygon.v`) | Done. LeanEuclid's `parallelogram_area` and `sum_parallelograms_area` axioms are now **theorems** from E's rules. Polygon area is a relation, with uniqueness proved only for convex quadrilaterals. "The diagonal bisects it" is left for I.34 |
| **Book V** (`src/BookV/`) | **V.1–25 done**, plus porisms. New classes `MagnitudeDiff` and `Archimedean` (both in the model: `model/BookV.v`). Trichotomy of ratios is proved. V.5 and V.18 use Joyce's proofs, which avoid "an n-th part" and "a fourth proportional" existing. `Ratio` setoid after V.11. No axioms, except `ratio_trichotomy` (classic; the constructive `ratio_trichotomy_nn` is also available) |
| **Books VII–IX** (`src/Numbers/`) | **All of Book VII**, VIII.14–17, IX.13/35 (powers of 2), IX.20, IX.36. `times` is repeated addition. Library `*`/`lia`/`ring` are used only after `times_is_mul`, which is justified by VII.5, VII.7 and VII.16. No library gcd/prime lemmas. No axioms. Gaps repaired: the Definition 20 reading, number versions of V.7/9/11, VII.20, VII.21 |
| 3D design | Researched (`docs/SOLIDS.md`); not implemented (needs Books I–VI first) |
| Arcs | **Done** (2026-12-14). `src/Arcs.v`: separate classes `EArcSig`/`EArcs` and the bundle `SystemEArcs` (Book III files use `` Context `{SystemE} `{!SystemEArcs} ``); axioms A1–A6 as in `docs/ARCS.md` §6.1; definitions `chord`, `eq_circles` (Def. III.1), `stands_on`, `similar_segments`, `semicircle`. `model/Arcs.v`: all six axioms proved in R² (`make model`). `tests/ArcsTests.v` passes. **Open for Book III:** whether A5's converse follows for non-diameter chords (ARCS.md §9 Q1); `euclid_finish` hints for A2/A5; the smoke test doesn't cover arcs; the arc-length second model (ARCS.md §7.2, showing arcs of unequal circles are incomparable) isn't built; move `remaining_circumference` and `arc_part_lt` out of the tests when needed |
| Rectilinear figures (for I.45) | **Done** (`src/Figures.v`, `tests/FiguresTests.v`; no axioms). A figure is a cyclic list of points. `dissected ps T` cuts it into triangles along diagonals; each cut's line must strictly separate the two sides, so the figure may be non-convex. Area is relative to a cutting (`figure_area_via`). It is proved to be the same for every cutting only for triangles and quadrilaterals (`quad_figure_area_unique`). **Open, by decision (2026-12-14): 5 or more vertices.** I.45 does not need it, because it works per given cutting. If a later proof does need it: cuttings use only diagonals, so any two are connected by quadrilateral flips (Hurtado–Noy–Urrutia), and each flip preserves area by the quadrilateral case. The convex case is much easier. Overlap: `Polygon.v` §6 (convex fans) could later be retired in favour of `Figures.v` |
| Books VIII–IX, rest | **Done** (2026-12-15): `BookVIII_01_13.v`, `BookVIII_18_27.v`, `BookIX_01_19.v`, `BookIX_21_35.v` (IX.21–35: even/odd, IX.32–34 even-times-even/odd, IX.35 for any continued proportion). No axioms. Coq 8.20 note: `Nat.mul_lt_mono_pos_r` is an iff |

**How the tactics work (`src/Tactics.v` header has details):**
- **`euclid_apply t`:** applies a rule or proposition forwards. Objects you leave out are found by matching hypotheses, side conditions are proved by `euclid_finish`, and the conclusion's existentials and conjunctions are destructed into named hypotheses.
- **`euclid_finish`:**
  1. unfolds definitions and splits conjunctions
  2. substitutes point equations
  3. applies a fixed set of rules (betweenness, distinctness, circle radius and inside) until nothing new appears
  4. normalises `ab`/`ba`
  5. tries, in order: `mag_linear` → `solve [eauto with euclid]` → `congruence` → `mag_tauto`

**Known limits:**
- Only a few rules are applied automatically. Area vertex orders and degenerate triangles are normalised (`euclid_normalize_area`); angle symmetries, Pasch and triple incidence are reached only through a shallow `eauto`.
- There are no case splits over diagram configurations.
- Equality of lines and circles goes no further than `congruence`.
- There is no z3 unsat-core step yet.

**Conventions:**
- **Hints:** rules are class fields, so hints must be `Hint Extern … => simple eapply rule`. A plain `Hint Resolve` leaves the instance unsolved.
- **Failing loudly:** any backend must fail rather than leave goals. Bare `eauto` "succeeds" without proving anything.

**Research notes** (findings folded into §4.1, §4.1a and §7):
- `docs/ARCS.md`: how to add arcs (III.24–30, Book IV, VI.33).
- `docs/SOLIDS.md`: the 3D design for Books XI–XIII (§7).
- `docs/COVERAGE.md`: a map of every concept in all 13 books against what the system has, with the shortcut list extended (§4.1a).

**Next:**
1. ~~Port Props. 4–43.~~ Done (I.44/45 2026-12-15: `proposition_45_figure` is Euclid's general statement over a Figures.v cutting; `Book1_Prop44.v` builds in about 4 min. I.42/43: `Book1_Extend.v` has `extend_by`, `lay_off_on_ray`, `ray_same_side`; `Tactics.v` has `euclid_apply … as` up to 8 names and `exists_point_off_line`). **Book I complete.** I.46–48 (2026-12-15): `Squares.v` has relational `square`/`sq_on` with `sq_on_exists`, `sq_on_unique`, `sq_on_sym`, `sq_on_eq` (equal sides ⇒ equal squares) and `sq_on_inj` (converse; Euclid assumes both silently). I.47: `proposition_47_tri` (explicit squares, triangle sums) and `proposition_47` (A1 = A2 + A3); `rectangle_area` dropped. I.48 is the `sq_on` converse. Materials:
   - `docs/PLAN_I34_48.md`: per-proposition plan and design decisions D1–D7. Its author worked Euclid's proofs from memory; the I.34 agent confirmed the diagram steps it worked through.
   - The I.35–41 drafts landed in `src/` and were removed (see git commit f8865e8 for them).
   - Notes from the I.34 agent:
     - **I.35:** Euclid's area steps (six `sum_areas_if`, two `pasch_4` facts, `area_congruence`); 35′ by cases e = a / `p35_core` / swapped via `triple_incidence_2`.
     - **I.36:** via 36′.
     - **I.37–38:** `parallel_transversal_meets` and Polygon's `parallel_off`, `same_side_of_parallel`, `not_intersects_sym`.
     - **I.39–40:** one argument via `p39_same_point`.
     - **Before I.42**, add to `Tactics.v`: `euclid_apply … as` with 5–8 names, and a lemma `exists_point_off_line`. Each means a full rebuild.
     - **Helper `extend_by`:** I.2′, a circle and `intersection_circle_line_extending_points`, replacing `extend_point_longer` + I.3 in 42″, 46 and 48.
     - **I.42–45:** take `D12 <> D23` (a genuine angle) instead of 0 < ∠ < 2R, as in I.23.
   - **I.46–48:** new `src/Squares.v` (plan D5).
1a. Before I.34: parallelogram area as two triangles, with I.34 proved (§7, Book I row). Before I.45: finite lists of points.
2. Widen `euclid_finish`'s automatic rules as propositions demand them.
3. Write a LeanEuclid→Coq translation guide for worker agents.
4. ~~Build a model (§6).~~ Done: the analytic model. A Tarski-based (synthetic) model remains optional.
Gate addition: **any change to `src/SystemE_Core.v` must keep `make model` green.**
5. Before Book V: add the difference requirement and the Archimedean axiom (§4.2), and prove that segments, angles and areas satisfy the difference requirement.
6. Before Book II: define the rectangle contained by two lines and the square on a line, and prove they are well-defined (§7).

---

## Sources
- Avigad, Dean, Mumma, [A formal system for Euclid's Elements](https://www.andrew.cmu.edu/user/avigad/Papers/formal_system_for_euclids_elements.pdf) (2009), especially §3.5 and §5
- Murphy, Yang et al., [Autoformalizing Euclidean Geometry](https://arxiv.org/abs/2405.17216) (ICML 2024) and [LeanEuclid](https://github.com/loganrjmurphy/LeanEuclid)
- Beeson, Narboux, Wiedijk, [Proof-checking Euclid](https://arxiv.org/abs/1710.00787) (GeoCoq, Book I in Coq)
- [SMTCoq](https://smtcoq.github.io), [itauto](https://gitlab.inria.fr/fbesson/itauto), [CoqHammer](https://coqhammer.github.io), [MirrorSolve](https://github.com/jsarracino/mirrorsolve), [Sniper](https://github.com/smtcoq/sniper)
