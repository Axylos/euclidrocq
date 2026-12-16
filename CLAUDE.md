# euclidrocq: Euclid's *Elements* in Coq, on System E

A faithful, synthetic formalization of Euclid in Coq 8.20.1 (opam switch `rocq-euclid`). The axioms are Avigad–Dean–Mumma's System E, stored as type-class fields in `src/SystemE_Core.v`. Book I is ported step for step from LeanEuclid, and a pinned checkout of it is at `~/code/LeanEuclid` (commit 33a72c0). It is a git repo (branch `main`); commit after each piece lands, and still back up files before large edits.

**Read `docs/HANDOFF.md` first** (§4 design, §4.1a shortcuts rule, §8 gates, §9 status and next steps). This file is the short version.

## Hard rules

1. **Always run Coq under a memory cap.** An uncapped `coqc` once nearly took down the user's 31 GB machine (`mag_linear`'s Fourier–Motzkin can blow up).
   - `tools/capped.sh coqc -Q src SystemE file.v` caps a single run at 4 GB RAM, no swap, 10-minute timeout.
   - `tools/capped_make.sh [target]` runs `make` under the cap and a lock. Use it for every build. A full build takes about 7.5 minutes.
   - Never raise the cap. If a step hits it, break it up: `euclid_assert` intermediate facts, or `euclid_apply` the specific rule.
   - `make TIMED=1` is broken on this machine (no `/usr/bin/time`).
2. **No new axioms.**
   - Never add fields to `src/SystemE_Core.v`. If one seems missing or wrong, stop and ask the user.
   - Every theorem's `Print Assumptions` must say "Closed under the global context". Classical logic is allowed only with a written justification; `BookV`'s `ratio_trichotomy` is the one current use.
   - No `admit`/`Admitted` in `src/`.
3. **Banned LeanEuclid extras** (not in System E): `parallel_line_unique` (Playfair), `intersection_symm`, `parallelogram_area`, `sum_parallelograms_area`, `rectangle_area`, `flat_angle_*`, `extend_point_longer`, `point_on_line_same_side`, `intersection_lines_common_point`, `parallelogram_same_side`.
   - Prove what you need from E's rules instead. Already proved:
     - `point_between_points_shorter_than` (`Book1_Prop5.v`);
     - `parallel_transversal_meets` (`Book1_Prop30.v`), the Playfair-free replacement;
     - `Polygon.v` theorems for the parallelogram-area facts.
   - LeanEuclid's SMT `euclid_finish` **silently uses these banned axioms** (Meta/Smt/EuclidTheory.lean). So a one-line Lean step may need real work here.
4. **No reals or rationals in `src/`** (`grep -rnE 'Reals|Lra|R_scope|QArith|ZArith' src/` must be empty). Reals live only in `model/`, the consistency model. `lia`/`ring` on `nat` are fine in `src/Numbers/` after `times_is_mul`.
5. **Proof style for Euclid's propositions.**
   - Use only `euclid_intros`, `euclid_apply … as …`, `euclid_have`, `euclid_assert`, `euclid_finish`, `euclid_cases`, `euclid_by_contra` and `exists`. No backend tactic names.
   - Each `Book1_PropNN.v` has a header with:
     - Euclid's enunciation;
     - "Port of LeanEuclid's Book/PropNN.lean, step for step";
     - the extra steps LeanEuclid's SMT found by itself;
     - any deviation from LeanEuclid, with the reason.
   - Supporting files (`Polygon.v`, `Figures.v`) may use plain tactics, because they need list induction.
   - **Be constructive.** `euclid_cases` splits on point equality, `<` on magnitudes, a known `A \/ B`, or anything when the goal is `False`. `euclid_by_contra` works on point and magnitude equations. For line equality, argue via `area … = 0m` (see `Book1_Prop14.v`).
6. **Statement deviations from LeanEuclid are allowed only to match Euclid's own definitions**, and must be documented. Example: I.23 adds `CD <> CE`, since Def. I.8 excludes straight angles.
7. **User preference: one implementation agent at a time.** Research, planning and review subagents can run alongside it. Each agent gets an explicit list of files it owns and must use the capped wrappers.

## Status (2026-12-14)

| Area | State |
|---|---|
| System E core, tactics, `mag_linear` | Done. `fm` has a 3000-constraint budget and drops duplicates |
| Consistency | `make model` (R² model); `make smoke` |
| **Book I** | **All of Book I (I.1–I.48) proved**, with variants (I.42–45 take `D12 <> D23`; I.47/48 are stated with `sq_on` from `src/Squares.v`) |
| Polygons / rectilinear figures | `src/Polygon.v`, `src/Figures.v`. Area uniqueness is proved only for 3–4 vertices; 5+ is deliberately left open (De Zolt; not needed for I.45) |
| Arcs (for Book III) | `src/Arcs.v` (separate class `SystemEArcs`) plus `model/Arcs.v`; design in `docs/ARCS.md` |
| Book V | V.1–25 done (`src/BookV/`) |
| Books VII–IX | All of VII; VIII.1–27; IX.1–20 and IX.36. **`src/Numbers/BookIX_21_35.v` is unfinished**: it doesn't compile and isn't in `_CoqProject` |
| Solids (XI–XIII) | Design only (`docs/SOLIDS.md`) |

## Next steps, in order

1. ~~Book I~~ done (2026-12-15).
   - Plan: `docs/PLAN_I34_48.md`, with per-proposition replacements for the banned axioms and design decisions D1–D7.
   - I.35–41 landed from `drafts/book1_35_41/`. `euclid_cases (A \/ B \/ C)` gives only two goals; nest it.
   - The previous agent's notes are in HANDOFF §9 "Next" item 1. Key points:
     - Before I.42, add `euclid_apply … as` with 5–8 names and a lemma `exists_point_off_line` to `Tactics.v`. Each `Tactics.v` change means a full rebuild.
     - Add a helper `extend_by` that replaces `extend_point_longer`.
     - I.42–45 take `D12 <> D23`.
     - I.46–48 need a new `src/Squares.v`.
   - Expect I.35, I.43–45 and I.47 to be the hardest. Their goals have many triangle areas, so keep steps small (memory cap).
   - Append new files to `_CoqProject` after the last Book1 line, then run `coq_makefile -f _CoqProject -o Makefile`.
2. **Next: finish `BookIX_21_35.v`** (IX.21–35, even and odd), then register it in `_CoqProject` among the `src/Numbers/` lines.
3. Then, from HANDOFF §7: Book II (rectangle contained by two lines, square on a line, proved well-defined via I.34/I.46), Book III with arcs, and so on.

## After each change (gates)

- `tools/capped_make.sh` passes.
- The tests compile: `tools/capped.sh coqc -Q src SystemE tests/X.v`, for `TacticsTests`, `PolygonTests`, `FiguresTests` and `ArcsTests`.
- No `admit` in `src/`.
- `Print Assumptions` shows no axioms.
- If an axiom file or `model/` changed, `tools/capped_make.sh model` passes too.
- Update the HANDOFF §9 status when a piece lands.
