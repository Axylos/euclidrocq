(** * ConsistencySmoke.v: try to derive False from System E (HANDOFF §6)

    README.
    Run after every change to the axiom files (src/SystemE_Core.v,
    src/Magnitude.v):
        coqc -Q src SystemE tests/ConsistencySmoke.v
    (or [make smoke], see Makefile.local).  Expected runtime: well under
    a minute.

    Every attempt below is wrapped in [Fail Timeout n ...], so this file
    COMPILES IFF EVERY ATTEMPT FAILS.  If it stops compiling with
    "The command has not failed!", automation found a proof of [False]
    from the rules of [SystemE] (in a configuration that is realisable in
    the Euclidean plane): an axiom is mistranscribed.  Replace the [Fail]
    by [Show Proof] / [Print] to see which rules clash.

    PASSING IS ONLY REASSURANCE, NOT A CONSISTENCY PROOF.  The searches are
    bounded (depth and time); E has no finite models, so failure to find a
    contradiction says nothing definitive.  A real consistency argument
    is a model, i.e. an instance of [SystemE] (HANDOFF §6, level 2).

    Design:
      - Configurations: (C0) arbitrary objects with no hypotheses;
        (C1) a segment ab on L, a point c off L, the circle with centre a
        through b; (C2) b between a and c on L, d off L;
        (C3) the full Prop. I.1 figure, built with the construction rules.
        Each is satisfiable in R², so deriving False in it is a bug.
      - Engines: CoqHammer's [sauto] with rule groups as hints
        (diagrammatic; metric + transfer; all of them), and the project's
        own [euclid_finish] (grounding + mag_linear + eauto).
      - Each attempt gets a few seconds ([Timeout]).
      - Positive controls: since [Fail] also swallows errors that have
        nothing to do with the search (a misspelt hint, a tactic that
        no longer parses), each engine is first shown to prove some TRUE
        consequence of the configuration, outside [Fail]. *)

From Hammer Require Import Tactics.
From SystemE Require Import Tactics.

Section Smoke.
Context `{SystemE}.
Open Scope mag_scope.

(** Rule groups, as [sauto] hint lists.  The generic [Magnitude] fields
    (mlt_trans, ...) are left out: quantified over every magnitude type,
    they swamp [sauto]'s search (measured: the positive controls then time
    out).  Linear magnitude reasoning is covered by the [euclid_finish]
    attempts, which use the decision procedure [mag_linear]. *)
Ltac diag_rules := sauto use: two_points_determine_line, centre_unique,
  center_inside_circle, inside_not_on_circle, between_symm,
  between_same_line_out, between_same_line_in, between_trans_in,
  between_trans_out, between_points, between_not_trans, same_side_rfl,
  same_side_symm, same_side_not_on_line, same_side_trans,
  same_side_pigeon_hole, pasch_1, pasch_2, pasch_3, pasch_4,
  triple_incidence_1, triple_incidence_2, triple_incidence_3,
  circle_line_intersections, circle_points_between, circle_points_extend,
  circles_intersections_diff_side, intersection_lines_opposing,
  intersection_circle_line_1, intersection_circle_line_2,
  intersection_circle_circle_1, intersection_circle_circle_2.

Ltac metric_rules := sauto use: zero_segment_if, zero_segment_onlyif,
  segment_symmetric, angle_symm, angle_range, degenerated_area,
  area_symm_1, area_symm_2, area_congruence, between_if, equal_circles,
  point_on_circle_if, point_on_circle_onlyif, point_in_circle_if,
  point_in_circle_onlyif, degenerated_angle_if, degenerated_angle_onlyif,
  sum_angles_if, sum_angles_onlyif, perpendicular_if, perpendicular_onlyif,
  equal_angles, lines_intersect, degenerated_area_if,
  degenerated_area_onlyif, sum_areas_if, sum_areas_onlyif.

Ltac all_rules := sauto use: zero_segment_if, zero_segment_onlyif,
  segment_symmetric, between_if, point_on_circle_onlyif,
  point_in_circle_onlyif, point_in_circle_if, degenerated_angle_if,
  degenerated_area_onlyif, sum_areas_if, center_inside_circle,
  inside_not_on_circle, between_symm, between_same_line_in,
  between_same_line_out, same_side_symm, same_side_not_on_line, pasch_1,
  pasch_2, pasch_3, circle_line_intersections, circle_points_between,
  intersection_circle_line_2.

(** (C0) arbitrary objects. *)
Goal forall (a b c d : Point) (L M : Line) (α β : Circle), False.
Proof.
  intros.
  Fail Timeout 5 diag_rules.
  Fail Timeout 5 metric_rules.
  Fail Timeout 5 all_rules.
  Fail Timeout 5 euclid_finish.
Abort.

(** (C1) segment ab on L, c off L, circle α with centre a through b. *)
Goal forall (a b c : Point) (L : Line) (α : Circle),
  on_line a L -> on_line b L -> a <> b -> ~ on_line c L ->
  is_centre a α -> on_circle b α -> False.
Proof.
  intros.
  Fail Timeout 5 diag_rules.
  Fail Timeout 5 metric_rules.
  Fail Timeout 5 all_rules.
  Fail Timeout 5 euclid_finish.
Abort.

(** Positive controls: the engines do work. *)
Goal forall (a b c : Point) (L : Line),
  on_line a L -> on_line c L -> between a b c -> on_line b L /\ a <> b.
Proof. intros. Timeout 5 split; diag_rules. Qed.

Goal forall (a b c : Point) (α : Circle),
  is_centre a α -> on_circle b α -> on_circle c α -> length a c = length a b.
Proof. intros. Timeout 5 metric_rules. Qed.

Goal forall (a b c : Point) (α : Circle),
  is_centre a α -> on_circle b α -> on_circle c α ->
  length a c = length a b /\ ~ on_circle a α.
Proof. intros. Timeout 5 all_rules. Qed.

Goal forall (a b c : Point),
  between a b c -> length a b < length a c.
Proof. Timeout 5 euclid_finish. Qed.

(** (C2) b between a and c on L, d off L. *)
Goal forall (a b c d : Point) (L : Line),
  on_line a L -> on_line c L -> between a b c -> ~ on_line d L -> False.
Proof.
  intros.
  Fail Timeout 5 diag_rules.
  Fail Timeout 5 metric_rules.
  Fail Timeout 5 all_rules.
  Fail Timeout 5 euclid_finish.
Abort.

(** (C3) the figure of Prop. I.1, built with construction rules. *)
Goal forall (a b : Point) (L : Line),
  on_line a L -> on_line b L -> a <> b -> False.
Proof.
  euclid_intros.
  euclid_apply (circle_from_points a b) as α.
  euclid_apply (circle_from_points b a) as β.
  euclid_apply (intersections_circles α β) as c d.
  euclid_apply (exists_point_between_points_not_on_line L a b nil nil nil) as e.
  Fail Timeout 5 diag_rules.
  Fail Timeout 5 metric_rules.
  Fail Timeout 5 all_rules.
  Fail Timeout 5 euclid_finish.
Abort.

End Smoke.
