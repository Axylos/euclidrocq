(** Tests for [euclid_apply] / [euclid_finish].
    Compile: coqc -Q src SystemE tests/TacticsTests.v *)
From SystemE Require Import Tactics.

Section T.
Context `{SystemE}.
Open Scope mag_scope.

(** A side condition that does not follow is not discharged. *)
Goal forall a b : Point, exists α, is_centre a α.
Proof.
  intros.
  Fail euclid_apply (circle_from_points a b) as α.
Abort.

(** Omitted object arguments are found by matching hypotheses, with
    backtracking over the choice (two circles centred at a). *)
Goal forall (a b c d : Point) (α β : Circle),
  is_centre a α -> on_circle b α -> is_centre a β -> on_circle c β ->
  on_circle d β -> length a d = length a c.
Proof.
  intros.
  euclid_apply (point_on_circle_onlyif a c d).
  assumption.
Qed.

(** An object argument that nothing determines is an error. *)
Goal forall (a : Point), True.
Proof.
  intros.
  Fail euclid_apply (center_inside_circle a).
Abort.

(** [euclid_finish]: betweenness + circle transfer + linear magnitudes. *)
Goal forall (a b c d : Point) (α : Circle),
  is_centre a α -> on_circle b α -> between a d b -> inside_circle d α.
Proof. euclid_finish. Qed.

(** [euclid_finish] does not prove false things. *)
Goal forall (a b : Point), length a b < length b a.
Proof. Fail euclid_finish. Abort.

(** [euclid_cases (A \/ B)] splits a disjunctive hypothesis. *)
Goal forall (a b : Point), a = b \/ b = a -> length a b = 0m.
Proof.
  intros a b Hd.
  euclid_cases (a = b \/ b = a).
  - euclid_finish.
  - euclid_finish.
Qed.

End T.
