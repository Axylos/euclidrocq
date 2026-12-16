(** Tests for [euclid_apply] / [euclid_finish].
    Compile: coqc -Q src SystemE tests/TacticsTests.v *)
From SystemE Require Import Tactics Polygon.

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

(** Area normalisation: the six orders of a triangle are one atom. *)
Goal forall (a b c d : Point),
  area a b c = area c d a -> area c b a = area a d c.
Proof. euclid_finish. Qed.

Goal forall (a b c : Point),
  area a b c + area b c a = area c a b + area a c b.
Proof. euclid_finish. Qed.

(** Triangles with two equal vertices have area 0. *)
Goal forall (a b : Point), area a b a + area b a a = 0m.
Proof. euclid_finish. Qed.

(** Area normalisation does not prove false things. *)
Goal forall (a b c d : Point), area a b c = area a b d.
Proof. Fail euclid_finish. Abort.

(** LeanEuclid's formParallelogram is unfolded by [euclid_intros]. *)
Goal forall (a b c d : Point) (AB CD AC BD : Line),
  form_parallelogram a b c d AB CD AC BD -> same_side c a BD /\ b <> d.
Proof. euclid_finish. Qed.

Goal forall (a b c d : Point) (AB CD AC BD : Line),
  on_line a AB /\ on_line b AB /\ on_line c CD /\ on_line d CD /\
  on_line a AC /\ on_line c AC /\ on_line b BD /\ on_line d BD /\ b <> d /\
  same_side a c BD /\ ~ intersects_line AB CD /\ ~ intersects_line AC BD ->
  form_parallelogram a b c d AB CD AC BD.
Proof. euclid_finish. Qed.
(** [euclid_apply ... as] with up to eight names. *)
Goal forall (P : Point -> Point -> Point -> Point -> Point -> Point -> Point ->
    Point -> Prop),
  (exists a b c d e f g h, P a b c d e f g h) -> exists a b c d e f g h, P a b c d e f g h.
Proof.
  intros P HP.
  euclid_apply HP as a b c d e f g h.
  exists a, b, c, d, e, f, g, h. assumption.
Qed.

Goal forall (P : Point -> Point -> Point -> Point -> Point -> Prop),
  (exists a b c d e, P a b c d e) -> exists a b c d e, P a b c d e.
Proof.
  intros P HP.
  euclid_apply HP as a b c d e.
  exists a, b, c, d, e. assumption.
Qed.

(** A point off any line. *)
Goal forall (L : Line), exists p, ~ on_line p L.
Proof.
  intros L. euclid_apply (exists_point_off_line L) as p. exists p. euclid_finish.
Qed.
End T.
