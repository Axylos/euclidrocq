(** Sanity tests for src/Arcs.v.
    Compile: coqc -Q src SystemE tests/ArcsTests.v *)

From SystemE Require Import SystemE_Core MagnitudeTactic Arcs.
Local Open Scope mag_scope.

Section ArcsTests.
Context `{SystemE} `{!SystemEArcs}.

(** [mag_linear] works on [Arc] as on any magnitude type: IV.16's
    arithmetic.  The side of the triangle cuts off a third, the side of
    the pentagon a fifth, B lies on AC, E bisects BC; then BE is a
    fifteenth of the circle. *)
Lemma fifteenth (C ac ab bc be : Arc) :
  mmul 3 ac = C -> mmul 5 ab = C -> ac = ab + bc -> bc = be + be ->
  mmul 15 be = C.
Proof. intros. mag_linear. Qed.

(** The arcs on the two sides of a chord sum to the circumference, in
    either order of the ends (A3 with A1). *)
Lemma opposite_arcs_sum : forall α b c p q L,
  chord α b c L -> opposite_sides p q L ->
  arc α c b q + arc α b c p = circumference α.
Proof.
  intros α b c p q L HL Hpq.
  rewrite (arc_symm α c b q).
  pose proof (arc_complement α b c p q L HL Hpq). mag_linear.
Qed.

(** Each arc on a chord is less than the whole circumference (A3, A4). *)
Lemma arc_lt_circumference : forall α b c p q L,
  chord α b c L -> opposite_sides p q L -> arc α b c p < circumference α.
Proof.
  intros α b c p q L HL Hpq.
  pose proof (arc_complement α b c p q L HL Hpq).
  assert (Hq : ~ on_line q L) by (destruct Hpq as [_ [Hq _]]; exact Hq).
  pose proof (arc_pos α b c q L HL Hq). mag_linear.
Qed.

(** The last step of III.26 and III.28: "the whole circle equals the
    whole circle, therefore the remaining circumference equals the
    remaining circumference" (C.N. 3). *)
Lemma remaining_circumference :
  forall α β b c p q e f s t L M,
    chord α b c L -> opposite_sides p q L ->
    chord β e f M -> opposite_sides s t M ->
    circumference α = circumference β ->
    arc α b c p = arc β e f s ->
    arc α b c q = arc β e f t.
Proof.
  intros α β b c p q e f s t L M HL Hpq HM Hst Hcirc Heq.
  pose proof (arc_complement α b c p q L HL Hpq).
  pose proof (arc_complement β e f s t M HM Hst).
  mag_linear.
Qed.

(** The key step of III.27, "the less equal to the greater, which is
    impossible": a part of a circumference is less than the whole
    (A5, A4; C.N. 5). *)
Lemma arc_part_lt :
  forall α b c e p q r L M N,
    chord α b c L -> chord α b e M -> chord α e c N ->
    same_side e p L -> opposite_sides q c M -> opposite_sides r b N ->
    arc α b e q < arc α b c p.
Proof.
  intros α b c e p q r L M N HL HM HN Hep Hqc Hrb.
  pose proof (arc_sum α b c e p q r L M N HL HM HN Hep Hqc Hrb).
  assert (~ on_line r N) by (destruct Hrb; assumption).
  pose proof (arc_pos α e c r N HN ltac:(assumption)).
  mag_linear.
Qed.

End ArcsTests.

Print Assumptions fifteenth.
Print Assumptions arc_part_lt.
