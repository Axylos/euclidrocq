(** * Euclid, Elements, Book I, Proposition 40

    "Equal triangles which are on equal bases and on the same side are
    also in the same parallels."

    Port of LeanEuclid's Book/Prop40.lean, step for step, with the
    deviations below: suppose ad meets be; through a
    draw ag parallel to be (I.31); ag meets de at g; the triangles abc
    and gce are equal (I.38), so dce equals gce, the less the greater,
    unless g = d; then ad is ag, which does not meet be.
    Differences from LeanEuclid:
      - LeanEuclid splits on whether a is the point f where ag meets cd;
        Euclid's argument (f on cd) is its second case, and the first
        (omitted by Euclid) uses the point g on de.  The second argument
        covers both cases, so only it is used.
      - That ag meets de (found by LeanEuclid's SMT-backed [euclid_apply],
        whose theory contains Playfair) is [parallel_transversal_meets]
        (Book1_Prop30.v).
      - "The less equals the greater" is the lemma [p39_same_point]
        (Book1_Prop39.v).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: c is between b and e ([midpoint_between]); g, a
        and d are on one side of be ([same_side_of_parallel]);
        [not_intersects_sym], [parallel_off] for the parallel lines. *)

From SystemE Require Import Tactics Polygon Book1_Prop30 Book1_Prop31
  Book1_Prop34 Book1_Prop38 Book1_Prop39.

Section Prop40.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_40 : forall (a b c d e : Point)
    (AB BC AC CD DE AD : Line),
  form_triangle a b c AB BC AC /\ form_triangle d c e CD BC DE /\
  same_side a d BC /\ b <> e /\ length b c = length c e /\
  distinct_points_on_line a d AD /\ area a b c = area d c e ->
  ~ intersects_line AD BC.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (midpoint_between b c e BC).
  euclid_apply (proposition_31 a b c BC) as AF.
  euclid_apply (not_intersects_sym AF BC).
  euclid_apply (parallel_off AF BC e).
  euclid_apply (parallel_transversal_meets e BC AF DE).
  euclid_apply (intersection_lines DE AF) as g.
  euclid_apply (parallel_off BC AF g).
  euclid_apply (same_side_of_parallel BC AF g a).
  euclid_apply (line_from_points g c) as GC.
  euclid_apply (proposition_38 a b c g c e AF BC AB AC GC DE).
  euclid_apply (p39_same_point e c d g DE BC).
  euclid_finish.
Qed.

End Prop40.

Print Assumptions proposition_40.
