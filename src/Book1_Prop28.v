(** * Euclid, Elements, Book I, Proposition 28

    "If a straight line falling on two straight lines make the exterior
    angle equal to the interior and opposite angle on the same side, or
    the interior angles on the same side equal to two right angles, the
    straight lines will be parallel to one another."

    Port of LeanEuclid's Book/Prop28.lean, step for step: in either case
    the alternate angles agh and ghd are equal (by I.15 in the first case,
    by I.13 in the second), so the lines are parallel (I.27).
    LeanEuclid's [split_ors] is [euclid_cases (A \/ B)].
    No extra steps were needed. *)

From SystemE Require Import Tactics Book1_Prop13 Book1_Prop15 Book1_Prop27.

Section Prop28.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_28 : forall (a b c d e f g h : Point) (AB CD EF : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line c d CD /\
  distinct_points_on_line e f EF /\
  between a g b /\ between c h d /\ between e g h /\ between g h f /\
  same_side b d EF /\
  (angle e g b = angle g h d \/ angle b g h + angle g h d = right_angle + right_angle) ->
  ~ intersects_line AB CD.
Proof.
  euclid_intros.
  euclid_cases (angle e g b = angle g h d \/
                angle b g h + angle g h d = right_angle + right_angle).
  - euclid_apply (proposition_15 a b e h g AB EF).
    euclid_apply (proposition_27 a d g h AB CD EF).
    euclid_finish.
  - euclid_apply (proposition_13 h g a b EF AB).
    euclid_apply (proposition_27 a d g h AB CD EF).
    euclid_finish.
Qed.

End Prop28.

Print Assumptions proposition_28.
