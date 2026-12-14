(** * Euclid, Elements, Book I, Proposition 15

    "If two straight lines cut one another, they make the vertical angles
    equal to one another."

    Port of LeanEuclid's Book/Prop15.lean, step for step: three uses of
    I.13 (the angles on either side of each line make two right angles),
    then subtract the common angle.
    No extra steps were needed: the angle orientations (∠aec vs ∠cea)
    are matched by [euclid_finish]'s normalisation ([angle_symm]). *)

From SystemE Require Import Tactics Book1_Prop13.

Section Prop15.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_15 : forall (a b c d e : Point) (AB CD : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line c d CD /\
  on_line e AB /\ on_line e CD /\ CD <> AB /\ between d e c /\ between a e b ->
  angle a e c = angle d e b /\ angle c e b = angle a e d.
Proof.
  euclid_intros.
  euclid_apply (proposition_13 a e c d AB CD).
  euclid_apply (proposition_13 d e a b CD AB).
  euclid_apply (proposition_13 c e a b CD AB).
  euclid_finish.
Qed.

End Prop15.

Print Assumptions proposition_15.
