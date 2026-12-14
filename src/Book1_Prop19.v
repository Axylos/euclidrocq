(** * Euclid, Elements, Book I, Proposition 19

    "In any triangle the greater angle is subtended by the greater side."

    Port of LeanEuclid's Book/Prop19.lean, step for step: suppose ac is not
    greater than ab; if they are equal, the angles at b and c are equal
    (I.5); if ac is less, the angle at b is less (I.18); either way a
    contradiction.  LeanEuclid's classical [by_cases] is [euclid_cases]
    under a goal of [False] (constructive).
    No extra steps were needed. *)

From SystemE Require Import Tactics Book1_Prop5 Book1_Prop18.

Section Prop19.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_19 : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ angle b c a < angle a b c ->
  length a b < length a c.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_cases (length a c = length a b).
  - euclid_apply (proposition_5' a b c AB BC AC).
    euclid_finish.
  - euclid_apply (proposition_18 a c b AC BC AB).
    euclid_finish.
Qed.

End Prop19.

Print Assumptions proposition_19.
