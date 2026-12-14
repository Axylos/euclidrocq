(** * Euclid, Elements, Book I, Proposition 17

    "In any triangle two angles taken together in any manner are less than
    two right angles."

    Port of LeanEuclid's Book/Prop17.lean, step for step: produce bc to d;
    the exterior angle acd is greater than abc (I.16), and acd together
    with bca makes two right angles (I.13).
    No extra steps were needed. *)

From SystemE Require Import Tactics Book1_Prop13 Book1_Prop16.

Section Prop17.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_17 : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC ->
  angle a b c + angle b c a < right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_apply (extend_point BC b c) as d.
  euclid_apply (proposition_16 a b c d AB BC AC).
  euclid_apply (proposition_13 a c b d AC BC).
  euclid_finish.
Qed.

End Prop17.

Print Assumptions proposition_17.
