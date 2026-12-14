(** * Euclid, Elements, Book I, Proposition 18

    "In any triangle the greater side subtends the greater angle."

    Port of LeanEuclid's Book/Prop18.lean, step for step: cut off ad = ab
    from ac (I.3) and join bd; the exterior angle adb of the triangle bcd
    is greater than dcb (I.16); the triangle abd is isosceles (I.5), and
    the angle abc is abd + dbc ([sum_angles_onlyif]; LeanEuclid's name
    for this direction is [sum_angles_if]).
    The extra step is what LeanEuclid's SMT-backed [euclid_finish] finds by
    itself: the angle bca is the angle bcd, d being on the ray ca
    ([equal_angles]). *)

From SystemE Require Import Tactics Book1_Prop3 Book1_Prop5 Book1_Prop16.

Section Prop18.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_18 : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ length a b < length a c ->
  angle b c a < angle a b c.
Proof.
  euclid_intros.
  euclid_apply (proposition_3 a c a b AC AB) as d.
  euclid_apply (line_from_points b d) as BD.
  euclid_apply (proposition_16 b c d a BC AC BD).
  euclid_apply (proposition_5' a b d AB BD AC).
  euclid_apply (sum_angles_onlyif b a c d AB BC).
  euclid_apply (equal_angles c b b a d BC AC).
  euclid_finish.
Qed.

End Prop18.

Print Assumptions proposition_18.
