(** * Euclid, Elements, Book I, Proposition 20

    "In any triangle two sides taken together in any manner are greater
    than the remaining one."

    Port of LeanEuclid's Book/Prop20.lean, step for step: produce ba to d
    with ad = ac and join dc; the triangle acd is isosceles (I.5); the
    angle bcd is bca + acd ([sum_angles_onlyif]), so it is greater than
    the angle bdc; hence bd, that is ba + ac, is greater than bc (I.19).
    Differences from LeanEuclid:
      - LeanEuclid finds d with its extra axiom [extend_point_longer]
        followed by I.3.  Here d is where the circle with centre a
        through c meets the line ab again, beyond a
        ([intersection_circle_line_extending_points]), so ad = ac
        directly (Post. 2 and 3).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: the angle bdc is the angle adc, a being on the
        ray db ([equal_angles]); and the part bca is not zero
        ([angle_pos]). *)

From SystemE Require Import Tactics Book1_Prop5 Book1_Prop19.

Section Prop20.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_20 : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC ->
  length b c < length b a + length a c.
Proof.
  euclid_intros.
  euclid_apply (circle_from_points a c) as α.
  euclid_apply (intersection_circle_line_extending_points α AB a b) as d.
  euclid_apply (line_from_points d c) as DC.
  euclid_apply (proposition_5' a c d AC DC AB).
  euclid_apply (sum_angles_onlyif c b d a BC DC).
  euclid_apply (equal_angles d c c a b DC AB).
  euclid_apply (angle_pos c b a BC).
  euclid_apply (proposition_19 b c d BC DC AB).
  euclid_finish.
Qed.

End Prop20.

Print Assumptions proposition_20.
