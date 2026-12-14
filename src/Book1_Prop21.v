(** * Euclid, Elements, Book I, Proposition 21

    "If on one of the sides of a triangle, from its extremities, there be
    constructed two straight lines meeting within the triangle, the
    straight lines so constructed will be less than the remaining two
    sides of the triangle, but will contain a greater angle."

    Port of LeanEuclid's Book/Prop21.lean, step for step: produce bd to
    meet ac at e; two uses of I.20 (triangles abe and edc) give the
    sides; two uses of I.16 (triangles ced and bae) give the angles.
    The extra steps are what LeanEuclid's SMT-backed [euclid_apply] and
    [euclid_finish] find by themselves:
      - that bd meets ac at all: a and c are on opposite sides of bd
        ([triple_incidence_1], d being inside the angle abc), so the lines
        intersect ([intersection_lines_opposing]);
      - the order of the points: e is between a and c ([pasch_4]), and d
        between b and e ([between_points], the other two orders being
        refuted separately);
      - renaming the angles ced = ceb and bae = bac along rays
        ([equal_angles]). *)

From SystemE Require Import Tactics Book1_Prop16 Book1_Prop20.

Section Prop21.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_21 : forall (a b c d : Point) (AB BC AC BD DC : Line),
  form_triangle a b c AB BC AC /\ same_side a d BC /\ same_side c d AB /\
  same_side b d AC /\ distinct_points_on_line b d BD /\
  distinct_points_on_line d c DC ->
  length b d + length d c < length b a + length a c /\
  angle b a c < angle b d c.
Proof.
  euclid_intros.
  euclid_apply (triple_incidence_1 BC BD AB b c d a).
  euclid_apply (intersection_lines_opposing a c BD AC).
  euclid_apply (intersection_lines BD AC) as e.
  euclid_apply (pasch_4 a e c BD AC).
  euclid_apply (between_points b d e BD).
  euclid_assert (~ between d b e).
  euclid_assert (~ between b e d).
  euclid_assert (between b d e).
  euclid_apply (proposition_20 a b e AB BD AC).
  euclid_apply (proposition_20 e d c BD DC AC).
  split.
  - euclid_finish.
  - euclid_apply (proposition_16 c e d b AC BD DC).
    euclid_apply (proposition_16 b a e c AB AC BD).
    euclid_apply (equal_angles e d b c c BD AC).
    euclid_apply (equal_angles a e c b b AC AB).
    euclid_finish.
Qed.

End Prop21.

Print Assumptions proposition_21.
