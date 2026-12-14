(** * Euclid, Elements, Book I, Proposition 6

    "If in a triangle two angles be equal to one another, the sides which
    subtend the equal angles will also be equal to one another."

    Port of LeanEuclid's Book/Prop06.lean.  LeanEuclid argues by
    contradiction and splits on ab > ac classically; both steps are
    constructive here, since magnitude equality and order are decidable
    ([euclid_by_contra], [euclid_cases] on [<]).

    In each case: cut off from the greater side a part db equal to the
    less (I.3); the triangle dbc would equal acb (I.4), so the angle at c
    would equal its own part.  The extra steps name the angle at b by the
    other point d on its side ([equal_angles]), and turn "the part equals
    the whole" into "d is on ac" ([sum_angles_onlyif],
    [degenerated_angle_onlyif]), which contradicts the triangle. *)

From SystemE Require Import Tactics Book1_Prop3 Book1_Prop4.

Section Prop6.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_6 : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ angle a b c = angle a c b ->
  length a b = length a c.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_cases (length a c < length a b).
  - euclid_apply (proposition_3 b a a c AB AC) as d.
    euclid_apply (line_from_points d c) as DC.
    euclid_apply (equal_angles b d a c c AB BC).
    euclid_apply (proposition_4 b d c c a b AB DC BC AC AB BC).
    euclid_apply (sum_angles_onlyif c a b d AC BC).
    euclid_apply (degenerated_angle_onlyif c a d AC).
    euclid_finish.
  - euclid_apply (proposition_3 c a a b AC AB) as d.
    euclid_apply (line_from_points d b) as DB.
    euclid_apply (equal_angles c d a b b AC BC).
    euclid_apply (proposition_4 c d b b a c AC DB BC AB AC BC).
    euclid_apply (sum_angles_onlyif b a c d AB BC).
    euclid_apply (degenerated_angle_onlyif b a d AB).
    euclid_finish.
Qed.
End Prop6.

Print Assumptions proposition_6.
