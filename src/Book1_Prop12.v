(** * Euclid, Elements, Book I, Proposition 12

    "To a given infinite straight line, from a given point which is not on
    it, to draw a perpendicular straight line."

    Port of LeanEuclid's Book/Prop12.lean, step for step:
      - take d on the other side of ab from c, and draw the circle with
        centre c through d;
      - it meets ab at e and g; bisect eg at h (I.10);
      - the triangles hcg and hce have three sides equal (I.8), so the
        adjacent angles chg and che are equal and hence right
        ([perpendicular_if]).
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: the circle meets ab because c (its centre) and d (on it) lie
    on opposite sides of ab ([intersection_circle_line_1]); and the right
    angle at h, read off the ray he, is also the angle at h towards a
    (or towards b when a = h) — [right_angle_any_point] below. *)

From SystemE Require Import Tactics Book1_Prop8 Book1_Prop10.

Section Prop12.
Context `{SystemE}.
Open Scope mag_scope.

(** On a line L through e, h, g in that order, if the angle ehc is right
    and equal to its supplement chg, then the angle xhc is right for any
    other point x of L: x lies on the ray he or on the ray hg
    ([equal_angles]). *)
Lemma right_angle_any_point : forall (e g h c x : Point) (L M : Line),
  on_line e L /\ on_line g L /\ on_line x L /\ between e h g /\ x <> h /\
  on_line h M /\ on_line c M /\ ~ on_line c L /\
  angle e h c = right_angle /\ angle c h g = angle c h e ->
  angle x h c = right_angle.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_cases (between e h x).
  - euclid_apply (between_not_trans e h g x).
    euclid_apply (equal_angles h g x c c L M).
    euclid_finish.
  - euclid_apply (equal_angles h e x c c L M).
    euclid_finish.
Qed.

Theorem proposition_12 : forall (a b c : Point) (AB : Line),
  distinct_points_on_line a b AB /\ ~ on_line c AB ->
  exists h : Point, on_line h AB /\
                    (angle a h c = right_angle \/ angle b h c = right_angle).
Proof.
  euclid_intros.
  euclid_apply (exists_point_opposite AB c) as d.
  euclid_apply (circle_from_points c d) as EFG.
  euclid_apply (intersection_circle_line_1 c d EFG AB).
  euclid_apply (intersections_circle_line EFG AB) as e g.
  euclid_apply (proposition_10 e g AB) as h.
  euclid_apply (line_from_points c g) as CG.
  euclid_apply (line_from_points c h) as CH.
  euclid_apply (line_from_points c e) as CE.
  exists h.
  euclid_apply (proposition_8 h c g h c e CH CG AB CH CE AB).
  euclid_apply (perpendicular_if e g h c AB).
  euclid_cases (a = h).
  - euclid_apply (right_angle_any_point e g h c b AB CH).
    euclid_finish.
  - euclid_apply (right_angle_any_point e g h c a AB CH).
    euclid_finish.
Qed.

End Prop12.

Print Assumptions right_angle_any_point.
Print Assumptions proposition_12.
