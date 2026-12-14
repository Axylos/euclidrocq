(** * Euclid, Elements, Book I, Proposition 11

    "To draw a straight line at right angles to a given straight line
    from a given point on it."

    Port of LeanEuclid's Book/Prop11.lean, step for step:
      - take d on ca with cd shorter than cb, and cut off ce = cd on cb
        (I.3);
      - construct the equilateral triangle dfe on de (I.1);
      - the triangles dcf and ecf have three sides equal (I.8), so the
        adjacent angles dcf and ecf are equal and hence right
        ([perpendicular_if]).
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: d <> e; f is not on ab (by the order of three points,
    [between_points]); d, c, e lie in order on ab ([between_inner_l]); and
    the angle acf is the angle dcf named by a instead of d
    ([equal_angles]).

    The variants: [proposition_11'] puts f on a chosen side of ab (I.1'
    against a point opposite x, then [same_side_pigeon_hole]);
    [proposition_11''] and [proposition_11'''] erect the perpendicular at
    an endpoint a by extending ba beyond a ([extend_point]) and reading
    the right angle off its supplement ([perpendicular_onlyif]). *)

From SystemE Require Import Tactics Book1_Prop1 Book1_Prop3 Book1_Prop5 Book1_Prop8.

Section Prop11.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_11 : forall (a b c : Point) (AB : Line),
  distinct_points_on_line a b AB /\ between a c b ->
  exists f : Point, ~ on_line f AB /\ angle a c f = right_angle.
Proof.
  euclid_intros.
  euclid_apply (point_between_points_shorter_than AB c a c b) as d.
  euclid_apply (proposition_3 c b c d AB AB) as e.
  euclid_apply (proposition_1 d e AB) as f.
  euclid_assert (d <> e).
  euclid_have (~ on_line f AB).
  { euclid_by_contra.
    euclid_apply (between_points d e f AB).
    euclid_finish. }
  euclid_apply (line_from_points d f) as DF.
  euclid_apply (line_from_points f e) as FE.
  euclid_apply (line_from_points f c) as FC.
  euclid_apply (proposition_8 c d f c e f AB DF FC AB FE FC).
  euclid_apply (between_inner_l a c e b).
  euclid_apply (between_inner_l e c d a).
  euclid_apply (perpendicular_if d e c f AB).
  euclid_apply (equal_angles c a d f f AB FC).
  exists f.
  euclid_finish.
Qed.

Theorem proposition_11' : forall (a b c x : Point) (AB : Line),
  distinct_points_on_line a b AB /\ between a c b /\ ~ on_line x AB ->
  exists f : Point, same_side f x AB /\ angle a c f = right_angle.
Proof.
  euclid_intros.
  euclid_apply (point_between_points_shorter_than AB c a c b) as d.
  euclid_apply (proposition_3 c b c d AB AB) as e.
  euclid_assert (d <> e).
  euclid_apply (exists_point_opposite AB x) as h.
  euclid_apply (proposition_1' d e h AB) as f.
  euclid_apply (line_from_points d f) as DF.
  euclid_apply (line_from_points f e) as FE.
  euclid_apply (line_from_points f c) as FC.
  euclid_apply (proposition_8 c d f c e f AB DF FC AB FE FC).
  euclid_apply (between_inner_l a c e b).
  euclid_apply (between_inner_l e c d a).
  euclid_apply (perpendicular_if d e c f AB).
  euclid_apply (equal_angles c a d f f AB FC).
  euclid_apply (same_side_pigeon_hole h f x AB).
  exists f.
  euclid_finish.
Qed.

Theorem proposition_11'' : forall (a b : Point) (AB : Line),
  distinct_points_on_line a b AB ->
  exists f : Point, ~ on_line f AB /\ angle f a b = right_angle.
Proof.
  euclid_intros.
  euclid_apply (extend_point AB b a) as c.
  euclid_apply (proposition_11 c b a AB) as f.
  euclid_apply (perpendicular_onlyif c b a f AB).
  exists f.
  euclid_finish.
Qed.

Theorem proposition_11''' : forall (a b x : Point) (AB : Line),
  ~ on_line x AB /\ distinct_points_on_line a b AB ->
  exists f : Point, ~ on_line f AB /\ opposite_sides f x AB /\
                    angle f a b = right_angle.
Proof.
  euclid_intros.
  euclid_apply (extend_point AB b a) as c.
  euclid_apply (exists_point_opposite AB x) as g.
  euclid_apply (proposition_11' c b a g AB) as f.
  euclid_apply (perpendicular_onlyif c b a f AB).
  exists f.
  euclid_finish.
Qed.

End Prop11.

Print Assumptions proposition_11.
Print Assumptions proposition_11'.
Print Assumptions proposition_11''.
Print Assumptions proposition_11'''.
