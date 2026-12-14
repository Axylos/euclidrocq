(** * Euclid, Elements, Book I, Proposition 9

    "To bisect a given rectilinear angle."

    Port of LeanEuclid's Book/Prop09.lean, step for step:
      - take d on ab, nearer a than c is ([point_between_points_shorter_than],
        proved in Book1_Prop5.v), and cut off ae = ad from ac (I.3);
      - construct the equilateral triangle def on the side of de away
        from a (I.1');
      - f is on neither arm of the angle (omitted by Euclid: otherwise
        an angle at d or e of the isosceles triangle def would equal an
        angle of the isosceles triangle ade, by I.5 and I.5', putting f on
        both arms);
      - the triangles adf and aef have their sides equal, so their angles
        at a are equal (I.8).
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: which side of de the points are on
    ([same_side_pigeon_hole]), the same angle named by other points on its
    sides ([equal_angles]), and "equal angles on the same side have the
    same sides" ([same_angle_line], Tactics.v).

    [proposition_9'] also states on which side of each arm the bisector
    lies.  LeanEuclid only adds the intersection g of af and de; here
    g is shown to be between d and e (Pasch 4, then I.4 makes it the
    midpoint), which puts f on the side of c of ab and the side of b of
    ac. *)

From SystemE Require Import Tactics Book1_Prop1 Book1_Prop3 Book1_Prop4 Book1_Prop5 Book1_Prop8.

Section Prop9.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_9 : forall (a b c : Point) (AB AC : Line),
  form_rectilinear_angle b a c AB AC /\ AB <> AC ->
  exists f : Point, f <> a /\ angle b a f = angle c a f.
Proof.
  euclid_intros.
  euclid_apply (point_between_points_shorter_than AB a b a c) as d.
  euclid_apply (proposition_3 a c a d AC AB) as e.
  euclid_apply (line_from_points d e) as DE.
  euclid_apply (proposition_1' d e a DE) as f.
  euclid_apply (line_from_points f e) as FE.
  euclid_apply (line_from_points f d) as FD.
  euclid_apply (line_from_points a f) as AF.
  exists f.
  euclid_assert (f <> a).
  euclid_have (~ on_line f AB).
  { euclid_intros.
    euclid_apply (proposition_5' f d e AB DE FE).
    euclid_apply (proposition_5 a d e b c AB DE AC).
    euclid_apply (same_side_pigeon_hole a f b DE).
    euclid_apply (equal_angles d e e f b DE AB).
    euclid_apply (same_side_pigeon_hole a f c DE).
    euclid_apply (same_angle_line e d c f DE AC).
    euclid_finish. }
  euclid_have (~ on_line f AC).
  { euclid_intros.
    euclid_apply (proposition_5' f e d AC DE FD).
    euclid_apply (proposition_5 a d e b c AB DE AC).
    euclid_apply (same_side_pigeon_hole a f c DE).
    euclid_apply (equal_angles e d d f c DE AC).
    euclid_apply (same_side_pigeon_hole a f b DE).
    euclid_apply (same_angle_line d e b f DE AB).
    euclid_finish. }
  euclid_apply (proposition_8 a d f a e f AB FD AF AC FE AF).
  euclid_apply (equal_angles a b d f f AB AF).
  euclid_apply (equal_angles a c e f f AC AF).
  euclid_finish.
Qed.

Theorem proposition_9' : forall (a b c : Point) (AB AC : Line),
  form_rectilinear_angle b a c AB AC /\ AB <> AC ->
  exists f : Point, same_side f c AB /\ same_side f b AC /\ angle b a f = angle c a f.
Proof.
  euclid_intros.
  euclid_apply (point_between_points_shorter_than AB a b a c) as d.
  euclid_apply (proposition_3 a c a d AC AB) as e.
  euclid_apply (line_from_points d e) as DE.
  euclid_apply (proposition_1' d e a DE) as f.
  euclid_apply (line_from_points f e) as FE.
  euclid_apply (line_from_points f d) as FD.
  euclid_apply (line_from_points a f) as AF.
  exists f.
  euclid_assert (f <> a).
  euclid_have (~ on_line f AB).
  { euclid_intros.
    euclid_apply (proposition_5' f d e AB DE FE).
    euclid_apply (proposition_5 a d e b c AB DE AC).
    euclid_apply (same_side_pigeon_hole a f b DE).
    euclid_apply (equal_angles d e e f b DE AB).
    euclid_apply (same_side_pigeon_hole a f c DE).
    euclid_apply (same_angle_line e d c f DE AC).
    euclid_finish. }
  euclid_have (~ on_line f AC).
  { euclid_intros.
    euclid_apply (proposition_5' f e d AC DE FD).
    euclid_apply (proposition_5 a d e b c AB DE AC).
    euclid_apply (same_side_pigeon_hole a f c DE).
    euclid_apply (equal_angles e d d f c DE AC).
    euclid_apply (same_side_pigeon_hole a f b DE).
    euclid_apply (same_angle_line d e b f DE AB).
    euclid_finish. }
  euclid_apply (proposition_8 a d f a e f AB FD AF AC FE AF).
  euclid_apply (equal_angles a b d f f AB AF).
  euclid_apply (equal_angles a c e f f AC AF).
  euclid_apply (intersection_lines_opposing a f DE AF).
  euclid_apply (intersection_lines DE AF) as g.
  euclid_apply (pasch_4 a g f DE AF).
  euclid_apply (equal_angles a d d f g AB AF).
  euclid_apply (equal_angles a e e f g AC AF).
  euclid_apply (proposition_4 a d g a e g AB DE AF AC DE AF).
  euclid_apply (midpoint_between d g e DE).
  euclid_finish.
Qed.
End Prop9.

Print Assumptions proposition_9.
Print Assumptions proposition_9'.
