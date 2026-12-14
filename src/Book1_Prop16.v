(** * Euclid, Elements, Book I, Proposition 16

    "In any triangle, if one of the sides be produced, the exterior angle
    is greater than either of the interior and opposite angles."

    Port of LeanEuclid's Book/Prop16.lean, step for step:
      - (angle cba; omitted by Euclid) bisect bc at e (I.10), produce ae
        to f with ef = ea, join fc; the angles at e are vertical (I.15),
        so the triangles eba and ecf are equal (I.4) and the angle ecf
        equals eba; produce ac to g; the angle bcg is the vertical angle
        acd (I.15), and it is greater than bcf;
      - (angle bac) the same with ac bisected at e and be produced to f.
    Differences from LeanEuclid:
      - LeanEuclid finds f with its extra axiom [extend_point_longer]
        followed by I.3.  Here f is where the circle with centre e
        through a (resp. b) meets the line ae again, beyond e
        ([intersection_circle_line_extending_points]), which gives
        ef = ea directly (Euclid's own construction, Post. 2 and 3).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: renaming the angles cba = eba and ecf = bcf (or
        acf = ecf and eab = cab) along rays ([equal_angles]); f lies inside
        the angle bcg (resp. acd): f is on g's (resp. d's) side of bc
        (resp. ac) by [same_side_pigeon_hole], and on b's (resp. a's) side
        of the other line; the angle sum ([sum_angles_onlyif]); and the
        remaining part fcg (resp. fcd) is not zero ([angle_pos]). *)

From SystemE Require Import Tactics Book1_Prop4 Book1_Prop10 Book1_Prop15.

Section Prop16.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_16 : forall (a b c d : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ between b c d ->
  angle c b a < angle a c d /\ angle b a c < angle a c d.
Proof.
  euclid_intros.
  split.
  - (* Omitted by Euclid. *)
    euclid_apply (proposition_10 b c BC) as e.
    euclid_apply (line_from_points a e) as AE.
    euclid_apply (circle_from_points e a) as α.
    euclid_apply (intersection_circle_line_extending_points α AE e a) as f.
    euclid_apply (line_from_points f c) as FC.
    euclid_apply (proposition_15 b c a f e BC AE).
    euclid_apply (proposition_4 e b a e c f BC AB AE BC FC AE).
    euclid_apply (extend_point AC a c) as g.
    euclid_apply (proposition_15 a g b d c AC BC).
    euclid_apply (equal_angles b c e a a BC AB).
    euclid_apply (equal_angles c e b f f BC FC).
    euclid_apply (same_side_pigeon_hole a f g BC).
    euclid_assert (same_side b f AC).
    euclid_assert (~ same_side a g BC).
    euclid_assert (same_side g f BC).
    euclid_apply (sum_angles_onlyif c b g f BC AC).
    euclid_apply (angle_pos c g f AC).
    euclid_finish.
  - euclid_apply (proposition_10 a c AC) as e.
    euclid_apply (line_from_points b e) as BE.
    euclid_apply (circle_from_points e b) as α.
    euclid_apply (intersection_circle_line_extending_points α BE e b) as f.
    euclid_apply (line_from_points f c) as FC.
    euclid_apply (proposition_15 a c b f e AC BE).
    euclid_apply (proposition_4 e b a e f c BE AB AC BE FC AC).
    euclid_apply (same_side_pigeon_hole b f d AC).
    euclid_apply (sum_angles_onlyif c a d f AC BC).
    euclid_apply (equal_angles c a e f f AC FC).
    euclid_apply (equal_angles a e c b b AC AB).
    euclid_apply (angle_pos c d f BC).
    euclid_finish.
Qed.

End Prop16.

Print Assumptions proposition_16.
