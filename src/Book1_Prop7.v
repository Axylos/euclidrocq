(** * Euclid, Elements, Book I, Proposition 7

    "Given two straight lines constructed on a straight line (from its
    extremities) and meeting in a point, there cannot be constructed on
    the same straight line (from its extremities), and on the same side
    of it, two other straight lines meeting in another point and equal to
    the former two respectively, namely each to that which has the same
    extremity with it."

    Port of LeanEuclid's Book/Prop07.lean: the same four cases (only the
    first is Euclid's), with the same applications of I.5, I.5' and
    diagram-angle 2 in each.  The extra steps are the diagram facts
    LeanEuclid's SMT-backed [euclid_finish] finds by itself: which side
    of a line a point is on ([triple_incidence_1], [triple_incidence_2],
    [same_side_pigeon_hole]), and that the angle at c left over at the
    end is not zero ([angle_pos]).

    (The same uniqueness is also proved directly from the circle rules as
    [sss_point_eq] in Tactics.v, which I.4 needs before I.7 is
    available.) *)

From SystemE Require Import Tactics Book1_Prop5.

Section Prop7.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_7 : forall (a b c d : Point) (AB AC CB AD DB : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line a c AC /\
  distinct_points_on_line c b CB /\ distinct_points_on_line a d AD /\
  distinct_points_on_line d b DB /\ same_side c d AB /\ c <> d /\
  length a c = length a d /\ length c b = length d b -> False.
Proof.
  euclid_intros.
  euclid_apply (line_from_points c d) as CD.
  (* Omitted by Euclid: b is not on cd, and d is not on ac (otherwise
     the equal segments would make c and d coincide, or put them on
     opposite sides of ab). *)
  euclid_cases (on_line b CD).
  { euclid_apply (same_ray_eq b c d CD).
    euclid_finish. }
  euclid_cases (on_line d AC).
  { euclid_apply (same_ray_eq a c d AC).
    euclid_finish. }
  (* LeanEuclid: by_cases a.sameSide b CD <;> by_cases d.sameSide b AC.
     Constructive here, since the goal is False. *)
  euclid_cases (same_side a b CD); euclid_cases (same_side d b AC).
  - euclid_apply (proposition_5' a c d AC CD AD).
    euclid_apply (triple_incidence_1 AC AD AB a c d b).
    euclid_apply (triple_incidence_2 CD AD DB d c a b).
    euclid_apply (sum_angles_onlyif d c b a CD DB).
    euclid_apply (proposition_5' b c d CB CD DB).
    euclid_apply (sum_angles_onlyif c a d b AC CD).
    euclid_apply (angle_pos c a b AC).
    euclid_finish.
  - (* Omitted by Euclid. *)
    euclid_apply (proposition_5' a d c AD CD AC).
    euclid_apply (triple_incidence_2 CD AC CB c d a b).
    euclid_apply (sum_angles_onlyif c d b a CD CB).
    euclid_apply (proposition_5' b d c DB CD CB).
    euclid_apply (triple_incidence_2 AB AC AD a b c d).
    euclid_apply (sum_angles_onlyif d a c b AD CD).
    euclid_apply (angle_pos c a b AC).
    euclid_finish.
  - (* Omitted by Euclid. *)
    euclid_apply (extend_point AC a c) as e.
    euclid_apply (extend_point AD a d) as f.
    euclid_apply (proposition_5 a c d e f AC CD AD).
    euclid_apply (same_side_pigeon_hole a e b CD).
    euclid_apply (sum_angles_onlyif c e d b AC CD).
    euclid_apply (proposition_5' b c d CB CD DB).
    euclid_apply (triple_incidence_1 AC AD AB a c d b).
    euclid_apply (same_side_pigeon_hole a f b CD).
    euclid_apply (triple_incidence_2 CD AD DB d c f b).
    euclid_apply (sum_angles_onlyif d c b f CD DB).
    euclid_apply (angle_pos c e b AC).
    euclid_finish.
  - (* Omitted by Euclid. *)
    euclid_apply (extend_point AC a c) as e.
    euclid_apply (extend_point AD a d) as f.
    euclid_apply (proposition_5 a c d e f AC CD AD).
    euclid_apply (same_side_pigeon_hole a f b CD).
    euclid_apply (triple_incidence_2 AB AC AD a b c d).
    euclid_apply (sum_angles_onlyif d f c b AD CD).
    euclid_apply (proposition_5' b d c DB CD CB).
    euclid_apply (same_side_pigeon_hole a e b CD).
    euclid_apply (triple_incidence_2 CD AC CB c d e b).
    euclid_apply (sum_angles_onlyif c d b e CD CB).
    euclid_apply (angle_pos c e b AC).
    euclid_finish.
Qed.
End Prop7.

Print Assumptions proposition_7.
