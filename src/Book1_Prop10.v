(** * Euclid, Elements, Book I, Proposition 10

    "To bisect a given finite straight line."

    Port of LeanEuclid's Book/Prop10.lean, step for step:
      - construct the equilateral triangle abc on ab (I.1);
      - bisect the angle acb by cd' (I.9');
      - let d be where cd' meets ab;
      - the triangles cad and cbd have two sides and the included angle
        equal (I.4), so ad = db.
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: c is not on ab (omitted by Euclid; a point equidistant
    from a and b at distance ab is not on the line, by the order of three
    points, [between_points]); a and b are on opposite sides of cd'
    ([triple_incidence_1]), so cd' meets ab ([intersection_lines_opposing])
    between a and b ([pasch_4]); and the angles at c are the same when
    named by d instead of d' ([equal_angles]). *)

From SystemE Require Import Tactics Book1_Prop1 Book1_Prop4 Book1_Prop9.

Section Prop10.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_10 : forall (a b : Point) (AB : Line),
  distinct_points_on_line a b AB ->
  exists d : Point, between a d b /\ length a d = length d b.
Proof.
  euclid_intros.
  euclid_apply (proposition_1 a b AB) as c.
  euclid_apply (line_from_points c a) as AC.
  euclid_apply (line_from_points c b) as BC.
  euclid_have (~ on_line c AB).
  { euclid_by_contra.
    euclid_apply (between_points a b c AB).
    euclid_finish. }
  euclid_apply (proposition_9' c a b AC BC) as d'.
  euclid_apply (line_from_points c d') as CD.
  euclid_apply (triple_incidence_1 AC CD BC c a d' b).
  euclid_apply (intersection_lines_opposing a b CD AB).
  euclid_apply (intersection_lines CD AB) as d.
  euclid_apply (pasch_4 a d b CD AB).
  euclid_apply (equal_angles c a a d' d AC CD).
  euclid_apply (equal_angles c b b d' d BC CD).
  euclid_apply (proposition_4 c a d c b d AC AB CD BC AB CD).
  exists d.
  euclid_finish.
Qed.

End Prop10.

Print Assumptions proposition_10.
