(** * Euclid, Elements, Book I, Proposition 3

    "Given two unequal straight lines, to cut off from the greater a
    straight line equal to the less."

    Port of LeanEuclid's Book/Prop03.lean.  Given a segment ab on a line
    AB and a shorter segment c0c1, there is a point e between a and b with
    ae = c0c1.

    Euclid's construction:
      - at the point a place the straight line ad equal to c0c1 (I.2);
      - with centre a and distance ad describe the circle DEF (Post. 3);
      - it cuts ab at a point e between a and b (since ad < ab);
      - then ae = ad (Def. 15) = c0c1 (C.N. 1). *)

From SystemE Require Import Tactics Book1_Prop2.

Section Prop3.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_3 : forall (a b c0 c1 : Point) (AB C : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line c0 c1 C /\
  length c0 c1 < length a b ->
  exists e : Point, between a e b /\ length a e = length c0 c1.
Proof.
  euclid_intros.
  euclid_apply (proposition_2' a c0 c1 C) as d.
  euclid_apply (circle_from_points a d) as DEF.
  euclid_apply (intersection_circle_line_between_points DEF AB a b) as e.
  euclid_apply (point_on_circle_onlyif a d e).
  exists e.
  euclid_finish.
Qed.

End Prop3.

Print Assumptions proposition_3.
