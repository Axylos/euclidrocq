(** * Euclid, Elements, Book I, Proposition 33

    "The straight lines joining equal and parallel straight lines (at the
    extremities which are) in the same directions (respectively) are
    themselves also equal and parallel."

    Port of LeanEuclid's Book/Prop33.lean, step for step: join bc; the
    alternate angles abc and bcd are equal (I.29); the triangles cbd and
    bca are equal (I.4), so ac = bd and the alternate angles acb and cbd
    are equal, whence ac ∥ bd (I.27).
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: ab and cd are distinct lines, and c, d are off ab and b
    off cd (a common point would make the parallels meet:
    [common_point_intersects]); a and d are on opposite sides of bc
    ([triple_incidence_1], given that c and d are on the same side of ab,
    which holds since otherwise cd would meet ab:
    [intersection_lines_opposing]). *)

From SystemE Require Import Tactics Book1_Prop4 Book1_Prop27 Book1_Prop29.

Section Prop33.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_33 : forall (a b c d : Point) (AB CD AC BD : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line c d CD /\
  distinct_points_on_line a c AC /\ distinct_points_on_line b d BD /\
  same_side a c BD /\ ~ intersects_line AB CD /\ length a b = length c d ->
  AC <> BD /\ ~ intersects_line AC BD /\ length a c = length b d.
Proof.
  euclid_intros.
  euclid_assert (AB <> CD).
  euclid_have (~ on_line c AB).
  { intro. euclid_apply (common_point_intersects AB CD c). euclid_finish. }
  euclid_have (~ on_line d AB).
  { intro. euclid_apply (common_point_intersects AB CD d). euclid_finish. }
  euclid_have (~ on_line b CD).
  { intro. euclid_apply (common_point_intersects AB CD b). euclid_finish. }
  euclid_apply (line_from_points b c) as BC.
  euclid_have (~ same_side a d BC).
  { intro.
    euclid_cases (same_side c d AB).
    - euclid_apply (triple_incidence_1 AB BC BD b a c d).
      euclid_finish.
    - euclid_apply (intersection_lines_opposing c d AB CD).
      euclid_finish. }
  euclid_apply (proposition_29''' a d b c AB CD BC).
  euclid_apply (proposition_4 c b d b c a BC BD CD BC AC AB).
  euclid_apply (proposition_27 a d c b AC BD BC).
  euclid_finish.
Qed.

End Prop33.

Print Assumptions proposition_33.
