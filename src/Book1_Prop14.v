(** * Euclid, Elements, Book I, Proposition 14

    "If with any straight line, and at a point on it, two straight lines
    not lying on the same side make the adjacent angles equal to two right
    angles, the two straight lines will be in a straight line with one
    another."

    Port of LeanEuclid's Book/Prop14.lean, step for step:
      - suppose d is not on bc; extend cb beyond b to e;
      - the angles abe and abc make two right angles (I.13), so the angle
        abe equals abd;
      - either e is inside the angle abd or d is inside the angle abe
        (the second case is omitted by Euclid); either way the angle ebd
        is zero ([sum_angles_onlyif]), so d is on bc after all
        ([degenerated_angle_onlyif]).
    Differences from LeanEuclid:
      - LeanEuclid argues by contradiction on the line equation BC = BD,
        which is classical.  Here the contradiction is on the magnitude
        equation  area b c d = 0m  (constructive, [mag_eq_by_contra]);
        then d is on bc ([degenerated_area_if]) and the lines coincide
        ([two_points_determine_line]).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: d and e are on the same side of ab, both opposite
        c ([same_side_pigeon_hole]); and in Euclid's omitted case, a and d
        are on the same side of bc ([triple_incidence_2]). *)

From SystemE Require Import Tactics Book1_Prop13.

Section Prop14.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_14 : forall (a b c d : Point) (AB BC BD : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line b c BC /\
  distinct_points_on_line b d BD /\ opposite_sides c d AB /\
  angle a b c + angle a b d = right_angle + right_angle ->
  BC = BD.
Proof.
  euclid_intros.
  euclid_have (area b c d = 0m).
  { euclid_by_contra.
    euclid_have (~ on_line d BC).
    { intro. euclid_apply (degenerated_area_onlyif b c d BC). euclid_finish. }
    euclid_apply (extend_point BC c b) as e.
    euclid_apply (proposition_13 a b e c AB BC).
    euclid_apply (same_side_pigeon_hole c d e AB).
    euclid_cases (same_side a e BD).
    - euclid_apply (sum_angles_onlyif b a d e AB BD).
      euclid_apply (degenerated_angle_onlyif b e d BC).
      euclid_finish.
    - (* Omitted by Euclid. *)
      euclid_apply (triple_incidence_2 AB BD BC b a d e).
      euclid_apply (sum_angles_onlyif b a e d AB BC).
      euclid_apply (degenerated_angle_onlyif b e d BC).
      euclid_finish. }
  euclid_apply (degenerated_area_if b c d BC).
  euclid_apply (two_points_determine_line b d BC BD).
  euclid_finish.
Qed.

End Prop14.

Print Assumptions proposition_14.
