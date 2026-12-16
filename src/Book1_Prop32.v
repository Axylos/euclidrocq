(** * Euclid, Elements, Book I, Proposition 32

    "In any triangle, if one of the sides be produced, the exterior angle
    is equal to the two interior and opposite angles, and the three
    interior angles of the triangle are equal to two right angles."

    Port of LeanEuclid's Book/Prop32.lean, step for step: through c draw
    ce parallel to ab (I.31), with e on a's side of bc; the angle ace
    equals bac (alternate angles, I.29) and ecd equals abc (exterior
    angle, I.29); adding, acd = cab + abc; then I.13.
    Differences from LeanEuclid:
      - e is found with the lemma [exists_point_on_line_same_side]
        (Tactics.v), which proves LeanEuclid's extra axiom
        [point_on_line_same_side]; "ab does not meet ce" is turned round
        with [common_point_intersects] (instead of the extra axiom
        [intersection_symm]).
      - The angle equation is refuted ([euclid_by_contra]) so that the
        diagram can be split on whether a and b are on the same side of
        ce; if not, ab would meet ce ([intersection_lines_opposing]).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: bc and ce differ, and e is not on ac (else ce
        would meet ab, [common_point_intersects]); b and e are on
        opposite sides of ac ([triple_incidence_1]); d and e on the same
        side ([same_side_pigeon_hole]); the angle sum at c
        ([sum_angles_onlyif]). *)

From SystemE Require Import Tactics Book1_Prop13 Book1_Prop29 Book1_Prop31.

Section Prop32.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_32 : forall (a b c d : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ between b c d ->
  angle a c d = angle c a b + angle a b c /\
  angle a b c + angle b c a + angle c a b = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_have (angle a c d = angle c a b + angle a b c).
  { euclid_apply (proposition_31 c a b AB) as CE.
    euclid_have (~ intersects_line AB CE).
    { intro. euclid_apply (intersection_lines AB CE) as p.
      euclid_apply (common_point_intersects CE AB p). euclid_finish. }
    euclid_have (BC <> CE).
    { intro. euclid_apply (common_point_intersects CE AB b). euclid_finish. }
    euclid_apply (exists_point_on_line_same_side BC CE a c) as e.
    euclid_by_contra.
    euclid_cases (same_side a b CE).
    - euclid_apply (triple_incidence_1 BC AC CE c b a e).
      euclid_apply (proposition_29''' b e a c AB CE AC).
      euclid_apply (proposition_29'''' e a d c b CE AB BC).
      euclid_apply (same_side_pigeon_hole b e d AC).
      euclid_have (~ on_line e AC).
      { intro. euclid_apply (two_points_determine_line c e AC CE).
        euclid_apply (common_point_intersects CE AB a). euclid_finish. }
      euclid_assert (~ same_side b d AC).
      euclid_assert (same_side d e AC).
      euclid_apply (sum_angles_onlyif c a d e AC BC).
      euclid_finish.
    - euclid_have (~ on_line a CE).
      { intro. euclid_apply (common_point_intersects CE AB a). euclid_finish. }
      euclid_have (~ on_line b CE).
      { intro. euclid_apply (common_point_intersects CE AB b). euclid_finish. }
      euclid_apply (intersection_lines_opposing a b CE AB).
      euclid_finish. }
  euclid_apply (proposition_13 a c b d AC BC).
  euclid_finish.
Qed.

End Prop32.

Print Assumptions proposition_32.
