(** * Euclid, Elements, Book I, Proposition 13

    "If a straight line set up on a straight line make angles, it will
    make either two right angles or angles equal to two right angles."

    Port of LeanEuclid's Book/Prop13.lean, step for step:
      - if the angles cba and abd are equal, each is right
        ([perpendicular_if]);
      - otherwise erect be at right angles to cd, on a's side (I.11'),
        and add up the angles on either side of be.
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: the angle ebc is right too ([perpendicular_onlyif]); a is
    not on be (else both angles would be right, by [equal_angles]); and
    the angle sums themselves, in [p13_half] below, used once for each
    side of be that a can lie on ([same_side_pigeon_hole]). *)

From SystemE Require Import Tactics Book1_Prop11.

Section Prop13.
Context `{SystemE}.
Open Scope mag_scope.

(** With be perpendicular to cd at b, and a on the same side of cd as e
    and of be as c: the angle cbe is cba + abe ([sum_angles_onlyif]).
    Then e is on d's side of ab — if it were on c's side, the angle cba
    would also be cbe + eba, forcing the angle abe to be zero
    ([degenerated_angle_onlyif]) and a onto be — so the angle dba is
    dbe + eba.  Adding up gives two right angles. *)
Lemma p13_half : forall (a b c d e : Point) (AB CD BE : Line),
  distinct_points_on_line a b AB /\ on_line c CD /\ on_line d CD /\
  between d b c /\ on_line b CD /\ AB <> CD /\
  on_line b BE /\ on_line e BE /\ b <> e /\ ~ on_line a BE /\
  same_side a e CD /\ same_side a c BE /\
  angle d b e = right_angle /\ angle e b c = right_angle ->
  angle c b a + angle a b d = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_apply (sum_angles_onlyif b c e a CD BE).
  euclid_by_contra.
  euclid_cases (same_side e c AB).
  - euclid_apply (sum_angles_onlyif b c a e CD AB).
    euclid_apply (degenerated_angle_onlyif b e a BE).
    euclid_finish.
  - euclid_apply (same_side_pigeon_hole c d e AB).
    euclid_apply (sum_angles_onlyif b d a e CD AB).
    euclid_finish.
Qed.

Theorem proposition_13 : forall (a b c d : Point) (AB CD : Line),
  AB <> CD /\ distinct_points_on_line a b AB /\
  distinct_points_on_line c d CD /\ between d b c ->
  angle c b a + angle a b d = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_cases (angle c b a = angle a b d).
  - euclid_apply (perpendicular_if d c b a CD).
    euclid_finish.
  - euclid_apply (proposition_11' d c b a CD) as e.
    euclid_apply (line_from_points b e) as BE.
    euclid_apply (perpendicular_onlyif d c b e CD).
    euclid_have (~ on_line a BE).
    { euclid_by_contra.
      euclid_apply (equal_angles b c c a e CD BE).
      euclid_apply (equal_angles b d d a e CD BE).
      euclid_finish. }
    euclid_apply (same_side_pigeon_hole c d a BE).
    euclid_cases (same_side c a BE).
    + euclid_apply (p13_half a b c d e AB CD BE).
      euclid_finish.
    + euclid_apply (p13_half a b d c e AB CD BE).
      euclid_finish.
Qed.

End Prop13.

Print Assumptions p13_half.
Print Assumptions proposition_13.
