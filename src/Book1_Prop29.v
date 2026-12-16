(** * Euclid, Elements, Book I, Proposition 29

    "A straight line falling on parallel straight lines makes the
    alternate angles equal to one another, the exterior angle equal to
    the interior and opposite angle, and the interior angles on the same
    side equal to two right angles."

    Port of LeanEuclid's Book/Prop29.lean, step for step: suppose the
    alternate angles agh and ghd differ; if agh is the greater, then bgh
    and ghd together are less than two right angles (I.13), so ab and cd
    meet (Post. 5, [lines_intersect]); if ghd is the greater (omitted by
    Euclid), the same on the other side with agh and ghc.  Then I.15 and
    I.13 give the other two equations.  The variants 29'–29''''' (as in
    LeanEuclid) supply the extra points by [extend_point] and reduce to
    [proposition_29].
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: the parallel postulate itself ([lines_intersect], whose
    conclusion contradicts the hypothesis that ab and cd do not meet); in
    the omitted case, that a and c are on the same side of ef (b and c
    are not: [same_side_pigeon_hole]); in 29''', that b and d are on the
    same side of gh ([same_side_pigeon_hole]).
    No use is made of LeanEuclid's extra axiom [parallel_line_unique]
    (Playfair). *)

From SystemE Require Import Tactics Book1_Prop13 Book1_Prop15.

Section Prop29.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_29 : forall (a b c d e f g h : Point) (AB CD EF : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line c d CD /\
  distinct_points_on_line e f EF /\
  between a g b /\ between c h d /\ between e g h /\ between g h f /\
  same_side b d EF /\ ~ intersects_line AB CD ->
  angle a g h = angle g h d /\ angle e g b = angle g h d /\
  angle b g h + angle g h d = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_have (angle a g h = angle g h d).
  { euclid_by_contra.
    euclid_cases (angle g h d < angle a g h).
    - euclid_apply (proposition_13 h g a b EF AB).
      euclid_apply (lines_intersect b g h d AB EF CD).
      euclid_finish.
    - (* Omitted by Euclid. *)
      euclid_apply (proposition_13 g h c d EF CD).
      euclid_apply (same_side_pigeon_hole b a c EF).
      euclid_assert (~ same_side b c EF).
      euclid_assert (same_side a c EF).
      euclid_apply (lines_intersect a g h c AB EF CD).
      euclid_finish. }
  euclid_apply (proposition_15 a b e h g AB EF).
  euclid_apply (proposition_13 b g e h AB EF).
  euclid_finish.
Qed.

Theorem proposition_29' : forall (a b c d e g h : Point) (AB CD EF : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line c d CD /\
  distinct_points_on_line g h EF /\
  between a g b /\ between c h d /\ between e g h /\ same_side b d EF /\
  ~ intersects_line AB CD ->
  angle a g h = angle g h d /\ angle e g b = angle g h d /\
  angle b g h + angle g h d = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_apply (extend_point EF g h) as f.
  euclid_apply (proposition_29 a b c d e f g h AB CD EF).
  euclid_finish.
Qed.

Theorem proposition_29'' : forall (a b d g h : Point) (AB CD GH : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line h d CD /\
  distinct_points_on_line g h GH /\
  between a g b /\ same_side b d GH /\ ~ intersects_line AB CD ->
  angle a g h = angle g h d /\
  angle b g h + angle g h d = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_apply (extend_point GH g h) as f.
  euclid_apply (extend_point GH h g) as e.
  euclid_apply (extend_point CD d h) as c.
  euclid_apply (proposition_29 a b c d e f g h AB CD GH).
  euclid_finish.
Qed.

Theorem proposition_29''' : forall (a d g h : Point) (AB CD GH : Line),
  distinct_points_on_line a g AB /\ distinct_points_on_line h d CD /\
  distinct_points_on_line g h GH /\
  opposite_sides a d GH /\ ~ intersects_line AB CD ->
  angle a g h = angle g h d.
Proof.
  euclid_intros.
  euclid_apply (extend_point AB a g) as b.
  euclid_apply (same_side_pigeon_hole a d b GH).
  euclid_apply (proposition_29'' a b d g h AB CD GH).
  euclid_finish.
Qed.

Theorem proposition_29'''' : forall (b d e g h : Point) (AB CD EF : Line),
  distinct_points_on_line g b AB /\ distinct_points_on_line h d CD /\
  distinct_points_on_line e h EF /\
  between e g h /\ same_side b d EF /\ ~ intersects_line AB CD ->
  angle e g b = angle g h d.
Proof.
  euclid_intros.
  euclid_apply (extend_point AB b g) as a.
  euclid_apply (extend_point CD d h) as c.
  euclid_apply (extend_point EF g h) as f.
  euclid_apply (proposition_29 a b c d e f g h AB CD EF).
  euclid_finish.
Qed.

Theorem proposition_29''''' : forall (b d g h : Point) (AB CD EF : Line),
  distinct_points_on_line g b AB /\ distinct_points_on_line h d CD /\
  distinct_points_on_line g h EF /\
  same_side b d EF /\ ~ intersects_line AB CD ->
  angle b g h + angle g h d = right_angle + right_angle.
Proof.
  euclid_intros.
  euclid_apply (extend_point AB b g) as a.
  euclid_apply (extend_point CD d h) as c.
  euclid_apply (extend_point EF g h) as f.
  euclid_apply (extend_point EF h g) as e.
  euclid_apply (proposition_29 a b c d e f g h AB CD EF).
  euclid_finish.
Qed.

End Prop29.

Print Assumptions proposition_29.
Print Assumptions proposition_29'.
Print Assumptions proposition_29''.
Print Assumptions proposition_29'''.
Print Assumptions proposition_29''''.
Print Assumptions proposition_29'''''.
