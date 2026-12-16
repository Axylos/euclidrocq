(** * Euclid, Elements, Book I, Proposition 27

    "If a straight line falling on two straight lines make the alternate
    angles equal to one another, the straight lines will be parallel to
    one another."

    Port of LeanEuclid's Book/Prop27.lean, step for step: suppose ae and
    fd meet at g; produce ae beyond e to b; if g is on b's side of ef,
    the triangle gef has the exterior angle aef equal to the interior and
    opposite angle efg, against I.16; if g is on a's side (omitted by
    Euclid), the same with the exterior angle efd.
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: g is not on ef (it would be e, and then d would be on ef);
    which side of ef each of a, b, d, g is on ([same_side_pigeon_hole]);
    the order of g, e, a (resp. g, f, d) on its line ([pasch_4]); and
    renaming the angles efg = efd (resp. feg = fea) along rays
    ([equal_angles]). *)

From SystemE Require Import Tactics Book1_Prop16.

Section Prop27.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_27 : forall (a d e f : Point) (AE FD EF : Line),
  distinct_points_on_line a e AE /\ distinct_points_on_line f d FD /\
  distinct_points_on_line e f EF /\ opposite_sides a d EF /\
  angle a e f = angle e f d ->
  ~ intersects_line AE FD.
Proof.
  euclid_intros.
  euclid_apply (extend_point AE a e) as b.
  euclid_apply (intersection_lines AE FD) as g.
  euclid_have (~ on_line g EF).
  { intro. euclid_finish. }
  euclid_apply (same_side_pigeon_hole a d b EF).
  euclid_cases (same_side g b EF).
  - euclid_assert (same_side d b EF).
    euclid_assert (~ same_side g a EF).
    euclid_apply (pasch_4 g e a EF AE).
    euclid_apply (proposition_16 f g e a FD AE EF).
    euclid_apply (equal_angles f e e g d EF FD).
    euclid_finish.
  - (* Omitted by Euclid. *)
    euclid_apply (same_side_pigeon_hole g b a EF).
    euclid_assert (~ same_side g d EF).
    euclid_apply (pasch_4 g f d EF FD).
    euclid_apply (proposition_16 e g f d AE FD EF).
    euclid_apply (equal_angles e f f g a EF AE).
    euclid_finish.
Qed.

End Prop27.

Print Assumptions proposition_27.
