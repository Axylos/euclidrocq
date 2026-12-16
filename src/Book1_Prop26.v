(** * Euclid, Elements, Book I, Proposition 26

    "If two triangles have the two angles equal to two angles
    respectively, and one side equal to one side, namely, either the side
    adjoining the equal angles, or that subtending one of the equal
    angles, they will also have the remaining sides equal to the remaining
    sides and the remaining angle to the remaining angle."

    Port of LeanEuclid's Book/Prop26.lean, step for step:
      - (ASA, bc = ef) if ab and de differ, cut off from the greater a
        part equal to the less (I.3); I.4 then makes a part of an angle
        equal to the whole; so ab = de, and I.4 finishes;
      - (AAS, ab = de) if bc and ef differ, cut off from the greater a
        part equal to the less (I.3); I.4 then makes an exterior angle of
        a triangle equal to an interior and opposite one, against I.16;
        so bc = ef, and I.4 finishes.
    The second case of each ("omitted by Euclid") is the mirror image.
    LeanEuclid's [split_ors] is [euclid_cases (A \/ B)], its classical
    [by_cases] is [euclid_cases] on [<] (constructive).
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: renaming angles along rays ([equal_angles]); for ASA, the
    angle sum at the vertex ([sum_angles_onlyif]) and that the remaining
    part is not zero ([angle_pos]). *)

From SystemE Require Import Tactics Book1_Prop3 Book1_Prop4 Book1_Prop16.

Section Prop26.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_26 : forall (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  form_triangle a b c AB BC AC /\ form_triangle d e f DE EF DF /\
  angle a b c = angle d e f /\ angle b c a = angle e f d /\
  (length b c = length e f \/ length a b = length d e) ->
  length a b = length d e /\ length b c = length e f /\
  length a c = length d f /\ angle b a c = angle e d f.
Proof.
  euclid_intros.
  euclid_cases (length b c = length e f \/ length a b = length d e).
  - euclid_have (length a b = length d e).
    { euclid_by_contra.
      euclid_cases (length d e < length a b).
      + euclid_apply (proposition_3 b a e d AB DE) as g.
        euclid_apply (line_from_points g c) as GC.
        euclid_apply (equal_angles b a g c c AB BC).
        euclid_apply (proposition_4 b g c e d f AB GC BC DE DF EF).
        euclid_apply (sum_angles_onlyif c b a g BC AC).
        euclid_apply (angle_pos c a g AC).
        euclid_finish.
      + (* Omitted by Euclid. *)
        euclid_apply (proposition_3 e d b a DE AB) as g.
        euclid_apply (line_from_points g f) as GF.
        euclid_apply (equal_angles e d g f f DE EF).
        euclid_apply (proposition_4 e g f b a c DE GF EF AB AC BC).
        euclid_apply (sum_angles_onlyif f e d g EF DF).
        euclid_apply (angle_pos f d g DF).
        euclid_finish. }
    euclid_apply (proposition_4 b a c e d f AB AC BC DE DF EF).
    euclid_finish.
  - euclid_have (length b c = length e f).
    { euclid_by_contra.
      euclid_cases (length e f < length b c).
      + euclid_apply (proposition_3 b c e f BC EF) as h.
        euclid_apply (line_from_points a h) as AH.
        euclid_apply (equal_angles b c h a a BC AB).
        euclid_apply (proposition_4 b a h e d f AB AH BC DE DF EF).
        euclid_apply (proposition_16 a c h b AC BC AH).
        euclid_apply (equal_angles c h b a a BC AC).
        euclid_finish.
      + (* Omitted by Euclid. *)
        euclid_apply (proposition_3 e f b c EF BC) as h.
        euclid_apply (line_from_points d h) as DH.
        euclid_apply (equal_angles e f h d d EF DE).
        euclid_apply (proposition_4 e d h b a c DE DH EF AB AC BC).
        euclid_apply (proposition_16 d f h e DF EF DH).
        euclid_apply (equal_angles f h e d d EF DF).
        euclid_finish. }
    euclid_apply (proposition_4 b a c e d f AB AC BC DE DF EF).
    euclid_finish.
Qed.

End Prop26.

Print Assumptions proposition_26.
