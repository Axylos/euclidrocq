(** * Euclid, Elements, Book I, Proposition 46

    "On a given straight line to describe a square."

    Port of LeanEuclid's Book/Prop46.lean, step for step: draw ac at
    right angles to ab (I.11); cut off ad equal to ab on it (I.3);
    through d draw de parallel to ab, and through b draw be parallel to
    ad (I.31), meeting at e; adeb is a parallelogram, so its opposite
    sides and angles are equal (I.34), and the angles at a and d make two
    right angles (I.29); so all four angles are right and all four sides
    equal.

    The extra steps are what LeanEuclid's SMT-backed [euclid_apply] and
    [euclid_finish] find by themselves:
      - that de meets be: LeanEuclid's SMT theory has Playfair
        ([parallel_line_unique]); here [parallel_transversal_meets]
        (Book1_Prop30.v), as de passes through d, on ad, and is not ad;
      - the parallels turned round with [not_intersects_sym] (not
        [intersection_symm]) and their points off each other
        ([parallel_off]);
      - deab is a parallelogram ([fp_intro], Book1_Prop34.v; LeanEuclid
        uses [parallelogram_same_side]), with e on b's side of ad
        ([fp_facts]);
      - d is on c′'s side of ab ([ray_same_side], Book1_Extend.v), so
        the angle bad is the right angle bac′ ([equal_angles]); in 46′
        d is then opposite x.

    Deviation from LeanEuclid: [extend_point_longer] + I.3 (a point c on
    ac′ beyond ab's length, then ad cut off from ac) is replaced by
    Euclid's circle construction [lay_off_on_ray] (Book1_Extend.v),
    which lays off ad = ab on the ray ac′ directly.  46 is derived from
    46′ (a point off ab is taken with [exists_point_off_line]), as our
    I.42″ and I.44. *)

From SystemE Require Import Tactics Polygon Book1_Extend Book1_Prop11
  Book1_Prop29 Book1_Prop30 Book1_Prop31 Book1_Prop34.

Section Prop46.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_46' : forall (a b x : Point) (AB : Line),
  ~ on_line x AB /\ distinct_points_on_line a b AB ->
  exists (d e : Point) (DE AD BE : Line), opposite_sides d x AB /\
    form_parallelogram d e a b DE AB AD BE /\
    length d e = length a b /\ length a d = length a b /\
    length b e = length a b /\
    angle b a d = right_angle /\ angle a d e = right_angle /\
    angle a b e = right_angle /\ angle b e d = right_angle.
Proof.
  euclid_intros.
  euclid_apply (proposition_11''' a b x AB) as c'.
  euclid_apply (line_from_points a c') as AC.
  euclid_apply (lay_off_on_ray a c' a b AC) as d.
  euclid_apply (ray_same_side a d c' AB AC).
  euclid_apply (equal_angles a b b d c' AB AC).
  euclid_apply (proposition_31 d a b AB) as DE.
  euclid_apply (proposition_31 b a d AC) as BE.
  euclid_apply (not_intersects_sym DE AB).
  euclid_apply (not_intersects_sym BE AC).
  euclid_apply (parallel_off DE AB a).
  euclid_apply (parallel_off BE AC d).
  euclid_apply (parallel_transversal_meets d AC BE DE).
  euclid_apply (intersection_lines DE BE) as e.
  euclid_apply (fp_intro d e a b DE AB AC BE).
  euclid_apply (fp_facts d e a b DE AB AC BE).
  euclid_apply (proposition_34' d e a b DE AB AC BE).
  euclid_apply (proposition_29''''' e b d a DE AB AC).
  exists d, e, DE, AC, BE.
  euclid_finish.
Qed.

Theorem proposition_46 : forall (a b : Point) (AB : Line),
  distinct_points_on_line a b AB ->
  exists (d e : Point) (DE AD BE : Line),
    form_parallelogram d e a b DE AB AD BE /\
    length d e = length a b /\ length a d = length a b /\
    length b e = length a b /\
    angle b a d = right_angle /\ angle a d e = right_angle /\
    angle a b e = right_angle /\ angle b e d = right_angle.
Proof.
  euclid_intros.
  euclid_apply (exists_point_off_line AB) as x.
  euclid_apply (proposition_46' a b x AB) as d e DE AD BE.
  exists d, e, DE, AD, BE.
  euclid_finish.
Qed.

End Prop46.

Print Assumptions proposition_46'.
Print Assumptions proposition_46.
