(** * Euclid, Elements, Book I, Proposition 35

    "Parallelograms which are on the same base and in the same parallels
    equal one another."

    Port of LeanEuclid's Book/Prop35.lean, step for step, with the
    deviations below: ad = bc = ef (I.34), so
    ae = df; the angles eab and fdc are equal (I.29, exterior angle); so
    the triangles eab and fdc are equal (I.4).  LeanEuclid then closes
    the area step with its SMT [euclid_finish], whose theory contains the
    extra axioms [parallelogram_area], [sum_parallelograms_area] and
    [parallelogram_same_side]; here the area step is EUCLID'S OWN
    (Joyce): from the equal triangles eab and fdc subtract the common
    triangle dge, so the trapezia abgd and egcf are equal; add the
    triangle gbc.  Each "add"/"subtract" is the transfer rule
    [sum_areas_if] (six uses), and the subtraction is magnitude
    arithmetic.
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself: the convexity facts of the two parallelograms (bridge
    lemmas of Book1_Prop34.v); g lies between d and c and between b and
    e ([pasch_4]: d, c are on opposite sides of eb, since d, f are and f,
    c are not; b, e on opposite sides of cd, since a, e are and a, b are
    not); the triangles are equal in area ([area_congruence]); the
    angle dab is the angle eab ([equal_angles]).

    35' (LeanEuclid's variant, without the order of a, d, e, f) is split
    by contradiction on the area equation (so the case splits are
    constructive).  Deviation: LeanEuclid splits on between a d f, then
    a = e, then between e f a; here the split is on e = a, then on the
    side of ab that e is on, which needs fewer betweenness facts:
      - e = a: then f = d (same ray, same length), and the two sums are
        the two diagonal decompositions of one parallelogram (Polygon.v's
        theorem [parallelogram_area]);
      - e on c's side of ab ([p35_core]): e beyond d (35 itself; that f
        is beyond e is [triple_incidence_1] at b), e = d, or e between a
        and d (the overlapping case: the trapezium ebcd is cut both ways,
        Polygon.v's [cquad_area_diag_indep]; that d is between e and f
        takes work: e is between a and f ([pasch_4]), so d, f are on one
        side of e ([same_side_pigeon_hole] at eb), and f between e and d
        would make ed > ef = ad > ed);
      - otherwise a is on c's side of eb ([triple_incidence_2]), and
        [p35_core] applies with the two parallelograms exchanged.
    No use is made of LeanEuclid's extra axioms. *)

From SystemE Require Import Tactics Polygon Book1_Prop4 Book1_Prop29
  Book1_Prop34.

Section Prop35.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_35 : forall (a b c d e f g : Point)
    (AF BC AB CD EB FC : Line),
  form_parallelogram a d b c AF BC AB CD /\
  form_parallelogram e f b c AF BC EB FC /\
  between a d e /\ between d e f /\ on_line g CD /\ on_line g EB ->
  area a b d + area d b c = area e b c + area e c f.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a d b c AF BC AB CD).
  euclid_apply (fp_facts e f b c AF BC EB FC).
  euclid_apply (proposition_34' a d b c AF BC AB CD).
  euclid_apply (proposition_34' e f b c AF BC EB FC).
  euclid_assert (length a e = length d f).
  euclid_apply (proposition_29'''' c b f d a CD AB AF).
  euclid_apply (equal_angles a d e b b AF AB).
  euclid_apply (proposition_4 a e b d f c AF EB AB AF FC CD).
  euclid_apply (area_congruence a e b d f c).
  (* g is between b and e, and between d and c *)
  euclid_assert (~ same_side b e CD).
  euclid_apply (pasch_4 b g e CD EB).
  euclid_assert (~ same_side d c EB).
  euclid_apply (pasch_4 d g c EB CD).
  (* Euclid's subtraction and addition of triangles *)
  euclid_apply (sum_areas_if a e d b AF).
  euclid_apply (sum_areas_if b e g d EB).
  euclid_apply (sum_areas_if d f e c AF).
  euclid_apply (sum_areas_if d c g e CD).
  euclid_apply (sum_areas_if d c g b CD).
  euclid_apply (sum_areas_if b e g c EB).
  euclid_finish.
Qed.

(** e on c's side of ab: e beyond d (Prop. 35), e = d, or e between a
    and d. *)
Lemma p35_core : forall (a b c d e f : Point) (AF BC AB CD EB FC : Line),
  form_parallelogram a d b c AF BC AB CD /\
  form_parallelogram e f b c AF BC EB FC /\ same_side e c AB ->
  area a b d + area d b c = area e b c + area e c f.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a d b c AF BC AB CD).
  euclid_apply (fp_facts e f b c AF BC EB FC).
  euclid_apply (proposition_34' a d b c AF BC AB CD).
  euclid_apply (proposition_34' e f b c AF BC EB FC).
  euclid_apply (same_side_of_parallel BC AF a e).
  euclid_apply (triple_incidence_1 AB EB BC b a e c).
  euclid_by_contra.
  euclid_cases (e = d).
  - (* Omitted by Euclid: the parallelograms share the side dc. *)
    euclid_apply (pasch_4 a d f EB AF).
    euclid_apply (proposition_29'''' c b f d a CD AB AF).
    euclid_apply (proposition_4 a d b d f c AF EB AB AF FC CD).
    euclid_apply (area_congruence a d b d f c).
    euclid_finish.
  - euclid_apply (between_points a e d AF).
    euclid_cases (between a e d \/ between e a d \/ between a d e).
    + (* Omitted by Euclid: the parallelograms overlap. *)
      euclid_cases (d = f).
      * euclid_finish.
      * (* f is beyond d: e is between a and f, so d and f lie on one
           side of e, and ed < ad = ef. *)
        euclid_apply (pasch_4 a e f EB AF).
        euclid_apply (between_points e d f AF).
        euclid_cases (between e d f \/ between d e f \/ between e f d).
        -- euclid_assert (between a d f).
           euclid_apply (proposition_29'''' c b f d a CD AB AF).
           euclid_apply (equal_angles a d e b b AF AB).
           euclid_apply (proposition_4 a e b d f c AF EB AB AF FC CD).
           euclid_apply (area_congruence a e b d f c).
           euclid_apply (sum_areas_if a d e b AF).
           euclid_apply (sum_areas_if e f d c AF).
           euclid_apply (cquad_area_diag_indep e d c b AF CD BC EB).
           euclid_finish.
        -- euclid_cases (between d e f \/ between e f d).
           ++ euclid_apply (same_side_pigeon_hole a d f EB).
              euclid_cases (same_side a f EB \/ same_side d f EB);
                euclid_finish.
           ++ euclid_apply (between_if e f d).
              euclid_apply (between_if a e d).
              euclid_finish.
    + euclid_cases (between e a d \/ between a d e).
      * euclid_finish.
      * euclid_apply (pasch_4 d e f EB AF).
        euclid_apply (intersection_lines_opposing b e CD EB).
        euclid_apply (intersection_lines CD EB) as g.
        euclid_apply (proposition_35 a b c d e f g AF BC AB CD EB FC).
        euclid_finish.
Qed.

Theorem proposition_35' : forall (a b c d e f : Point)
    (AF BC AB CD EB FC : Line),
  form_parallelogram a d b c AF BC AB CD /\
  form_parallelogram e f b c AF BC EB FC ->
  area a b d + area d b c = area e b c + area e c f.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a d b c AF BC AB CD).
  euclid_apply (fp_facts e f b c AF BC EB FC).
  euclid_apply (proposition_34' a d b c AF BC AB CD).
  euclid_apply (proposition_34' e f b c AF BC EB FC).
  euclid_apply (parallelogram_area a d b c AF BC AB CD).
  euclid_apply (parallelogram_area e f b c AF BC EB FC).
  euclid_cases (e = a).
  - euclid_apply (same_ray_eq a d f AF).
    euclid_finish.
  - euclid_by_contra.
    euclid_cases (same_side e c AB).
    + euclid_apply (p35_core a b c d e f AF BC AB CD EB FC).
      euclid_finish.
    + euclid_apply (same_side_of_parallel BC AF a e).
      euclid_apply (triple_incidence_2 BC AB EB b c a e).
      euclid_apply (p35_core e b c f a d AF BC EB FC AB CD).
      euclid_finish.
Qed.

End Prop35.

Print Assumptions proposition_35.
Print Assumptions p35_core.
Print Assumptions proposition_35'.
