(** * Euclid, Elements, Book I, Proposition 42

    "To construct, in a given rectilineal angle, a parallelogram equal
    to a given triangle."

    Port of LeanEuclid's Book/Prop42.lean, step for step: bisect bc at e
    (I.10); on ec make the angle cef equal to the given angle (I.23′);
    through a draw ag parallel to bc (I.31), meeting ef at f; through c
    draw cg parallel to ef, meeting ag at g; fgec is a parallelogram; the
    triangles abe and aec are equal (I.38), and the parallelogram fgec
    is double the triangle aec (I.41), so it equals the triangle abc.
    42′ is the same construction with the midpoint e given; 42″ and 42‴
    first copy the triangle onto the given line hi, so that the
    parallelogram stands on hi, beyond i.

    The extra steps are what LeanEuclid's SMT-backed [euclid_apply] and
    [euclid_finish] find by themselves:
      - that ef meets ag, and that cg meets ag: LeanEuclid's SMT theory
        has Playfair ([parallel_line_unique]); here
        [parallel_transversal_meets] (Book1_Prop30.v), as ef (resp. cg)
        passes through a point of bc and is not bc;
      - fgec is a parallelogram ([fp_intro], Book1_Prop34.v; LeanEuclid
        uses [parallelogram_same_side]); the parallels are turned round
        with [not_intersects_sym] (not [intersection_symm]);
      - f is on a's side of bc ([same_side_of_parallel]), so on the ray
        of the constructed angle ([equal_angles]);
      - the triangle abc is abe plus aec ([sum_areas_if]);
      - in 42″/42‴: kj is the sum ki + ij, the copied triangle lkj
        equals abc in area ([area_congruence]), and l is on x's side of
        hi, being on the ray kl′ ([ray_same_side], Book1_Extend.v).

    Deviations from LeanEuclid:
      - The angle hypothesis "0 < ∠d₁d₂d₃ < 2 right angles" is replaced
        by [D12 <> D23], as in our I.23 (see Book1_Prop23.v): Euclid's
        Def. I.8 makes an angle the inclination of two lines that are
        not in a straight line, and E cannot give a straight angle a
        size without LeanEuclid's extra [flat_angle] axioms.
      - LeanEuclid's [extend_point_longer] + I.3 (in 42″, 42‴) is
        replaced by Euclid's circle construction ([extend_by],
        [lay_off_on_ray], Book1_Extend.v).  LeanEuclid puts k on the
        ray ih; only "i is between k and j" is used, so here k is laid
        off beyond i from j ([extend_by]) and that is immediate.
      - In 42″ (no side given), LeanEuclid's I.23 gives a point l′ that
        E's SMT knows is off hi; our I.23 does not say so, so 42″ takes
        any point off hi ([exists_point_off_line]) and uses 42‴.
      - 42 is 42′ after I.10, instead of repeating the construction. *)

From SystemE Require Import Tactics Polygon Book1_Prop4 Book1_Prop10
  Book1_Prop23 Book1_Prop30 Book1_Prop31 Book1_Prop34 Book1_Prop38
  Book1_Prop41 Book1_Extend.

Section Prop42.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_42' : forall (a b c d1 d2 d3 e : Point)
    (AB BC AC D12 D23 : Line),
  form_triangle a b c AB BC AC /\ form_rectilinear_angle d1 d2 d3 D12 D23 /\
  between b e c /\ length b e = length e c /\ D12 <> D23 ->
  exists (f g : Point) (FG EF CG : Line), same_side a f BC /\
    form_parallelogram f g e c FG BC EF CG /\
    angle c e f = angle d1 d2 d3 /\ area f e c + area f c g = area a b c.
Proof.
  euclid_intros.
  euclid_apply (line_from_points a e) as AE.
  euclid_apply (proposition_23' e c d2 d1 d3 a BC D12 D23) as fn.
  euclid_apply (line_from_points e fn) as EF.
  euclid_apply (proposition_31 a b c BC) as AG.
  euclid_apply (not_intersects_sym AG BC).
  euclid_apply (parallel_off AG BC e).
  euclid_apply (parallel_off AG BC c).
  euclid_apply (parallel_transversal_meets e BC AG EF).
  euclid_apply (intersection_lines EF AG) as f.
  euclid_apply (parallel_off BC AG f).
  euclid_apply (same_side_of_parallel BC AG a f).
  euclid_apply (equal_angles e c c f fn BC EF).
  euclid_apply (proposition_31 c e f EF) as CG.
  euclid_apply (not_intersects_sym CG EF).
  euclid_apply (parallel_off CG EF e).
  euclid_assert (CG <> BC).
  euclid_apply (parallel_transversal_meets c BC AG CG).
  euclid_apply (intersection_lines CG AG) as g.
  euclid_apply (fp_intro f g e c AG BC EF CG).
  euclid_apply (proposition_38 a b e a e c AG BC AB AE AE AC).
  euclid_apply (proposition_41 f e c g a AG BC EF CG AE AC).
  euclid_apply (sum_areas_if b c e a BC).
  exists f, g, AG, EF, CG.
  euclid_finish.
Qed.

Theorem proposition_42 : forall (a b c d1 d2 d3 : Point)
    (AB BC AC D12 D23 : Line),
  form_triangle a b c AB BC AC /\ form_rectilinear_angle d1 d2 d3 D12 D23 /\
  D12 <> D23 ->
  exists (f g e c' : Point) (FG EC EF CG : Line),
    form_parallelogram f g e c' FG EC EF CG /\
    angle c' e f = angle d1 d2 d3 /\ area f e c' + area f c' g = area a b c.
Proof.
  euclid_intros.
  euclid_apply (proposition_10 b c BC) as e.
  euclid_apply (proposition_42' a b c d1 d2 d3 e AB BC AC D12 D23)
    as f g FG EF CG.
  exists f, g, e, c, FG, BC, EF, CG.
  euclid_finish.
Qed.

Theorem proposition_42''' : forall (a b c d1 d2 d3 h i x : Point)
    (AB BC AC D12 D23 HI : Line),
  form_triangle a b c AB BC AC /\ form_rectilinear_angle d1 d2 d3 D12 D23 /\
  ~ on_line x HI /\ D12 <> D23 /\ distinct_points_on_line h i HI ->
  exists (f g j : Point) (FG FI GJ : Line), same_side f x HI /\
    between h i j /\ form_parallelogram f g i j FG HI FI GJ /\
    angle j i f = angle d1 d2 d3 /\ area f i j + area f j g = area a b c.
Proof.
  euclid_intros.
  euclid_apply (proposition_10 b c BC) as e.
  euclid_apply (extend_by h i e c HI) as j.
  euclid_apply (extend_by j i e c HI) as k.
  euclid_assert (between k i j).
  euclid_apply (proposition_23' k j b a c x HI AB BC) as l'.
  euclid_apply (line_from_points k l') as KL.
  euclid_apply (lay_off_on_ray k l' a b KL) as l.
  euclid_apply (line_from_points l j) as LJ.
  euclid_apply (equal_angles k j j l l' HI KL).
  euclid_apply (between_if k i j).
  euclid_apply (between_if b e c).
  euclid_apply (proposition_4 k j l b c a HI LJ KL BC AC AB).
  euclid_apply (area_congruence k j l b c a).
  euclid_apply (proposition_42' l k j d1 d2 d3 i KL HI LJ D12 D23)
    as f g FG FI GJ.
  euclid_assert (~ on_line l HI).
  euclid_apply (ray_same_side k l l' HI KL).
  euclid_assert (area l k j = area a b c).
  exists f, g, j, FG, FI, GJ.
  euclid_finish.
Qed.

Theorem proposition_42'' : forall (a b c d1 d2 d3 h i : Point)
    (AB BC AC D12 D23 HI : Line),
  form_triangle a b c AB BC AC /\ form_rectilinear_angle d1 d2 d3 D12 D23 /\
  D12 <> D23 /\ distinct_points_on_line h i HI ->
  exists (f g j : Point) (FG FI GJ : Line), between h i j /\
    form_parallelogram f g i j FG HI FI GJ /\
    angle j i f = angle d1 d2 d3 /\ area f i j + area f j g = area a b c.
Proof.
  euclid_intros.
  euclid_apply (exists_point_off_line HI) as x.
  euclid_apply (proposition_42''' a b c d1 d2 d3 h i x AB BC AC D12 D23 HI)
    as f g j FG FI GJ.
  exists f, g, j, FG, FI, GJ.
  euclid_finish.
Qed.

End Prop42.

Print Assumptions proposition_42'.
Print Assumptions proposition_42.
Print Assumptions proposition_42'''.
Print Assumptions proposition_42''.
