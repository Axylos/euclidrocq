(** * Euclid, Elements, Book I, Proposition 45

    "To construct, in a given rectilineal angle, a parallelogram equal
    to a given rectilineal figure."

    Port of LeanEuclid's Book/Prop45.lean, step for step: cut the figure
    abcd by the diameter db; make the parallelogram fkhg equal to the
    triangle abd, in the given angle (I.42); apply to gh the
    parallelogram ghml equal to the triangle dbc, in the same angle
    (I.44); the angles khg, ghm make two right angles (I.29), so kh, hm
    are in a straight line (I.14); likewise fg, gl (I.29, I.14); so fkml
    is a parallelogram (I.34, I.30, I.33), equal to the whole figure.

    LeanEuclid's proof body is the lemma [p45_merge] here: a
    parallelogram in the given angle, and a triangle, give a
    parallelogram in that angle equal to both.  Its input and output have
    the same shape, so it can be repeated, as Euclid's "similarly for any
    rectilineal figure" asks:
      - [proposition_45] is LeanEuclid's statement (the figure abcd as
        the two triangles abd, dbc): I.42, then [p45_merge] once;
      - [proposition_45_figure] is Euclid's statement for any figure,
        given as a cutting into triangles along diagonals (Figures.v's
        [figure_area_via]): I.42 on the first triangle, then [p45_merge]
        for each further one.  Only the given cutting is used, so no
        appeal is made to the area of a figure being independent of the
        cutting (De Zolt), which is proved here only for 3 and 4
        vertices.  The two helper lemmas for it ([nondeg_form_triangle]
        and the induction [p45_list]), and the unpacking of the cutting
        in [proposition_45_figure], use plain tactics ([intros],
        [destruct], [induction], [subst]), since they work on lists.

    The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
    finds by itself:
      - the convexity facts of the two parallelograms ([fp_facts],
        Book1_Prop34.v; LeanEuclid's SMT theory has the extra axiom
        [parallelogram_same_side]); so f and k are on the opposite side
        of gh from m and l;
      - g is between f and l, and h between k and m ([pasch_4]); then
        the parallelogram fkml is the sum of fkhg and ghml (Polygon.v's
        theorem [sum_parallelograms_area], an axiom in LeanEuclid);
      - k is not on lm, lm being parallel to gh ([same_side_of_parallel]);
        fl and km are parallel, by I.30 with gh, so fkml is a
        parallelogram ([fp_intro]; I.33 is then not needed);
      - the angle fkm is the angle fkh ([equal_angles]).

    Deviations from LeanEuclid:
      - The angle hypothesis "0 < ∠e₁e₂e₃ < 2 right angles" is replaced
        by [E12 <> E23], as in our I.23, I.42 and I.44 (Euclid's
        Def. I.8; see Book1_Prop23.v).
      - LeanEuclid's hypothesis "a, c on opposite sides of db" is kept
        in [proposition_45] but not used (it says abcd is a figure cut
        by its diameter; the construction does not need it). *)

From Coq Require Import List.
From SystemE Require Import Tactics Polygon Figures Book1_Prop14
  Book1_Prop29 Book1_Prop30 Book1_Prop34 Book1_Prop42 Book1_Prop44.
Import ListNotations.

Section Prop45.
Context `{SystemE}.
Open Scope mag_scope.

(** A parallelogram fghk in the angle e₁e₂e₃, and a triangle xyz, give a
    parallelogram flkm in that angle equal to both. *)
Lemma p45_merge : forall (f g k h x y z e1 e2 e3 : Point)
    (FG KH FK GH XY YZ ZX E12 E23 : Line),
  form_parallelogram f g k h FG KH FK GH /\ angle h k f = angle e1 e2 e3 /\
  form_triangle x y z XY YZ ZX /\
  form_rectilinear_angle e1 e2 e3 E12 E23 /\ E12 <> E23 ->
  exists (l m : Point) (LM : Line),
    form_parallelogram f l k m FG KH FK LM /\
    angle m k f = angle e1 e2 e3 /\
    area f k m + area f m l = area f k h + area f h g + area x y z.
Proof.
  euclid_intros.
  euclid_apply (fp_facts f g k h FG KH FK GH).
  euclid_apply (proposition_44' g h x y z e1 e2 e3 k GH XY YZ ZX E12 E23)
    as m l HM GL LM.
  euclid_apply (fp_facts h m g l HM GL GH LM).
  (* kh, hm in a straight line *)
  euclid_assert (angle h k f = angle g h m).
  euclid_apply (proposition_29''''' f g k h FK GH KH).
  euclid_assert (angle g h k + angle g h m = right_angle + right_angle).
  euclid_apply (proposition_14 g h k m GH KH HM).
  (* fg, gl in a straight line *)
  euclid_assert (opposite_sides f m GH).
  euclid_apply (proposition_29''' f m g h FG HM GH).
  euclid_apply (not_intersects_sym HM GL).
  euclid_apply (proposition_29''''' l m g h GL HM GH).
  euclid_assert (angle h g f + angle h g l = right_angle + right_angle).
  euclid_assert (opposite_sides f l GH).
  euclid_apply (proposition_14 h g f l GH FG GL).
  (* fkml is a parallelogram *)
  euclid_apply (pasch_4 f g l GH FG).
  euclid_apply (pasch_4 k h m GH KH).
  euclid_apply (not_intersects_sym GH LM).
  euclid_have (~ on_line k LM).
  { euclid_by_contra.
    euclid_apply (same_side_of_parallel GH LM k m).
    euclid_finish. }
  euclid_apply (proposition_30 FK LM GH).
  euclid_apply (fp_intro f l k m FG KH FK LM).
  (* the angle, and the sum of the areas *)
  euclid_apply (equal_angles k f f h m FK KH).
  euclid_apply (sum_parallelograms_area f l k m g h FG KH FK LM).
  exists l, m, LM.
  euclid_finish.
Qed.

Theorem proposition_45 : forall (a b c d e1 e2 e3 : Point)
    (AB BC CD AD DB E12 E23 : Line),
  form_triangle a b d AB DB AD /\ form_triangle b c d BC CD DB /\
  opposite_sides a c DB /\ form_rectilinear_angle e1 e2 e3 E12 E23 /\
  E12 <> E23 ->
  exists (f l k m : Point) (FL KM FK LM : Line),
    form_parallelogram f l k m FL KM FK LM /\
    angle f k m = angle e1 e2 e3 /\
    area f k m + area f l m = area a b d + area d b c.
Proof.
  euclid_intros.
  euclid_apply (proposition_42 a b d e1 e2 e3 AB DB AD E12 E23)
    as f g k h FG KH FK GH.
  euclid_apply (p45_merge f g k h d b c e1 e2 e3 FG KH FK GH DB BC CD E12
    E23) as l m LM.
  euclid_apply (fp_facts f l k m FG KH FK LM).
  exists f, l, k, m, FG, KH, FK, LM.
  euclid_finish.
Qed.

(** A genuine triangle has its three sides. *)
Lemma nondeg_form_triangle : forall (x y z : Point),
  nondeg x y z -> exists XY YZ ZX : Line, form_triangle x y z XY YZ ZX.
Proof.
  intros x y z (Hxy & L & HxL & HyL & HzL).
  euclid_assert (y <> z /\ z <> x).
  euclid_apply (line_from_points y z) as YZ.
  euclid_apply (line_from_points z x) as ZX.
  exists L, YZ, ZX.
  euclid_finish.
Qed.

(** By induction on the triangles: a parallelogram in the given angle
    equal to all of them. *)
Lemma p45_list : forall (T : list triangle) (e1 e2 e3 : Point)
    (E12 E23 : Line),
  T <> [] -> Forall tri_nondeg T ->
  form_rectilinear_angle e1 e2 e3 E12 E23 -> E12 <> E23 ->
  exists (f g k h : Point) (FG KH FK GH : Line),
    form_parallelogram f g k h FG KH FK GH /\
    angle h k f = angle e1 e2 e3 /\
    area f k h + area f h g = tris_area T.
Proof.
  intros T e1 e2 e3 E12 E23.
  induction T as [| [[x y] z] r IH]; intros Hne Hnd Hang HE.
  - exfalso. apply Hne. reflexivity.
  - inversion Hnd as [| t r' Ht Hr]; subst.
    destruct (nondeg_form_triangle x y z Ht) as (XY & YZ & ZX & Htri).
    destruct r as [| t r].
    + euclid_apply (proposition_42 x y z e1 e2 e3 XY YZ ZX E12 E23)
        as f g k h FG KH FK GH.
      exists f, g, k, h, FG, KH, FK, GH.
      simpl. euclid_finish.
    + destruct IH as (f & g & k & h & FG & KH & FK & GH & Hfp & Ha & Hs);
        [discriminate | exact Hr | exact Hang | exact HE |].
      euclid_apply (p45_merge f g k h x y z e1 e2 e3 FG KH FK GH XY YZ ZX
        E12 E23) as l m LM.
      exists f, l, k, m, FG, KH, FK, LM.
      change (tris_area ((x, y, z) :: t :: r))
        with (area x y z + tris_area (t :: r)).
      rewrite <- Hs.
      euclid_finish.
Qed.

(** Euclid's statement: a parallelogram, in a given angle, equal to a
    given rectilineal figure (cut into triangles by diagonals). *)
Theorem proposition_45_figure : forall (ps : list Point) (T : list triangle)
    (A : Area) (e1 e2 e3 : Point) (E12 E23 : Line),
  figure_area_via ps T A /\ form_rectilinear_angle e1 e2 e3 E12 E23 /\
  E12 <> E23 ->
  exists (f l k m : Point) (FL KM FK LM : Line),
    form_parallelogram f l k m FL KM FK LM /\
    angle f k m = angle e1 e2 e3 /\ area f k m + area f l m = A.
Proof.
  intros ps T A e1 e2 e3 E12 E23 ((HD & HA) & Hang & HE).
  destruct (p45_list T e1 e2 e3 E12 E23 (dissected_nonnil ps T HD)
    (dissected_tris_nondeg ps T HD) Hang HE)
    as (f & g & k & h & FG & KH & FK & GH & Hfp & Ha & Hs).
  subst A.
  euclid_apply (fp_facts f g k h FG KH FK GH).
  exists f, g, k, h, FG, KH, FK, GH.
  euclid_finish.
Qed.

End Prop45.

Print Assumptions p45_merge.
Print Assumptions proposition_45.
Print Assumptions proposition_45_figure.
Print Assumptions nondeg_form_triangle.
Print Assumptions p45_list.
