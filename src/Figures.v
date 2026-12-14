(** * Figures.v: rectilinear figures with any number of sides (for I.45)

    ** Design

    Euclid's "rectilineal figure" (Def. I.19) is never given an area of
    its own.  In I.45 he takes the figure ABCD, draws the diameter DB,
    and works with the TRIANGLES so obtained: a parallelogram is applied
    to each (I.44) and they are added up.  The same happens in II.14 and
    VI.25.  So the object Euclid reasons with is a figure TOGETHER WITH
    a cutting of it into triangles by diameters (diagonals).  That is
    what is represented here.

    - A figure is a list of vertices [ps : list Point] in cyclic order.
    - [dissected ps T]: the list of triangles [T] is a cutting of the
      figure [ps] by diagonals.  Inductively, Euclid's way of drawing
      diameters:
        * a nondegenerate triangle [a; b; c] is cut into itself;
        * relabelling the start vertex ([rotate1]) keeps a cutting;
        * GLUING along a diagonal: if [a :: xs ++ [b]] is cut by T1 and
          [b :: ys ++ [a]] by T2, and the line ab has every vertex of
          xs strictly on the other side from every vertex of ys, then
          the figure [a :: xs ++ b :: ys] is cut by [T1 ++ T2].
      The side condition is exactly what makes the two parts lie in
      opposite closed half-planes of ab, so they do not overlap, meet
      only along ab, and their union is the figure whose boundary is
      a, xs, b, ys.  Thus every [dissected] figure is a genuine simple
      polygon cut into nonoverlapping triangles.  Restriction: a
      diagonal whose LINE (not just segment) crosses the figure elsewhere
      is not admitted.  All diagonal cuttings of convex figures (a fact
      of geometry, not proved here for n > 4), and
      Euclid's cutting of ABCD by DB in I.45, satisfy it.
    - Area: [tris_area T] (Polygon.v), the sum of the triangles.
      [figure_area_via ps T A] says "A is the area of figure ps as cut
      by T"; [figure_area ps A] is its existential closure.  Both are
      RELATIONS.  NO lemma or axiom says that two cuttings of the same
      figure give the same total: that is De Zolt's postulate
      (Hilbert, Grundlagen ch. IV; COVERAGE trap T4), a deep theorem
      that Euclid assumes silently.

    ** What is proved (definitions vs theorems)

    Definitions: [nondeg], [separates], [dissected], [figure_area_via],
    [figure_area].  Theorems (no axioms beyond the SystemE context):
    - [figure_area_via_sum]: the area of a figure is the sum over its
      triangles; [tris_area_app]: gluing adds areas;
      [figure_area_glue]: the area of a figure cut along a diagonal is
      the sum of the areas of the two parts (each with its own cutting).
    - [dissected_tris_nondeg], [dissected_tris_in], [dissected_nonnil]:
      the pieces are genuine triangles on the figure's vertices, and
      there is at least one.  (I.45: induct on T, applying I.44 to each
      nondegenerate triangle.)
    - Well-definedness, only where it is a theorem of E:
        * triangles: every cutting of [a; b; c] has area [area a b c]
          ([triangle_figure_area_unique]);
        * quadrilaterals, CONVEX OR NOT: every cutting of [a; b; c; d]
          has the same total ([quad_figure_area_unique]).  A cutting is
          along ac or along bd; if both are admissible the diagonals
          cross, and [quad_area_cross] (Polygon.v) applies.
      For five or more vertices independence of the cutting is LEFT
      OPEN (also for convex figures and for fans from different
      vertices).  Statements about such figures must be relative to a
      given cutting, which is how I.45 is stated.
    - Embeddings: triangles, convex quadrilaterals ([cquad], both
      diagonals), parallelograms ([pgram], [pgram_area_is]) and
      Polygon.v's convex-quadrilateral fan areas ([is_polygon_area])
      are figures with the expected area.

    Proof style.  Like Polygon.v this is infrastructure: the proofs are
    list inductions and inversions, which the [euclid_*] tactics of
    Tactics.v do not do, so ordinary Coq tactics are used, plus
    [mag_linear] / [area_canon] for area equations.  Every geometric
    step names the System E rule it uses.  No new axioms, no reals. *)

From Coq Require Import List Lia.
From SystemE Require Import SystemE_Core MagnitudeTactic Polygon.
Import ListNotations.

Local Open Scope mag_scope.

Section Figures.
Context `{SystemE}.

(* ================================================================== *)
(** * 1. Definitions *)

(** A genuine triangle: a, b distinct and c off the line ab.  (Then all
    three are distinct and not collinear.) *)
Definition nondeg (a b c : Point) : Prop :=
  a <> b /\ exists L, on_line a L /\ on_line b L /\ ~ on_line c L.

Definition tri_nondeg (t : triangle) : Prop :=
  let '(x, y, z) := t in nondeg x y z.

(** The line ab strictly separates the vertices xs from the vertices ys. *)
Definition separates (a b : Point) (xs ys : list Point) : Prop :=
  a <> b /\ exists L, on_line a L /\ on_line b L /\
    forall x y, In x xs -> In y ys -> opposite_sides x y L.

(** [T] is a cutting of the figure [ps] into triangles by diagonals. *)
Inductive dissected : list Point -> list triangle -> Prop :=
| dis_tri a b c :
    nondeg a b c -> dissected [a; b; c] [(a, b, c)]
| dis_rot ps T :
    dissected ps T -> dissected (rotate1 ps) T
| dis_glue a b xs ys T1 T2 :
    dissected (a :: xs ++ [b]) T1 ->
    dissected (b :: ys ++ [a]) T2 ->
    separates a b xs ys ->
    dissected (a :: xs ++ b :: ys) (T1 ++ T2).

(** "A is the area of the figure ps, as cut by T." *)
Definition figure_area_via (ps : list Point) (T : list triangle) (A : Area)
  : Prop :=
  dissected ps T /\ A = tris_area T.

(** "A is an area of the figure ps" (for SOME cutting).  Uniqueness is
    a theorem only for 3 and 4 vertices (section 5). *)
Definition figure_area (ps : list Point) (A : Area) : Prop :=
  exists T, figure_area_via ps T A.

(* ================================================================== *)
(** * 2. Basic facts *)

Lemma opposite_sides_symm x y L : opposite_sides x y L -> opposite_sides y x L.
Proof.
  intros (Hx & Hy & Hs). split; [exact Hy | split; [exact Hx |]].
  intro S. apply Hs, same_side_symm, S.
Qed.

Lemma separates_symm a b xs ys : separates a b xs ys -> separates b a ys xs.
Proof.
  intros (Hab & L & HaL & HbL & Hop). split; [exact (not_eq_sym Hab) |].
  exists L. split; [exact HbL | split; [exact HaL |]].
  intros y x Hy Hx. apply opposite_sides_symm, Hop; assumption.
Qed.

Lemma rotate1_length ps : List.length (rotate1 ps) = List.length ps.
Proof.
  destruct ps as [| p r]; [reflexivity |].
  simpl. rewrite length_app. simpl. lia.
Qed.

Lemma in_rotate1 x ps : In x (rotate1 ps) <-> In x ps.
Proof.
  destruct ps as [| p r]; [reflexivity |].
  simpl. rewrite in_app_iff. simpl. tauto.
Qed.

Lemma dis_rotate k ps T : dissected ps T -> dissected (rotate k ps) T.
Proof.
  revert ps. induction k as [| k IH]; intros ps HD; [exact HD |].
  rewrite rotate_S. apply IH, dis_rot, HD.
Qed.

Lemma dissected_length ps T : dissected ps T -> (3 <= List.length ps)%nat.
Proof.
  induction 1 as [a b c _ | ps T _ IH | a b xs ys T1 T2 _ IH1 _ IH2 _].
  - simpl. lia.
  - rewrite rotate1_length. exact IH.
  - simpl in *. rewrite length_app in *. simpl in *. lia.
Qed.

Lemma dissected_nonnil ps T : dissected ps T -> T <> [].
Proof.
  induction 1 as [| | a b xs ys T1 T2 _ IH1 _ _ _]; try congruence.
  destruct T1; [contradiction | discriminate].
Qed.

(** Every piece is a genuine triangle ... *)
Lemma dissected_tris_nondeg ps T : dissected ps T -> Forall tri_nondeg T.
Proof.
  induction 1; [constructor; [assumption | constructor] | assumption |].
  apply Forall_app. split; assumption.
Qed.

Lemma in_glue_l (x a b : Point) xs ys :
  In x (a :: xs ++ [b]) -> In x (a :: xs ++ b :: ys).
Proof.
  intros [E | Hin]; [left; exact E | right].
  apply in_app_iff in Hin as [Hin | [E | []]]; apply in_app_iff;
    [left; exact Hin | right; left; exact E].
Qed.

Lemma in_glue_r (x a b : Point) xs ys :
  In x (b :: ys ++ [a]) -> In x (a :: xs ++ b :: ys).
Proof.
  intros [E | Hin].
  - right. apply in_app_iff. right. left. exact E.
  - apply in_app_iff in Hin as [Hin | [E | []]].
    + right. apply in_app_iff. right. right. exact Hin.
    + left. exact E.
Qed.

(** ... whose corners are vertices of the figure. *)
Lemma dissected_tris_in ps T : dissected ps T ->
  forall x y z, In (x, y, z) T -> In x ps /\ In y ps /\ In z ps.
Proof.
  induction 1 as [a b c _ | ps T _ IH | a b xs ys T1 T2 _ IH1 _ IH2 _];
    intros x y z Hin.
  - destruct Hin as [E | []]. injection E as -> -> ->. simpl. tauto.
  - rewrite !in_rotate1. exact (IH x y z Hin).
  - apply in_app_iff in Hin as [Hin | Hin].
    + destruct (IH1 x y z Hin) as (Hx & Hy & Hz).
      repeat split; apply in_glue_l; assumption.
    + destruct (IH2 x y z Hin) as (Hx & Hy & Hz).
      repeat split; apply in_glue_r; assumption.
Qed.

(** A genuine triangle has positive area (diagram-area 1). *)
Lemma nondeg_area_pos a b c : nondeg a b c -> 0m < area a b c.
Proof.
  intros (Hab & L & HaL & HbL & HcL).
  destruct (mneq_cases (area a b c) 0m) as [Hlt | Hlt]; [| | exact Hlt].
  - intro E. exact (HcL (degenerated_area_if a b c L HaL HbL Hab E)).
  - exfalso. exact (mlt_not_le _ _ Hlt (mzero_le _)).
Qed.

(* ================================================================== *)
(** * 3. Area of a figure: sum over its triangles; gluing *)

Lemma tris_area_app T1 T2 : tris_area (T1 ++ T2) = tris_area T1 + tris_area T2.
Proof.
  induction T1 as [| [[x y] z] r IH]; simpl.
  - symmetry. apply madd_0_l.
  - rewrite IH. symmetry. apply madd_assoc_r.
Qed.

(** The area of a figure is the sum over its triangles. *)
Lemma figure_area_via_sum ps T A :
  figure_area_via ps T A -> A = tris_area T.
Proof. intros [_ E]. exact E. Qed.

(** Each piece is smaller than the whole (CN 5), and so the figure has
    positive area. *)
Lemma figure_area_pos ps T A : figure_area_via ps T A -> 0m < A.
Proof.
  intros [HD ->].
  pose proof (dissected_tris_nondeg _ _ HD) as HF.
  destruct T as [| [[x y] z] r]; [exact (False_ind _ (dissected_nonnil _ _ HD eq_refl)) |].
  inversion HF as [| ? ? Hn _]; subst. simpl.
  pose proof (nondeg_area_pos x y z Hn) as P.
  pose proof (mzero_le (tris_area r)) as Q.
  exact (mlt_le_trans _ _ _ P (mle_add_r _ _)).
Qed.

Lemma figure_area_tri a b c :
  nondeg a b c -> figure_area_via [a; b; c] [(a, b, c)] (area a b c).
Proof.
  intro Hn. split; [apply dis_tri, Hn |]. simpl. symmetry. apply madd_0_r.
Qed.

Lemma figure_area_rot ps T A :
  figure_area_via ps T A -> figure_area_via (rotate1 ps) T A.
Proof. intros [HD E]. split; [apply dis_rot, HD | exact E]. Qed.

Lemma figure_area_rotate k ps T A :
  figure_area_via ps T A -> figure_area_via (rotate k ps) T A.
Proof. intros [HD E]. split; [apply dis_rotate, HD | exact E]. Qed.

(** Splitting along a diagonal: a figure cut by the diagonal ab into
    the parts [a, xs, b] and [b, ys, a] has, as so cut, the sum of the
    parts' areas. *)
Theorem figure_area_glue a b xs ys T1 T2 A1 A2 :
  figure_area_via (a :: xs ++ [b]) T1 A1 ->
  figure_area_via (b :: ys ++ [a]) T2 A2 ->
  separates a b xs ys ->
  figure_area_via (a :: xs ++ b :: ys) (T1 ++ T2) (A1 + A2).
Proof.
  intros [HD1 ->] [HD2 ->] Hs. split.
  - apply dis_glue; assumption.
  - symmetry. apply tris_area_app.
Qed.

(** The special case Euclid uses most: cutting off one triangle b y a
    across the diagonal ab. *)
Corollary figure_area_add_tri a b xs y T A :
  figure_area_via (a :: xs ++ [b]) T A -> nondeg b y a ->
  separates a b xs [y] ->
  figure_area_via (a :: xs ++ [b; y]) (T ++ [(b, y, a)]) (A + area b y a).
Proof.
  intros HA Hn Hs.
  exact (figure_area_glue a b xs [y] T [(b, y, a)] A (area b y a) HA
           (figure_area_tri b y a Hn) Hs).
Qed.

(* ================================================================== *)
(** * 4. Embedding quadrilaterals and parallelograms *)

(** A convex quadrilateral is a figure, cut along either diagonal. *)
Lemma cquad_dissected_ac a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA -> dissected [a; b; c; d] [(a, b, c); (c, d, a)].
Proof.
  intro Hq.
  destruct (cquad_distinct _ _ _ _ _ _ _ _ Hq)
    as (Hab & Hbc & Hcd & Hda & Hac & Hbd).
  pose proof Hq as (HaAB & HbAB & HbBC & HcBC & HcCD & HdCD & HdDA & HaDA &
                    HsAB & HsBC & HsCD & HsDA).
  destruct (line_from_points a c Hac) as [AC [HaAC HcAC]].
  pose proof (cquad_diag_opposite a b c d AB BC CD DA AC Hq HaAC HcAC) as Hop.
  apply (dis_glue a c [b] [d] [(a, b, c)] [(c, d, a)]).
  - apply dis_tri. split; [exact Hab |].
    exists AB. split; [exact HaAB | split; [exact HbAB | exact (ss_off_l _ _ _ HsAB)]].
  - apply dis_tri. split; [exact Hcd |].
    exists CD. split; [exact HcCD | split; [exact HdCD | exact (ss_off_l _ _ _ HsCD)]].
  - split; [exact Hac |]. exists AC. split; [exact HaAC | split; [exact HcAC |]].
    intros x y [<- | []] [<- | []]. exact Hop.
Qed.

Lemma cquad_dissected_bd a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA -> dissected [a; b; c; d] [(b, c, d); (d, a, b)].
Proof.
  intro Hq.
  exact (dis_rotate 3 _ _
           (cquad_dissected_ac b c d a BC CD DA AB (cquad_rot _ _ _ _ _ _ _ _ Hq))).
Qed.

Lemma cquad_figure_area a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA ->
  figure_area_via [a; b; c; d] [(a, b, c); (c, d, a)] (quad_area_ac a b c d) /\
  figure_area_via [a; b; c; d] [(b, c, d); (d, a, b)] (quad_area_bd a b c d).
Proof.
  intro Hq. split; split.
  - exact (cquad_dissected_ac _ _ _ _ _ _ _ _ Hq).
  - unfold quad_area_ac. simpl. rewrite madd_0_r. reflexivity.
  - exact (cquad_dissected_bd _ _ _ _ _ _ _ _ Hq).
  - unfold quad_area_bd. simpl. rewrite madd_0_r. reflexivity.
Qed.

(** A parallelogram's area (Polygon.v's relation) is its area as a
    figure, along either diagonal. *)
Lemma pgram_figure_area a b c d A :
  pgram_area_is a b c d A ->
  figure_area_via [a; b; c; d] [(a, b, c); (c, d, a)] A /\
  figure_area_via [a; b; c; d] [(b, c, d); (d, a, b)] A.
Proof.
  intro HA. pose proof (pgram_area_is_bd _ _ _ _ _ HA) as Ebd.
  destruct HA as [[AB [BC [CD [DA [Hq _]]]]] Eac].
  destruct (cquad_figure_area _ _ _ _ _ _ _ _ Hq) as [[H1 E1] [H2 E2]].
  split; split; try assumption; congruence.
Qed.

(** Polygon.v's convex fan area of a quadrilateral is a figure area. *)
Lemma polygon_area_figure_area4 a b c d A :
  is_polygon_area [a; b; c; d] A -> figure_area [a; b; c; d] A.
Proof.
  intros [T [Hcv [[k ->] ->]]].
  destruct (convex_quad_cquad a b c d Hcv) as (AB & BC & CD & DA & Hq).
  rewrite (quad_fan_area k _ _ _ _ _ _ _ _ Hq).
  exists [(a, b, c); (c, d, a)].
  exact (proj1 (cquad_figure_area _ _ _ _ _ _ _ _ Hq)).
Qed.

(* ================================================================== *)
(** * 5. Well-definedness for three and four vertices *)

Lemma rotate1_inv ps l p :
  rotate1 ps = l ++ [p] -> ps = p :: l.
Proof.
  destruct ps as [| q r]; simpl; intro E.
  - destruct l; discriminate.
  - apply app_inj_tail in E as [-> ->]. reflexivity.
Qed.

(** Every cutting of a triangle is the triangle itself. *)
Lemma dissected_tri_area ps T : dissected ps T ->
  forall a b c, ps = [a; b; c] -> tris_area T = area a b c.
Proof.
  induction 1 as [x y z _ | ps T _ IH | x y xs ys T1 T2 HD1 _ HD2 _ _];
    intros a b c E.
  - injection E as -> -> ->. simpl. apply madd_0_r.
  - change [a; b; c] with ([a; b] ++ [c]) in E.
    rewrite (IH c a b (rotate1_inv _ _ _ E)).
    rewrite (area_symm_1 a b c). reflexivity.
  - exfalso. pose proof (dissected_length _ _ HD1) as L1.
    pose proof (dissected_length _ _ HD2) as L2.
    apply (f_equal (@List.length _)) in E.
    simpl in *. rewrite length_app in *. simpl in *. lia.
Qed.

Theorem triangle_figure_area_unique a b c A :
  figure_area [a; b; c] A -> A = area a b c.
Proof.
  intros [T [HD ->]]. exact (dissected_tri_area _ _ HD a b c eq_refl).
Qed.

(** The two possible ways of cutting a quadrilateral abcd: along ac
    (with b, d on opposite sides of ac) or along bd. *)
Definition quad_cut (a b c d : Point) (A : Area) : Prop :=
  (A = quad_area_ac a b c d /\ separates a c [b] [d]) \/
  (A = quad_area_bd a b c d /\ separates b d [c] [a]).

Lemma dissected_quad ps T : dissected ps T ->
  forall a b c d, ps = [a; b; c; d] -> quad_cut a b c d (tris_area T).
Proof.
  induction 1 as [x y z _ | ps T _ IH | x y xs ys T1 T2 HD1 _ HD2 _ Hs];
    intros a b c d E.
  - discriminate.
  - change [a; b; c; d] with ([a; b; c] ++ [d]) in E.
    destruct (IH d a b c (rotate1_inv _ _ _ E)) as [[EA Hs] | [EA Hs]];
      unfold quad_cut, quad_area_ac, quad_area_bd in *; rewrite EA.
    + right. split; [apply madd_comm | apply separates_symm, Hs].
    + left. split; [reflexivity | exact Hs].
  - pose proof (dissected_length _ _ HD1) as L1.
    pose proof (dissected_length _ _ HD2) as L2.
    destruct xs as [| x1 [| x2 xs']]; simpl in L1; [lia | | ].
    + destruct ys as [| y1 [| y2 ys']]; simpl in L2; [lia | | ];
        simpl in E; injection E; intros; subst; try discriminate.
      left. split; [| exact Hs]. unfold quad_area_ac. rewrite tris_area_app.
      rewrite (dissected_tri_area _ _ HD1 a b c eq_refl),
              (dissected_tri_area _ _ HD2 c d a eq_refl).
      reflexivity.
    + exfalso. apply (f_equal (@List.length _)) in E.
      simpl in *. rewrite length_app in *. simpl in *. lia.
Qed.

(** If both diagonals of abcd are admissible cuts, they cross
    (intersection 1, then Pasch 4 twice). *)
Lemma separates_cross a b c d :
  separates a c [b] [d] -> separates b d [c] [a] ->
  exists e AC, between a e c /\ between b e d /\
    on_line a AC /\ on_line c AC /\ ~ on_line b AC.
Proof.
  intros (Hac & AC & HaAC & HcAC & H1) (Hbd & BD & HbBD & HdBD & H2).
  destruct (H1 b d (or_introl eq_refl) (or_introl eq_refl))
    as (HbAC & HdAC & Hsbd).
  destruct (H2 c a (or_introl eq_refl) (or_introl eq_refl))
    as (HcBD & HaBD & Hsca).
  destruct (intersection_lines AC BD
              (intersection_lines_opposing b d AC BD
                 (conj HbAC (conj HdAC Hsbd)) HbBD HdBD))
    as [e [HeAC HeBD]].
  assert (HACBD : AC <> BD) by (intros <-; contradiction).
  exists e, AC. split; [| split; [| split; [exact HaAC | split; [exact HcAC | exact HbAC]]]].
  - apply (pasch_4 a e c BD AC); try assumption.
    + intro E. apply HACBD. symmetry. exact E.
    + intros ->. contradiction.
    + intros ->. contradiction.
    + intro S. apply Hsca, same_side_symm, S.
  - apply (pasch_4 b e d AC BD); try assumption.
    + intros ->. contradiction.
    + intros ->. contradiction.
Qed.

Lemma quad_cut_unique a b c d A B :
  quad_cut a b c d A -> quad_cut a b c d B -> A = B.
Proof.
  assert (X : separates a c [b] [d] -> separates b d [c] [a] ->
              quad_area_ac a b c d = quad_area_bd a b c d).
  { intros S1 S2.
    destruct (separates_cross a b c d S1 S2)
      as (e & AC & Haec & Hbed & HaAC & HcAC & HbAC).
    exact (quad_area_cross a b c d e AC Haec Hbed HaAC HcAC HbAC). }
  intros [[-> S1] | [-> S1]] [[-> S2] | [-> S2]];
    [reflexivity | exact (X S1 S2) | symmetry; exact (X S2 S1) | reflexivity].
Qed.

(** Every cutting of a quadrilateral, convex or not, gives the same
    area.  (A theorem of E, not an assumption.) *)
Theorem quad_figure_area_unique a b c d A B :
  figure_area [a; b; c; d] A -> figure_area [a; b; c; d] B -> A = B.
Proof.
  intros [T1 [HD1 ->]] [T2 [HD2 ->]].
  exact (quad_cut_unique a b c d _ _
           (dissected_quad _ _ HD1 a b c d eq_refl)
           (dissected_quad _ _ HD2 a b c d eq_refl)).
Qed.

End Figures.
