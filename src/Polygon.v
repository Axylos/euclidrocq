(** * Polygon.v: parallelograms, quadrilaterals and rectilinear figures in E

    System E has areas of TRIANGLES only ([area a b c]).  Euclid's
    "parallelogrammic area" (I.34 on) and "rectilineal figure" (I.45) are
    built here on top of that, from E's rules alone.  No new axioms, no
    reals, no ring.

    Contents
      1. Area permutations and the tactic [area_canon].
      2. Lines: distinct lines with a common point intersect; points of a
         line that does not meet L are on one side of L.
      3. Convex quadrilaterals [cquad] and parallelograms [pgram]
         (convexity stated with [same_side]); [pgram_intro] shows the
         same-side clauses follow from "opposite sides on distinct,
         non-intersecting lines".
      4. The diagonals of a convex quadrilateral cross
         ([cquad_diagonals_cross], Pasch / triple incidence), hence its two
         diagonal decompositions have equal sums
         ([cquad_area_diag_indep]).  The area of a parallelogram is the
         sum along a diagonal ([pgram_area_is]); it does not depend on the
         diagonal.
      5. LeanEuclid's axioms [parallelogram_area] and
         [sum_parallelograms_area], stated with LeanEuclid's own
         hypothesis [formParallelogram], proved here as THEOREMS from E.
      6. Rectilinear figures (design + minimal relational version).

    About I.34 (HANDOFF §4.1a, COVERAGE row 19 / trap T3).  Nothing here
    uses or proves I.34.  What is proved is only that the two ways of
    cutting a convex quadrilateral along a diagonal give the same total
    ("diagonal independence"); this is a diagrammatic fact plus the
    transfer rule [sum_areas_if], true of every convex quadrilateral,
    parallel sides or not.  What I.34 adds, and what must NOT be used
    before it is proved, is that the diagonal BISECTS a parallelogram:
    [area a b c = area c d a], i.e. the area is twice one triangle.  It
    also gives equal opposite sides and angles.  Those need I.26 / I.29
    (alternate angles), i.e. the parallel postulate, and belong in
    Book1_Prop34.v.  LeanEuclid's [sum_parallelograms_area] likewise
    needs no I.34: it is the quadrilateral lemma applied to the inner
    quadrilateral a e d f (see section 5). *)

From Coq Require Import List.
From SystemE Require Import SystemE_Core MagnitudeTactic.
Import ListNotations.

Local Open Scope mag_scope.

(* ================================================================== *)
(** * 1. Area permutations *)

Section AreaPerm.
Context `{SystemE}.

(** All six orders of a triangle's vertices give the same area
    (§3.5 metric 8). *)
Lemma area_swap12 a b c : area a b c = area b a c.
Proof.
  rewrite (area_symm_1 b a c), (area_symm_2 c b a). apply area_symm_1.
Qed.

Lemma area_swap23 a b c : area a b c = area a c b.
Proof. apply area_symm_2. Qed.

End AreaPerm.

(** [area_canon [p0; p1; ...]] rewrites every [area x y z] in the goal
    and the hypotheses whose points are all in the list into the order
    of the list (bubble sort with [area_swap12] / [area_swap23]), so that
    [mag_linear], which compares atoms syntactically, sees permuted
    triangles as the same atom.  Local helper (Tactics.v is not used). *)
Ltac pidx x l :=
  lazymatch l with
  | cons x _ => constr:(O)
  | cons _ ?t => let n := pidx x t in constr:(S n)
  end.

Ltac area_swap_eq l x y z :=
  let i := pidx x l in
  let j := pidx y l in
  let k := pidx z l in
  let b1 := eval compute in (Nat.ltb j i) in
  lazymatch b1 with
  | true => constr:(area_swap12 x y z)
  | false =>
      let b2 := eval compute in (Nat.ltb k j) in
      lazymatch b2 with
      | true => constr:(area_swap23 x y z)
      end
  end.

Ltac area_canon l :=
  repeat match goal with
         | |- context [area ?x ?y ?z] =>
             let e := area_swap_eq l x y z in rewrite e
         | H : context [area ?x ?y ?z] |- _ =>
             let e := area_swap_eq l x y z in rewrite e in H
         end.

Section Polygon.
Context `{SystemE}.

(* ================================================================== *)
(** * 2. Lines *)

Lemma ss_off_l a b L : same_side a b L -> ~ on_line a L.
Proof. apply same_side_not_on_line. Qed.

Lemma ss_off_r a b L : same_side a b L -> ~ on_line b L.
Proof. intro S. apply (same_side_not_on_line b a L), same_side_symm, S. Qed.

(** Two distinct lines through a common point intersect (transversally,
    in E's sense): take x on M off L, extend x p to y; x and y straddle L
    (Pasch 3), so L meets M (intersection 1). *)
Lemma lines_meet_intersect (L M : Line) (p : Point) :
  L <> M -> on_line p L -> on_line p M -> intersects_line L M.
Proof.
  intros HLM HpL HpM.
  assert (HnM : line_not_in M [L]).
  { intros N [<- | []] E. apply HLM. symmetry. exact E. }
  destruct (exists_distincts_points_on_line M [p] [L] [] HnM)
    as [x [HxM [Hxp [HxL _]]]].
  specialize (Hxp p (or_introl eq_refl)).
  specialize (HxL L (or_introl eq_refl)).
  destruct (extend_point_not_on_line M x p [] [L] [] HxM HpM Hxp HnM)
    as [y [HyM [Hxpy [_ [HyL _]]]]].
  specialize (HyL L (or_introl eq_refl)).
  apply (intersection_lines_opposing x y L M); [| exact HxM | exact HyM].
  split; [exact HxL | split; [exact HyL | exact (pasch_3 x p y L Hxpy HpL)]].
Qed.

(** Non-intersection is symmetric for distinct lines.  (E has no rule
    making [intersects_line] symmetric outright.) *)
Lemma not_intersects_sym L M :
  L <> M -> ~ intersects_line L M -> ~ intersects_line M L.
Proof.
  intros HLM Hn HML. destruct (intersection_lines M L HML) as [p [HpM HpL]].
  exact (Hn (lines_meet_intersect L M p HLM HpL HpM)).
Qed.

(** A point of a line M that is distinct from L and does not meet it is
    off L. *)
Lemma parallel_off L M p :
  ~ intersects_line L M -> L <> M -> on_line p M -> ~ on_line p L.
Proof. intros Hn HLM HpM HpL. exact (Hn (lines_meet_intersect L M p HLM HpL HpM)). Qed.

(** Two points of a line M that does not meet L are on the same side of L.
    Constructive: take z opposite x; by same-side 5, y is with z or with
    x; with z, x and y would straddle L and M would meet L. *)
Lemma same_side_of_parallel L M x y :
  ~ intersects_line L M -> on_line x M -> on_line y M ->
  ~ on_line x L -> ~ on_line y L -> same_side x y L.
Proof.
  intros Hn HxM HyM HxL HyL.
  destruct (exists_distinct_point_opposite_side L x [] [] [] HxL)
    as [z [HzL [Hzx _]]].
  destruct (same_side_pigeon_hole z x y L HzL HxL HyL Hzx) as [Hzy | Hxy];
    [| exact Hxy].
  exfalso. apply Hn.
  apply (intersection_lines_opposing x y L M); [| exact HxM | exact HyM].
  split; [exact HxL | split; [exact HyL |]].
  intro Hxy. apply Hzx.
  apply (same_side_trans y z x L); apply same_side_symm; assumption.
Qed.

(* ================================================================== *)
(** * 3. Convex quadrilaterals and parallelograms

    Vertices in cyclic order a, b, c, d; sides on lines AB, BC, CD, DA;
    diagonals ac and bd.  (COVERAGE row 19 uses this order.  LeanEuclid's
    [formParallelogram a b c d] goes round a, b, d, c; see section 5.) *)

(** Convex quadrilateral: each side's line has the two remaining vertices
    on one side of it.  This also gives nondegeneracy: no vertex is on
    the line of a side it does not belong to, so the four points are
    distinct and no three are collinear ([cquad_distinct]). *)
Definition cquad (a b c d : Point) (AB BC CD DA : Line) : Prop :=
  on_line a AB /\ on_line b AB /\ on_line b BC /\ on_line c BC /\
  on_line c CD /\ on_line d CD /\ on_line d DA /\ on_line a DA /\
  same_side c d AB /\ same_side d a BC /\ same_side a b CD /\
  same_side b c DA.

(** Parallelogram (Euclid I.34 on; COVERAGE row 19): a convex
    quadrilateral whose opposite sides lie on lines that do not meet. *)
Definition pgram (a b c d : Point) (AB BC CD DA : Line) : Prop :=
  cquad a b c d AB BC CD DA /\
  ~ intersects_line AB CD /\ ~ intersects_line BC DA.

(** The same, with the lines hidden. *)
Definition parallelogram (a b c d : Point) : Prop :=
  exists AB BC CD DA, pgram a b c d AB BC CD DA.

(** The quadrilateral abcd cut along the diagonal ac, resp. bd.  These
    are just sums of two triangles; nothing claims they are equal to
    each other except the theorem [cquad_area_diag_indep]. *)
Definition quad_area_ac (a b c d : Point) : Area := area a b c + area c d a.
Definition quad_area_bd (a b c d : Point) : Area := area b c d + area d a b.

(** "A is the area of the parallelogram abcd" (COVERAGE row 19:
    △abc + △acd).  A relation, so that its use reads like Euclid's
    "the parallelogram ABCD is equal to ...". *)
Definition pgram_area_is (a b c d : Point) (A : Area) : Prop :=
  parallelogram a b c d /\ A = quad_area_ac a b c d.

Lemma cquad_rot a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA -> cquad b c d a BC CD DA AB.
Proof. unfold cquad. tauto. Qed.

Lemma cquad_distinct a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA ->
  a <> b /\ b <> c /\ c <> d /\ d <> a /\ a <> c /\ b <> d.
Proof.
  intros (HaAB & HbAB & HbBC & HcBC & HcCD & HdCD & HdDA & HaDA &
          HsAB & HsBC & HsCD & HsDA).
  repeat split; intro E.
  - subst b. exact (ss_off_r _ _ _ HsBC HbBC).
  - subst c. exact (ss_off_r _ _ _ HsCD HcCD).
  - subst d. exact (ss_off_r _ _ _ HsDA HdDA).
  - subst a. exact (ss_off_r _ _ _ HsAB HaAB).
  - subst c. exact (ss_off_r _ _ _ HsBC HcBC).
  - subst d. exact (ss_off_r _ _ _ HsCD HdCD).
Qed.

(** Building a parallelogram from its sides alone: if the opposite sides
    are on distinct lines that do not meet, the convexity clauses hold
    automatically ([same_side_of_parallel]). *)
Lemma pgram_intro a b c d AB BC CD DA :
  on_line a AB -> on_line b AB -> on_line b BC -> on_line c BC ->
  on_line c CD -> on_line d CD -> on_line d DA -> on_line a DA ->
  AB <> CD -> BC <> DA ->
  ~ intersects_line AB CD -> ~ intersects_line BC DA ->
  pgram a b c d AB BC CD DA.
Proof.
  intros HaAB HbAB HbBC HcBC HcCD HdCD HdDA HaDA HAC HBD Hp1 Hp2.
  pose proof (not_intersects_sym _ _ HAC Hp1) as Hp1'.
  pose proof (not_intersects_sym _ _ HBD Hp2) as Hp2'.
  assert (HCA : CD <> AB) by (intro E; apply HAC; symmetry; exact E).
  assert (HDB : DA <> BC) by (intro E; apply HBD; symmetry; exact E).
  unfold pgram, cquad. repeat split; try assumption.
  - apply (same_side_of_parallel AB CD); try assumption;
      apply (parallel_off AB CD); assumption.
  - apply (same_side_of_parallel BC DA); try assumption;
      apply (parallel_off BC DA); assumption.
  - apply (same_side_of_parallel CD AB); try assumption;
      apply (parallel_off CD AB); assumption.
  - apply (same_side_of_parallel DA BC); try assumption;
      apply (parallel_off DA BC); assumption.
Qed.

Lemma pgram_rot a b c d AB BC CD DA :
  pgram a b c d AB BC CD DA -> pgram b c d a BC CD DA AB.
Proof.
  intros [Hq [Hp1 Hp2]].
  pose proof Hq as (_ & _ & _ & _ & HcCD & _ & _ & _ & HsAB & _ & _ & _).
  assert (HAC : AB <> CD) by (intros <-; exact (ss_off_l _ _ _ HsAB HcCD)).
  split; [apply cquad_rot, Hq | split; [exact Hp2 |]].
  exact (not_intersects_sym _ _ HAC Hp1).
Qed.

(* ================================================================== *)
(** * 4. The diagonals cross; diagonal independence *)

(** In a convex quadrilateral, b and d are on opposite sides of the
    diagonal ac (triple incidence 1 at the vertex a). *)
Lemma cquad_diag_opposite a b c d AB BC CD DA AC :
  cquad a b c d AB BC CD DA -> on_line a AC -> on_line c AC ->
  opposite_sides b d AC.
Proof.
  intros Hq HaAC HcAC.
  destruct (cquad_distinct _ _ _ _ _ _ _ _ Hq)
    as (Hab & Hbc & Hcd & Hda & Hac & Hbd).
  destruct Hq as (HaAB & HbAB & HbBC & HcBC & HcCD & HdCD & HdDA & HaDA &
                  HsAB & HsBC & HsCD & HsDA).
  split; [| split].
  - intro HbAC.
    assert (AB = AC) as <-
      by exact (two_points_determine_line a b AB AC Hab HaAB HbAB HaAC HbAC).
    exact (ss_off_l _ _ _ HsAB HcAC).
  - intro HdAC.
    assert (DA = AC) as <-
      by exact (two_points_determine_line a d DA AC (not_eq_sym Hda)
                  HaDA HdDA HaAC HdAC).
    exact (ss_off_r _ _ _ HsDA HcAC).
  - exact (triple_incidence_1 AB AC DA a b c d HaAB HaAC HaDA HbAB HcAC HdDA
             HsAB HsDA).
Qed.

(** The diagonals of a convex quadrilateral cross at a point strictly
    between the endpoints of each (intersection 1, then Pasch 4). *)
Theorem cquad_diagonals_cross a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA ->
  exists e, between a e c /\ between b e d.
Proof.
  intros Hq.
  destruct (cquad_distinct _ _ _ _ _ _ _ _ Hq)
    as (Hab & Hbc & Hcd & Hda & Hac & Hbd).
  pose proof (cquad_rot _ _ _ _ _ _ _ _ Hq) as Hq'.
  destruct (line_from_points a c Hac) as [AC [HaAC HcAC]].
  destruct (line_from_points b d Hbd) as [BD [HbBD HdBD]].
  destruct (cquad_diag_opposite a b c d AB BC CD DA AC Hq HaAC HcAC)
    as (HbAC & HdAC & Hbd').
  destruct (cquad_diag_opposite b c d a BC CD DA AB BD Hq' HbBD HdBD)
    as (HcBD & HaBD & Hca').
  destruct (intersection_lines AC BD
              (intersection_lines_opposing b d AC BD
                 (conj HbAC (conj HdAC Hbd')) HbBD HdBD))
    as [e [HeAC HeBD]].
  assert (HACBD : AC <> BD) by (intros <-; contradiction).
  exists e. split.
  - apply (pasch_4 a e c BD AC); try assumption.
    + intro E. apply HACBD. symmetry. exact E.
    + intro E. subst e. contradiction.
    + intro E. subst e. contradiction.
    + intro S. apply Hca'. apply same_side_symm. exact S.
  - apply (pasch_4 b e d AC BD); try assumption.
    + intro E. subst e. contradiction.
    + intro E. subst e. contradiction.
Qed.

(** The area computation: if the diagonals ac and bd cross at e, both
    diagonal sums equal △abe + △bce + △cde + △dae (four applications of
    the transfer rule [sum_areas_if]). *)
Lemma quad_area_cross a b c d e AC :
  between a e c -> between b e d ->
  on_line a AC -> on_line c AC -> ~ on_line b AC ->
  quad_area_ac a b c d = quad_area_bd a b c d.
Proof.
  intros Haec Hbed HaAC HcAC HbAC.
  destruct (between_symm a e c Haec) as [Hcea [Hae [Hac _]]].
  destruct (between_symm c e a Hcea) as [_ [Hce _]].
  destruct (between_symm b e d Hbed) as [Hdeb [Hbe [Hbd _]]].
  destruct (between_symm d e b Hdeb) as [_ [Hde _]].
  pose proof (between_same_line_in a e c AC Haec HaAC HcAC) as HeAC.
  destruct (line_from_points b d Hbd) as [BD [HbBD HdBD]].
  pose proof (between_same_line_in b e d BD Hbed HbBD HdBD) as HeBD.
  assert (HdAC : ~ on_line d AC).
  { intro HdAC. apply HbAC.
    rewrite (two_points_determine_line e d AC BD (not_eq_sym Hde)
               HeAC HdAC HeBD HdBD).
    exact HbBD. }
  assert (HaBD : ~ on_line a BD).
  { intro HaBD. apply HbAC.
    rewrite (two_points_determine_line a e AC BD Hae HaAC HeAC HaBD HeBD).
    exact HbBD. }
  assert (HcBD : ~ on_line c BD).
  { intro HcBD. apply HbAC.
    rewrite (two_points_determine_line c e AC BD Hce HcAC HeAC HcBD HeBD).
    exact HbBD. }
  pose proof (sum_areas_if a c e b AC HaAC HcAC HeAC Hac Hae
                Hce HbAC Haec) as S1.
  pose proof (sum_areas_if a c e d AC HaAC HcAC HeAC Hac Hae
                Hce HdAC Haec) as S2.
  pose proof (sum_areas_if b d e a BD HbBD HdBD HeBD Hbd Hbe
                Hde HaBD Hbed) as S3.
  pose proof (sum_areas_if b d e c BD HbBD HdBD HeBD Hbd Hbe
                Hde HcBD Hbed) as S4.
  unfold quad_area_ac, quad_area_bd.
  clear - S1 S2 S3 S4.
  area_canon [a; b; c; d; e].
  mag_linear.
Qed.

(** Diagonal independence for convex quadrilaterals. *)
Theorem cquad_area_diag_indep a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA ->
  quad_area_ac a b c d = quad_area_bd a b c d.
Proof.
  intros Hq.
  destruct (cquad_distinct _ _ _ _ _ _ _ _ Hq) as (_ & _ & _ & _ & Hac & _).
  destruct (line_from_points a c Hac) as [AC [HaAC HcAC]].
  destruct (cquad_diag_opposite a b c d AB BC CD DA AC Hq HaAC HcAC)
    as (HbAC & _ & _).
  destruct (cquad_diagonals_cross a b c d AB BC CD DA Hq) as [e [Haec Hbed]].
  exact (quad_area_cross a b c d e AC Haec Hbed HaAC HcAC HbAC).
Qed.

Theorem pgram_area_diag_indep a b c d AB BC CD DA :
  pgram a b c d AB BC CD DA ->
  quad_area_ac a b c d = quad_area_bd a b c d.
Proof. intros [Hq _]. exact (cquad_area_diag_indep _ _ _ _ _ _ _ _ Hq). Qed.

(** The area of a parallelogram may be read along either diagonal ... *)
Corollary pgram_area_is_bd a b c d A :
  pgram_area_is a b c d A -> A = quad_area_bd a b c d.
Proof.
  intros [[AB [BC [CD [DA Hp]]]] ->].
  exact (pgram_area_diag_indep _ _ _ _ _ _ _ _ Hp).
Qed.

(** ... and starting from any vertex. *)
Corollary pgram_area_is_rot a b c d A :
  pgram_area_is a b c d A -> pgram_area_is b c d a A.
Proof.
  intros [[AB [BC [CD [DA Hp]]]] ->]. split.
  - exists BC, CD, DA, AB. exact (pgram_rot _ _ _ _ _ _ _ _ Hp).
  - exact (pgram_area_diag_indep _ _ _ _ _ _ _ _ Hp).
Qed.

(* ================================================================== *)
(** * 5. LeanEuclid's parallelogram axioms, as theorems

    LeanEuclid, SystemE/Theory/Relations.lean:
      formParallelogram a b c d AB CD AC BD :=
        a.onLine AB ∧ b.onLine AB ∧ c.onLine CD ∧ d.onLine CD ∧
        a.onLine AC ∧ c.onLine AC ∧ distinctPointsOnLine b d BD ∧
        a.sameSide c BD ∧ ¬AB.intersectsLine CD ∧ ¬AC.intersectsLine BD
    The vertices go round a, b, d, c.  Transcribed verbatim: *)
Definition form_parallelogram (a b c d : Point) (AB CD AC BD : Line) : Prop :=
  on_line a AB /\ on_line b AB /\ on_line c CD /\ on_line d CD /\
  on_line a AC /\ on_line c AC /\ (on_line b BD /\ on_line d BD /\ b <> d) /\
  same_side a c BD /\ ~ intersects_line AB CD /\ ~ intersects_line AC BD.

Lemma form_parallelogram_pgram a b c d AB CD AC BD :
  form_parallelogram a b c d AB CD AC BD -> pgram a b d c AB BD CD AC.
Proof.
  intros (HaAB & HbAB & HcCD & HdCD & HaAC & HcAC & (HbBD & HdBD & Hbd) &
          Hs & Hp1 & Hp2).
  pose proof (ss_off_l _ _ _ Hs) as HaBD.
  assert (HACBD : AC <> BD) by (intros <-; contradiction).
  assert (HABCD : AB <> CD).
  { intros <-. apply HaBD.
    rewrite <- (two_points_determine_line b d AB BD Hbd HbAB HdCD HbBD HdBD).
    exact HaAB. }
  apply pgram_intro; try assumption.
  - exact (not_eq_sym HACBD).
  - exact (not_intersects_sym _ _ HACBD Hp2).
Qed.

(** LeanEuclid's axiom [parallelogram_area] (Transfer.lean), same
    statement, now a theorem of E. *)
Theorem parallelogram_area a b c d AB CD AC BD :
  form_parallelogram a b c d AB CD AC BD ->
  area a c d + area a d b = area b a c + area b c d.
Proof.
  intro Hf.
  pose proof (pgram_area_diag_indep _ _ _ _ _ _ _ _
                (form_parallelogram_pgram _ _ _ _ _ _ _ _ Hf)) as E.
  unfold quad_area_ac, quad_area_bd in E.
  clear - E.
  area_canon [a; b; c; d].
  mag_linear.
Qed.

(** LeanEuclid's axiom [sum_parallelograms_area] (Transfer.lean), same
    statement, now a theorem of E.  Note that LeanEuclid does not require
    ef to be parallel to the sides, and neither does the proof: cut the
    whole along ad, cut △acd at f and △adb at e, and the remaining
    pieces △aed, △adf form the convex quadrilateral a e d f whose
    diagonals ad and ef cross; re-cut it along ef. *)
Theorem sum_parallelograms_area a b c d e f AB CD AC BD :
  form_parallelogram a b c d AB CD AC BD -> between a e b -> between c f d ->
  area a c f + area a f e + area e f d + area e d b =
  area a c d + area a d b.
Proof.
  intros Hf Haeb Hcfd.
  pose proof (form_parallelogram_pgram _ _ _ _ _ _ _ _ Hf) as [Hq _].
  destruct (cquad_distinct _ _ _ _ _ _ _ _ Hq)
    as (Hab & Hbd & Hdc & Hca & Had & Hbc).
  pose proof Hq as (HaAB & HbAB & HbBD & HdBD & HdCD & HcCD & HcAC & HaAC &
                    HsAB & HsBD & HsCD & HsAC).
  destruct (line_from_points a d Had) as [AD [HaAD HdAD]].
  destruct (cquad_diag_opposite a b d c AB BD CD AC AD Hq HaAD HdAD)
    as (HbAD & HcAD & Hbc_AD).
  destruct (between_symm a e b Haeb) as [Hbea [Hae _]].
  destruct (between_symm b e a Hbea) as [_ [Hbe _]].
  destruct (between_symm c f d Hcfd) as [Hdfc [Hcf [Hcd _]]].
  destruct (between_symm d f c Hdfc) as [_ [Hdf _]].
  pose proof (between_same_line_in a e b AB Haeb HaAB HbAB) as HeAB.
  pose proof (between_same_line_in c f d CD Hcfd HcCD HdCD) as HfCD.
  (* f is on d's side of AB, e on a's side of CD *)
  pose proof (pasch_1 c f d AB Hcfd (same_side_symm _ _ _ HsAB)) as HcfAB.
  pose proof (same_side_trans c f d AB HcfAB (same_side_symm _ _ _ HsAB))
    as HfdAB.
  pose proof (pasch_1 a e b CD Haeb HsCD) as HaeCD.
  (* e and f are on opposite sides of the diagonal ad *)
  assert (HeAD : ~ on_line e AD).
  { intro HeAD. apply (ss_off_r _ _ _ HfdAB).
    rewrite (two_points_determine_line a e AB AD Hae HaAB HeAB HaAD HeAD).
    exact HdAD. }
  assert (HfAD : ~ on_line f AD).
  { intro HfAD. apply (ss_off_l _ _ _ HaeCD).
    rewrite (two_points_determine_line d f CD AD Hdf HdCD HfCD HdAD HfAD).
    exact HaAD. }
  pose proof (pasch_2 a e b AD Haeb HaAD HeAD) as Heb.
  pose proof (pasch_2 d f c AD Hdfc HdAD HfAD) as Hfc.
  assert (Hef : ~ same_side e f AD).
  { intro Hef. apply Hbc_AD. apply (same_side_trans f b c AD); [| exact Hfc].
    apply same_side_symm. exact (same_side_trans e b f AD Heb Hef). }
  assert (Hef_neq : e <> f) by (intros <-; exact (ss_off_l _ _ _ HfdAB HeAB)).
  destruct (line_from_points e f Hef_neq) as [EF [HeEF HfEF]].
  (* x: where ad meets ef *)
  destruct (intersection_lines AD EF
              (intersection_lines_opposing e f AD EF
                 (conj HeAD (conj HfAD Hef)) HeEF HfEF))
    as [x [HxAD HxEF]].
  assert (HADEF : AD <> EF) by (intros <-; contradiction).
  assert (Hxe : x <> e) by (intros ->; contradiction).
  assert (Hxf : x <> f) by (intros ->; contradiction).
  pose proof (pasch_4 e x f AD EF HADEF HxAD HxEF HeEF HfEF Hef_neq
                (not_eq_sym Hxe) (not_eq_sym Hxf) Hef) as Hexf.
  (* x is on d's side of AB and on a's side of CD, so between a and d *)
  assert (HxAB : ~ on_line x AB).
  { intro HxAB. apply (ss_off_l _ _ _ HfdAB).
    rewrite (two_points_determine_line x e AB EF Hxe HxAB HeAB HxEF HeEF).
    exact HfEF. }
  pose proof (pasch_2 e x f AB Hexf HeAB HxAB) as HxfAB.
  pose proof (same_side_trans f x d AB (same_side_symm _ _ _ HxfAB) HfdAB)
    as HxdAB.
  pose proof (ss_off_r _ _ _ HaeCD) as HeCD.
  assert (HxCD : ~ on_line x CD).
  { intro HxCD. apply HeCD.
    rewrite (two_points_determine_line x f CD EF Hxf HxCD HfCD HxEF HfEF).
    exact HeEF. }
  destruct (between_symm e x f Hexf) as [Hfxe _].
  pose proof (pasch_2 f x e CD Hfxe HfCD HxCD) as HxeCD.
  pose proof (same_side_trans e x a CD (same_side_symm _ _ _ HxeCD)
                (same_side_symm _ _ _ HaeCD)) as HxaCD.
  assert (Hax : a <> x) by (intros <-; contradiction).
  assert (Hxd : x <> d) by (intros ->; contradiction).
  assert (Haxd : between a x d).
  { destruct (between_points a x d AD Hax Hxd (not_eq_sym Had)
                HaAD HxAD HdAD) as [H1 | [H1 | H1]].
    - exact H1.
    - exfalso. exact (pasch_3 x a d AB H1 HaAB HxdAB).
    - exfalso. exact (pasch_3 a d x CD H1 HdCD (same_side_symm _ _ _ HxaCD)). }
  (* the areas *)
  pose proof (quad_area_cross a e d f x AD Haxd Hexf HaAD HdAD HeAD) as Q.
  pose proof (sum_areas_if c d f a CD HcCD HdCD HfCD Hcd Hcf Hdf
                (ss_off_l _ _ _ HsCD) Hcfd) as S1.
  pose proof (sum_areas_if a b e d AB HaAB HbAB HeAB Hab Hae Hbe
                (ss_off_l _ _ _ HsAB) Haeb) as S2.
  unfold quad_area_ac, quad_area_bd in Q.
  clear - Q S1 S2.
  area_canon [a; b; c; d; e; f].
  mag_linear.
Qed.

(* ================================================================== *)
(** * 6. Rectilinear figures (for I.45)

    ** Design

    Euclid's "rectilineal figure" is never given a general area.  In I.45
    he takes the given figure ALREADY CUT into triangles (by diameters
    he draws), applies a parallelogram to each triangle (I.44) and adds
    them up.  So the honest formal statement of I.45 is relative to a
    decomposition:

      given a list of triangles T (the figure as Euclid cut it) and an
      angle, there is a parallelogram with that angle whose area is
      [tris_area T].

    Nothing needs "the" area of the figure.  Accordingly:

    - A figure is a list of vertices [ps : list Point] (cyclic order).
    - A decomposition is a list of triangles [T : list triangle];
      [tris_area T] is the sum of their areas.  That is a function of T,
      not of the figure.
    - "A is an area of the figure ps via T" is the RELATION
      [polygon_area_via ps T A]: T is an admissible decomposition of ps
      and A = tris_area T.  [is_polygon_area ps A] is its existential
      closure.  NO lemma says that two admissible decompositions give
      the same A (trap T4, De Zolt's postulate); every such fact must be
      proved for the decompositions involved.
    - Admissible decompositions, for now: fans of a CONVEX polygon from
      any vertex ([fan_triangulation]).  Convexity is stated with
      [same_side] exactly as for [cquad].  Fans are the decompositions
      Euclid's diameters produce in a convex figure, and their
      admissibility is checkable in E's language.  Non-convex figures or
      arbitrary dissections would need a relation "T dissects ps" (pieces
      inside, interiors disjoint, union the whole), which E can express
      only clumsily; postpone until a proposition needs it, and add it as
      another constructor of admissibility, not as an equality axiom.
    - Proved, not assumed: for a convex QUADRILATERAL all fans agree
      ([convex_quad_area_unique]), from [cquad_area_diag_indep].  For
      convex n-gons, independence of the fan vertex could be proved by
      induction from the quadrilateral case; not needed before I.45.

    ** Minimal implementation *)

Definition triangle : Type := (Point * Point * Point)%type.

Fixpoint tris_area (ts : list triangle) : Area :=
  match ts with
  | [] => 0m
  | (x, y, z) :: r => area x y z + tris_area r
  end.

(** fan p0 [p1; ...; pn] = [(p0,p1,p2); (p0,p2,p3); ...; (p0,p(n-1),pn)] *)
Fixpoint fan (p0 : Point) (ps : list Point) : list triangle :=
  match ps with
  | p1 :: ((p2 :: _) as r) => (p0, p1, p2) :: fan p0 r
  | _ => []
  end.

Definition fan_at (ps : list Point) : list triangle :=
  match ps with [] => [] | p0 :: r => fan p0 r end.

Definition rotate1 (ps : list Point) : list Point :=
  match ps with [] => [] | p :: r => r ++ [p] end.

Definition rotate (k : nat) (ps : list Point) : list Point :=
  Nat.iter k rotate1 ps.

Fixpoint chain (ps : list Point) : list (Point * Point) :=
  match ps with
  | p :: ((q :: _) as r) => (p, q) :: chain r
  | _ => []
  end.

(** The sides of the polygon, including the closing side. *)
Definition edges (ps : list Point) : list (Point * Point) :=
  match ps with [] => [] | p0 :: _ => chain (ps ++ [p0]) end.

(** Convex polygon: at least three distinct vertices, and for every side
    pq and every line L through p and q, all other vertices are on one
    side of L (so in particular off L). *)
Definition convex_polygon (ps : list Point) : Prop :=
  (3 <= List.length ps)%nat /\ NoDup ps /\
  forall p q L, In (p, q) (edges ps) -> on_line p L -> on_line q L ->
    forall x y, In x ps -> In y ps ->
      x <> p -> x <> q -> y <> p -> y <> q -> same_side x y L.

(** Admissible decompositions: fans from any vertex. *)
Definition fan_triangulation (ps : list Point) (T : list triangle) : Prop :=
  exists k, T = fan_at (rotate k ps).

(** "A is an area of the rectilinear figure ps, via the decomposition T." *)
Definition polygon_area_via (ps : list Point) (T : list triangle) (A : Area)
  : Prop :=
  convex_polygon ps /\ fan_triangulation ps T /\ A = tris_area T.

Definition is_polygon_area (ps : list Point) (A : Area) : Prop :=
  exists T, polygon_area_via ps T A.

Lemma rotate_S k ps : rotate (S k) ps = rotate k (rotate1 ps).
Proof.
  unfold rotate. induction k as [| k IH]; [reflexivity |].
  change (rotate1 (Nat.iter (S k) rotate1 ps) =
          rotate1 (Nat.iter k rotate1 (rotate1 ps))).
  rewrite IH. reflexivity.
Qed.

Lemma nodup4 {X : Type} (a b c d : X) :
  NoDup [a; b; c; d] ->
  a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d.
Proof.
  intro H0.
  apply NoDup_cons_iff in H0 as [Ha H1].
  apply NoDup_cons_iff in H1 as [Hb H2].
  apply NoDup_cons_iff in H2 as [Hc _].
  simpl in *. repeat split; intro E; subst; intuition.
Qed.

(** A convex polygon with four vertices is a [cquad]. *)
Lemma convex_quad_cquad a b c d :
  convex_polygon [a; b; c; d] ->
  exists AB BC CD DA, cquad a b c d AB BC CD DA.
Proof.
  intros (_ & Hnd & Hcv).
  destruct (nodup4 a b c d Hnd) as (Hab & Hac & Had & Hbc & Hbd & Hcd).
  destruct (line_from_points a b Hab) as [AB [HaAB HbAB]].
  destruct (line_from_points b c Hbc) as [BC [HbBC HcBC]].
  destruct (line_from_points c d Hcd) as [CD [HcCD HdCD]].
  destruct (line_from_points d a (not_eq_sym Had)) as [DA [HdDA HaDA]].
  exists AB, BC, CD, DA.
  unfold cquad. repeat split; try assumption.
  - apply (Hcv a b AB); simpl; solve [auto 6 | congruence].
  - apply (Hcv b c BC); simpl; solve [auto 6 | congruence].
  - apply (Hcv c d CD); simpl; solve [auto 6 | congruence].
  - apply (Hcv d a DA); simpl; solve [auto 6 | congruence].
Qed.

(** Every fan of a convex quadrilateral has the same total. *)
Lemma quad_fan_area : forall k a b c d AB BC CD DA,
  cquad a b c d AB BC CD DA ->
  tris_area (fan_at (rotate k [a; b; c; d])) = quad_area_ac a b c d.
Proof.
  induction k as [| k IH]; intros a b c d AB BC CD DA Hq.
  - simpl. unfold quad_area_ac. clear. area_canon [a; b; c; d]. mag_linear.
  - rewrite rotate_S.
    change (rotate1 [a; b; c; d]) with [b; c; d; a].
    rewrite (IH b c d a BC CD DA AB (cquad_rot _ _ _ _ _ _ _ _ Hq)).
    change (quad_area_ac b c d a) with (quad_area_bd a b c d).
    symmetry. exact (cquad_area_diag_indep _ _ _ _ _ _ _ _ Hq).
Qed.

Theorem convex_quad_area_unique a b c d A B :
  is_polygon_area [a; b; c; d] A -> is_polygon_area [a; b; c; d] B -> A = B.
Proof.
  intros [T1 [Hcv [[k1 ->] ->]]] [T2 [_ [[k2 ->] ->]]].
  destruct (convex_quad_cquad a b c d Hcv) as (AB & BC & CD & DA & Hq).
  rewrite (quad_fan_area k1 _ _ _ _ _ _ _ _ Hq),
          (quad_fan_area k2 _ _ _ _ _ _ _ _ Hq).
  reflexivity.
Qed.

End Polygon.
