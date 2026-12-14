(** Tests for Figures.v.
    Compile: coqc -Q src SystemE tests/FiguresTests.v *)
From Coq Require Import List.
From SystemE Require Import SystemE_Core MagnitudeTactic Polygon Figures.
Import ListNotations.
Local Open Scope mag_scope.

Section T.
Context `{SystemE}.

(** Euclid I.45's figure: ABCD with the diameter DB drawn, cut into the
    triangles ABD and DBC.  As cut, its area is the sum of the two. *)
Lemma t_I45_figure a b c d :
  nondeg b c d -> nondeg d a b -> separates b d [c] [a] ->
  figure_area_via [a; b; c; d] [(b, c, d); (d, a, b)]
                  (area a b d + area d b c).
Proof.
  intros H1 H2 Hs.
  pose proof (figure_area_glue b d [c] [a] _ _ _ _
                (figure_area_tri b c d H1) (figure_area_tri d a b H2) Hs) as HA.
  pose proof (figure_area_rotate 3 _ _ _ HA) as HB. simpl in HB.
  replace (area a b d + area d b c) with (area b c d + area d a b); [exact HB |].
  area_canon [a; b; c; d]. mag_linear.
Qed.

(** A pentagon: a convex quadrilateral abcd with the triangle d e a
    glued on across ad.  Its area as so cut, its pieces, positivity. *)
Lemma t_pentagon a b c d e AB BC CD DA :
  cquad a b c d AB BC CD DA -> nondeg d e a -> separates a d [b; c] [e] ->
  figure_area_via [a; b; c; d; e] [(a, b, c); (c, d, a); (d, e, a)]
                  (quad_area_ac a b c d + area d e a) /\
  0m < quad_area_ac a b c d + area d e a /\
  Forall tri_nondeg [(a, b, c); (c, d, a); (d, e, a)].
Proof.
  intros Hq Hn Hs.
  pose proof (figure_area_add_tri a d [b; c] e _ _
                (proj1 (cquad_figure_area _ _ _ _ _ _ _ _ Hq)) Hn Hs) as HA.
  simpl in HA.
  split; [exact HA |].
  split; [exact (figure_area_pos _ _ _ HA) |].
  exact (dissected_tris_nondeg _ _ (proj1 HA)).
Qed.

(** Well-definedness for quadrilaterals reproves Polygon.v's diagonal
    independence for convex quadrilaterals. *)
Lemma t_cquad_indep_again a b c d AB BC CD DA :
  cquad a b c d AB BC CD DA -> quad_area_ac a b c d = quad_area_bd a b c d.
Proof.
  intro Hq. destruct (cquad_figure_area _ _ _ _ _ _ _ _ Hq) as [H1 H2].
  apply (quad_figure_area_unique a b c d); [exists [(a, b, c); (c, d, a)] | exists [(b, c, d); (d, a, b)]]; assumption.
Qed.

(** Any quadrilateral (convex or not): the I.45 cut along bd and any
    other cutting give the same area. *)
Lemma t_quad_any_cut a b c d T A :
  nondeg b c d -> nondeg d a b -> separates b d [c] [a] ->
  figure_area_via [a; b; c; d] T A -> A = area a b d + area d b c.
Proof.
  intros H1 H2 Hs HA.
  apply (quad_figure_area_unique a b c d); [exists T; exact HA |].
  eexists. exact (t_I45_figure a b c d H1 H2 Hs).
Qed.

(** A parallelogram is a figure with its parallelogram area, and the
    figure area does not depend on the vertex we start from. *)
Lemma t_pgram_figure a b c d A :
  pgram_area_is a b c d A -> figure_area [b; c; d; a] A.
Proof.
  intro HA. destruct (pgram_figure_area _ _ _ _ _ HA) as [H1 _].
  exists [(a, b, c); (c, d, a)]. exact (figure_area_rot _ _ _ H1).
Qed.

(** Polygon.v's convex fan areas embed. *)
Lemma t_polygon_embed a b c d A B :
  is_polygon_area [a; b; c; d] A -> figure_area [a; b; c; d] B -> A = B.
Proof.
  intros HA HB.
  exact (quad_figure_area_unique _ _ _ _ _ _ (polygon_area_figure_area4 _ _ _ _ _ HA) HB).
Qed.

(** A triangle has only itself as a cutting. *)
Lemma t_triangle a b c A : figure_area [c; a; b] A -> A = area a b c.
Proof.
  intro HA. rewrite (triangle_figure_area_unique c a b A HA).
  area_canon [a; b; c]. reflexivity.
Qed.

End T.

Print Assumptions figure_area_glue.
Print Assumptions figure_area_pos.
Print Assumptions dissected_tris_in.
Print Assumptions quad_figure_area_unique.
Print Assumptions polygon_area_figure_area4.
Print Assumptions t_I45_figure.
Print Assumptions t_pentagon.
Print Assumptions t_quad_any_cut.
