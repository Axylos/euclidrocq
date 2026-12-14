(** Tests for Polygon.v.
    Compile: coqc -Q src SystemE tests/PolygonTests.v *)
From Coq Require Import List.
From SystemE Require Import SystemE_Core MagnitudeTactic Polygon.
Import ListNotations.
Local Open Scope mag_scope.

Section T.
Context `{SystemE}.

(** The area canonicaliser identifies all six orders. *)
Lemma t_area_canon a b c :
  area c b a + area b a c = area a b c + area a c b.
Proof. area_canon [a; b; c]. mag_linear. Qed.

(** A parallelogram given only by sides on parallel (distinct,
    non-meeting) lines: its diagonals cross, and both diagonals give the
    same area. *)
Lemma t_pgram_from_sides a b c d AB BC CD DA :
  on_line a AB -> on_line b AB -> on_line b BC -> on_line c BC ->
  on_line c CD -> on_line d CD -> on_line d DA -> on_line a DA ->
  AB <> CD -> BC <> DA ->
  ~ intersects_line AB CD -> ~ intersects_line BC DA ->
  (exists e, between a e c /\ between b e d) /\
  area a b c + area a c d = area a b d + area b c d.
Proof.
  intros. assert (Hp : pgram a b c d AB BC CD DA) by (apply pgram_intro; assumption).
  split.
  - exact (cquad_diagonals_cross _ _ _ _ _ _ _ _ (proj1 Hp)).
  - pose proof (pgram_area_diag_indep _ _ _ _ _ _ _ _ Hp) as E.
    unfold quad_area_ac, quad_area_bd in E.
    area_canon [a; b; c; d]. mag_linear.
Qed.

(** The relational area of a parallelogram is the same from every vertex. *)
Lemma t_pgram_area_rot2 a b c d A :
  pgram_area_is a b c d A -> pgram_area_is c d a b A.
Proof. intro HA. exact (pgram_area_is_rot _ _ _ _ _ (pgram_area_is_rot _ _ _ _ _ HA)). Qed.

(** Two parallelograms with equal areas: the relation transports along
    an area equation (Common Notion 1). *)
Lemma t_pgram_area_eq a b c d p q r s A B :
  pgram_area_is a b c d A -> pgram_area_is p q r s B ->
  quad_area_bd a b c d = quad_area_bd p q r s -> A = B.
Proof.
  intros HA HB E.
  rewrite (pgram_area_is_bd _ _ _ _ _ HA), (pgram_area_is_bd _ _ _ _ _ HB).
  exact E.
Qed.

(** LeanEuclid's two parallelogram axioms, used as theorems: cutting
    a parallelogram twice. *)
Lemma t_leaneuclid a b c d e f AB CD AC BD :
  form_parallelogram a b c d AB CD AC BD -> between a e b -> between c f d ->
  area a c f + area a f e + area e f d + area e d b =
  area b a c + area b c d.
Proof.
  intros Hf Hae Hcf.
  rewrite (sum_parallelograms_area a b c d e f AB CD AC BD Hf Hae Hcf).
  exact (parallelogram_area a b c d AB CD AC BD Hf).
Qed.

(** Polygons: a convex quadrilateral has an area via the fan at its first
    vertex, and all its fan areas agree. *)
Lemma t_quad_polygon_area a b c d :
  convex_polygon [a; b; c; d] ->
  is_polygon_area [a; b; c; d] (area a b c + area a c d).
Proof.
  intro Hcv. exists (fan_at [a; b; c; d]).
  split; [exact Hcv | split; [exists 0; reflexivity |]].
  simpl. rewrite madd_0_r. reflexivity.
Qed.

Lemma t_quad_fan_from_c a b c d A :
  convex_polygon [a; b; c; d] -> is_polygon_area [a; b; c; d] A ->
  A = area c d a + area c a b.
Proof.
  intros Hcv HA.
  assert (HB : is_polygon_area [a; b; c; d] (area c d a + area c a b)).
  { exists (fan_at (rotate 2 [a; b; c; d])).
    split; [exact Hcv | split; [exists 2; reflexivity |]].
    simpl. rewrite madd_0_r. reflexivity. }
  exact (convex_quad_area_unique _ _ _ _ _ _ HA HB).
Qed.

End T.

Print Assumptions parallelogram_area.
Print Assumptions sum_parallelograms_area.
Print Assumptions convex_quad_area_unique.
Print Assumptions t_pgram_from_sides.
Print Assumptions t_quad_fan_from_c.
