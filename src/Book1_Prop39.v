(** * Euclid, Elements, Book I, Proposition 39

    "Equal triangles which are on the same base and on the same side are
    also in the same parallels."

    Port of LeanEuclid's Book/Prop39.lean, step for step, with the
    deviations below: suppose ad meets bc; through a
    draw ae parallel to bc (I.31), meeting bd at e; the triangles abc and
    ebc are equal (I.37), so ebc equals dbc, the less the greater,
    unless e = d; then ad is ae, which does not meet bc.
    Differences from LeanEuclid:
      - That ae meets bd (found by LeanEuclid's SMT-backed [euclid_apply],
        whose theory contains Playfair) is [parallel_transversal_meets]
        (Book1_Prop30.v).
      - LeanEuclid splits on whether c and d are on the same side of ab
        (the second case, omitted by Euclid, draws the parallel through d
        instead).  Here no split is needed: I.37' (which does not ask on
        which side of ab the apex lies) covers both, except when e = a,
        where the two triangles are the same.
      - "The less equals the greater" is the lemma [p39_same_point]: two
        points e, d of a line through b, on the same side of bc, cutting
        off equal triangles on bc, coincide ([sum_areas_if] and the
        positivity of a triangle, [area_pos]).  LeanEuclid's SMT
        [euclid_finish] finds it, in the first case, by itself.
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: e and a are on the same side of bc as d
        ([same_side_of_parallel]); [not_intersects_sym], [parallel_off]
        for the parallel lines. *)

From SystemE Require Import Tactics Polygon Book1_Prop30 Book1_Prop31
  Book1_Prop34 Book1_Prop37.

Section Prop39.
Context `{SystemE}.
Open Scope mag_scope.

(** Two points of a line L through b, on the same side of the line bc,
    with equal triangles on bc, coincide. *)
Lemma p39_same_point : forall (b c d e : Point) (L M : Line),
  on_line b L /\ on_line d L /\ on_line e L /\ on_line b M /\
  on_line c M /\ b <> c /\ ~ on_line c L /\ same_side d e M /\
  area e b c = area d b c ->
  e = d.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (between_points b e d L).
  euclid_cases (between b e d \/ between e b d \/ between b d e).
  - euclid_apply (sum_areas_if b d e c L).
    euclid_apply (area_pos e d c L).
    euclid_finish.
  - euclid_cases (between e b d \/ between b d e).
    + euclid_finish.
    + euclid_apply (sum_areas_if b e d c L).
      euclid_apply (area_pos d e c L).
      euclid_finish.
Qed.

Theorem proposition_39 : forall (a b c d : Point) (AB BC AC BD CD AD : Line),
  form_triangle a b c AB BC AC /\ form_triangle d b c BD BC CD /\
  same_side a d BC /\ area a b c = area d b c /\
  distinct_points_on_line a d AD ->
  ~ intersects_line AD BC.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (proposition_31 a b c BC) as AE.
  euclid_apply (not_intersects_sym AE BC).
  euclid_apply (parallel_off AE BC b).
  euclid_apply (parallel_transversal_meets b BC AE BD).
  euclid_apply (intersection_lines BD AE) as e.
  euclid_apply (parallel_off BC AE e).
  euclid_apply (same_side_of_parallel BC AE e a).
  euclid_have (area e b c = area a b c).
  { euclid_cases (e = a).
    - euclid_finish.
    - euclid_apply (line_from_points e c) as EC.
      euclid_apply (proposition_37' a b c e AB BC AC BD EC AE).
      euclid_finish. }
  euclid_apply (p39_same_point b c d e BD BC).
  euclid_finish.
Qed.

End Prop39.

Print Assumptions p39_same_point.
Print Assumptions proposition_39.
