(** * Laying off a given length on a line (after I.2)

    LeanEuclid's [extend_point_longer] (an extra construction axiom, not
    in System E) followed by I.3 is used in I.42″, 42‴, 46 and 48 to put
    a point on a line at a given distance.  Here this is Euclid's own way
    of doing it, as in I.3, I.16, I.22: carry the length to the point
    (I.2′), draw the circle, and take its intersection with the line
    ([intersection_circle_line_extending_points]).

    - [extend_by]: beyond b on the line ab, be equal to cd;
    - [lay_off_on_ray]: on the ray from a through b, ae equal to cd;
    - [ray_same_side]: points of one ray from a point of L are on one
      side of L.

    These are supporting lemmas, not propositions of Euclid; they use
    only E's rules and I.2′. *)

From SystemE Require Import Tactics Book1_Prop2.

Section Extend.
Context `{SystemE}.
Open Scope mag_scope.

Lemma extend_by : forall (a b c d : Point) (L : Line),
  distinct_points_on_line a b L /\ c <> d ->
  exists e : Point, on_line e L /\ between a b e /\ length b e = length c d.
Proof.
  euclid_intros.
  euclid_apply (line_from_points c d) as CD.
  euclid_apply (proposition_2' b c d CD) as p.
  euclid_apply (circle_from_points b p) as α.
  euclid_apply (intersection_circle_line_extending_points α L b a) as e.
  euclid_apply (point_on_circle_onlyif b p e α).
  exists e.
  euclid_finish.
Qed.

Lemma lay_off_on_ray : forall (a b c d : Point) (L : Line),
  distinct_points_on_line a b L /\ c <> d ->
  exists e : Point, on_line e L /\ e <> a /\ ~ between e a b /\
    length a e = length c d.
Proof.
  euclid_intros.
  euclid_apply (extend_by b a c d L) as m.
  euclid_apply (extend_by m a c d L) as e.
  (* b and e are both on the other side of a from m: across any other
     line M through a ([same_side_pigeon_hole]) *)
  euclid_apply (exists_point_off_line L) as p.
  euclid_apply (line_from_points a p) as M.
  euclid_assert (~ on_line b M /\ ~ on_line m M /\ ~ on_line e M).
  euclid_have (~ between e a b).
  { intro Hb.
    euclid_apply (same_side_pigeon_hole b m e M).
    euclid_cases (same_side b e M \/ same_side m e M); euclid_finish. }
  exists e.
  euclid_finish.
Qed.

(** Two points on one ray from a point a of L, along another line M, are
    on the same side of L: of b's opposite point z and c, one is with
    the other ([same_side_pigeon_hole]); if c were with z, b and c would
    straddle L and a would be between them ([pasch_4]). *)
Lemma ray_same_side : forall (a b c : Point) (L M : Line),
  on_line a L /\ on_line a M /\ on_line b M /\ on_line c M /\ L <> M /\
  b <> a /\ c <> a /\ ~ between b a c ->
  same_side b c L.
Proof.
  euclid_intros.
  euclid_assert (~ on_line b L /\ ~ on_line c L).
  euclid_apply (exists_point_opposite L b) as z.
  euclid_apply (same_side_pigeon_hole z b c L).
  euclid_cases (same_side z c L \/ same_side b c L).
  - euclid_have (~ same_side b c L).
    { intro Hs. euclid_finish. }
    euclid_cases (b = c).
    + euclid_finish.
    + euclid_apply (pasch_4 b a c L M).
      euclid_finish.
  - euclid_finish.
Qed.

End Extend.

Print Assumptions extend_by.
Print Assumptions lay_off_on_ray.
Print Assumptions ray_same_side.
