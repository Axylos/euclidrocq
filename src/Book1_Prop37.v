(** * Euclid, Elements, Book I, Proposition 37

    "Triangles which are on the same base and in the same parallels equal
    one another."

    Port of LeanEuclid's Book/Prop37.lean, step for step: through b draw
    be parallel to ca, and through c draw cf parallel to bd (I.31), both
    meeting ad; the parallelograms ebca and dbcf are equal (I.35, in the
    form 35'), and the triangles are their halves (I.34).  37' (without
    "d on c's side of ab") splits as LeanEuclid does.
    Differences from LeanEuclid:
      - That be meets ad, and that cf meets ad, LeanEuclid's SMT-backed
        [euclid_apply] finds by itself; its SMT theory contains the
        extra axiom [parallel_line_unique] (Playfair).  Here it is
        [parallel_transversal_meets] (Book1_Prop30.v), proved from
        Post. 5: be passes through b, on bc, and is not bc (it is
        parallel to ca, which meets bc); and ad is parallel to bc.
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: the parallelograms' sides are on non-meeting
        lines, turned round with Polygon.v's [not_intersects_sym]
        (instead of the extra axiom [intersection_symm]); e and b are on
        one side of ac and d and c on one side of bd
        ([same_side_of_parallel]); in 37', a and c are on the same side
        of bd ([triple_incidence_2]).
      - The hypothesis "d on c's side of ab" of 37 is not used by the
        proof (35' covers every position of the two parallelograms). *)

From SystemE Require Import Tactics Polygon Book1_Prop30 Book1_Prop31
  Book1_Prop34 Book1_Prop35.

Section Prop37.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_37 : forall (a b c d : Point) (AB BC AC BD CD AD : Line),
  form_triangle a b c AB BC AC /\ form_triangle d b c BD BC CD /\
  distinct_points_on_line a d AD /\ ~ intersects_line AD BC /\
  same_side d c AB ->
  area a b c = area d b c.
Proof.
  euclid_intros.
  euclid_apply (not_intersects_sym AD BC).
  euclid_apply (parallel_off AD BC b).
  euclid_apply (parallel_off AD BC c).
  euclid_apply (proposition_31 b a c AC) as BE.
  euclid_apply (not_intersects_sym BE AC).
  euclid_apply (parallel_off BE AC c).
  euclid_apply (parallel_transversal_meets b BC AD BE).
  euclid_apply (intersection_lines BE AD) as e.
  euclid_apply (proposition_31 c b d BD) as CF.
  euclid_apply (not_intersects_sym CF BD).
  euclid_apply (parallel_off CF BD b).
  euclid_apply (parallel_off CF BD d).
  euclid_apply (parallel_transversal_meets c BC AD CF).
  euclid_apply (intersection_lines CF AD) as f.
  euclid_apply (parallel_off AC BE e).
  euclid_apply (parallel_off BD CF f).
  euclid_apply (same_side_of_parallel AC BE e b).
  euclid_apply (same_side_of_parallel CF BD d b).
  euclid_apply (same_side_of_parallel BD CF f c).
  euclid_apply (proposition_35' e b c a d f AD BC BE AC BD CF).
  euclid_apply (proposition_34 e a b c AD BC BE AC AB).
  euclid_apply (proposition_34 f d c b AD BC CF BD CD).
  euclid_finish.
Qed.

Theorem proposition_37' : forall (a b c d : Point) (AB BC AC BD CD AD : Line),
  form_triangle a b c AB BC AC /\ form_triangle d b c BD BC CD /\
  distinct_points_on_line a d AD /\ ~ intersects_line AD BC ->
  area a b c = area d b c.
Proof.
  euclid_intros.
  euclid_apply (not_intersects_sym AD BC).
  euclid_apply (parallel_off AD BC b).
  euclid_by_contra.
  euclid_cases (same_side d c AB).
  - euclid_apply (proposition_37 a b c d AB BC AC BD CD AD).
    euclid_finish.
  - euclid_apply (same_side_of_parallel BC AD a d).
    euclid_apply (triple_incidence_2 BC AB BD b c a d).
    euclid_apply (proposition_37 d b c a BD BC CD AB AC AD).
    euclid_finish.
Qed.

End Prop37.

Print Assumptions proposition_37.
Print Assumptions proposition_37'.
