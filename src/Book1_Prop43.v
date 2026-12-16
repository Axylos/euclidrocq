(** * Euclid, Elements, Book I, Proposition 43

    "In any parallelogram the complements of the parallelograms about
    the diameter equal one another."

    Port of LeanEuclid's Book/Prop43.lean, step for step: the diameter
    ac bisects the parallelograms adcb, ahke and kfcg (I.34, three
    times); cut the triangles adc and abc along the points of the sides
    ([sum_areas_if], six times) and the complements hdfk and ebgk along
    their diameters (Polygon.v's theorem [parallelogram_area], twice; an
    axiom in LeanEuclid); then, as Euclid says, from equals take equals:
    the complements are what is left of the halves adc and abc when the
    equal halves of ahke and kfcg are taken away.

    The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
    finds by itself.  LeanEuclid's SMT theory gets them from its extra
    axiom [parallelogram_same_side]; here they come from the bridge
    lemmas of Book1_Prop34.v ([fp_facts], [fp_intro]) and Polygon.v
    ([same_side_of_parallel], [parallel_off]):
      - k is between a and c: h is between a and d, so a and d are on
        opposite sides of gh, while d and c are on one side (cd is
        parallel to gh); so the diameter crosses gh, at k ([pasch_4]);
      - then a and c are on opposite sides of ef, so e is between a and
        b, and f between d and c; and a and c are on opposite sides of
        gh, so g is between b and c ([pasch_4], each time with
        [same_side_of_parallel] for the side of the parallel);
      - the parallelograms dacb, hake, fkcg (the hypotheses, read from
        another vertex), hdkf and ebkg ([fp_intro]). *)

From SystemE Require Import Tactics Polygon Book1_Prop34.

Section Prop43.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_43 : forall (a b c d e f g h k : Point)
    (AD BC AB CD AC EF GH : Line),
  form_parallelogram a d b c AD BC AB CD /\ distinct_points_on_line a c AC /\
  on_line k AC /\ between a h d /\ form_parallelogram a h e k AD EF AB GH /\
  form_parallelogram k f g c EF BC GH CD ->
  area e b g + area e g k = area h k f + area h f d.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a d b c AD BC AB CD).
  euclid_apply (fp_facts a h e k AD EF AB GH).
  euclid_apply (fp_facts k f g c EF BC GH CD).
  (* k is between a and c *)
  euclid_apply (parallel_off GH CD d).
  euclid_apply (parallel_off GH CD c).
  euclid_apply (parallel_off GH AB a).
  euclid_apply (parallel_off GH AB b).
  euclid_apply (same_side_of_parallel GH CD d c).
  euclid_apply (same_side_of_parallel GH AB a b).
  euclid_assert (~ same_side a c GH).
  euclid_apply (pasch_4 a k c GH AC).
  (* e between a and b, f between d and c, g between b and c *)
  euclid_apply (parallel_off EF AD a).
  euclid_apply (parallel_off EF AD d).
  euclid_apply (parallel_off EF BC b).
  euclid_apply (parallel_off EF BC c).
  euclid_apply (same_side_of_parallel EF AD a d).
  euclid_apply (same_side_of_parallel EF BC b c).
  euclid_assert (~ same_side a c EF).
  euclid_assert (~ same_side a b EF).
  euclid_assert (~ same_side d c EF).
  euclid_assert (~ same_side b c GH).
  euclid_apply (pasch_4 a e b EF AB).
  euclid_apply (pasch_4 d f c EF CD).
  euclid_apply (pasch_4 b g c GH BC).
  (* the parallelograms, read from the vertices LeanEuclid uses *)
  euclid_apply (fp_intro d a c b AD BC CD AB).
  euclid_apply (fp_intro h a k e AD EF GH AB).
  euclid_apply (fp_intro f k c g EF BC CD GH).
  euclid_apply (fp_intro h d k f AD EF GH CD).
  euclid_apply (fp_intro e b k g AB GH EF BC).
  euclid_apply (proposition_34 d a c b AD BC CD AB AC).
  euclid_apply (proposition_34 h a k e AD EF GH AB AC).
  euclid_apply (proposition_34 f k c g EF BC CD GH AC).
  (* the triangle adc and the complement hdfk *)
  euclid_apply (sum_areas_if a c k d AC).
  euclid_apply (sum_areas_if a d h k AD).
  euclid_apply (sum_areas_if d c f k CD).
  euclid_apply (parallelogram_area h d k f AD EF GH CD).
  (* the triangle abc and the complement ebgk *)
  euclid_apply (sum_areas_if a c k b AC).
  euclid_apply (sum_areas_if a b e k AB).
  euclid_apply (sum_areas_if b c g k BC).
  euclid_apply (parallelogram_area e b k g AB GH EF BC).
  euclid_assert (area a e k + area k g c = area a h k + area k f c).
  euclid_assert (area a h k + area k f c + area h k f + area h f d =
                 area d a c).
  euclid_finish.
Qed.

End Prop43.

Print Assumptions proposition_43.
