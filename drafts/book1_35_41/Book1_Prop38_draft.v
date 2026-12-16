(** * Euclid, Elements, Book I, Proposition 38

    "Triangles which are on equal bases and in the same parallels equal
    one another."

    Port of LeanEuclid's Book/Prop38.lean, step for step: through b draw
    bg parallel to ca, and through f draw fh parallel to de (I.31), both
    meeting ad; the parallelograms gbca and defh are equal (I.36, in the
    form 36'), and the triangles are their halves (I.34).
    Differences from LeanEuclid:
      - That bg and fh meet ad (found by LeanEuclid's SMT-backed
        [euclid_apply], whose theory contains Playfair) is
        [parallel_transversal_meets] (Book1_Prop30.v).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: the sides of the parallelograms are on
        non-meeting lines ([not_intersects_sym], [parallel_off],
        [same_side_of_parallel] from Polygon.v); and the two diagonal
        sums of defh are equal (Polygon.v's theorem [parallelogram_area],
        an axiom in LeanEuclid).
      - The hypotheses that c and e lie between b and f are not used
        (36' covers every position of the bases). *)

From SystemE Require Import Tactics Polygon Book1_Prop30 Book1_Prop31
  Book1_Prop34 Book1_Prop36.

Section Prop38.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_38 : forall (a b c d e f : Point)
    (AD BF AB AC DE DF : Line),
  on_line a AD /\ on_line d AD /\ form_triangle a b c AB BF AC /\
  form_triangle d e f DE BF DF /\ ~ intersects_line AD BF /\
  between b c f /\ between b e f /\ length b c = length e f ->
  area a b c = area d e f.
Proof.
  euclid_intros.
  euclid_apply (not_intersects_sym AD BF).
  euclid_apply (parallel_off AD BF b).
  euclid_apply (parallel_off AD BF f).
  euclid_apply (parallel_off BF AD a).
  euclid_apply (parallel_off BF AD d).
  euclid_apply (proposition_31 b a c AC) as BG.
  euclid_apply (not_intersects_sym BG AC).
  euclid_apply (parallel_off BG AC c).
  euclid_apply (parallel_transversal_meets b BF AD BG).
  euclid_apply (intersection_lines BG AD) as g.
  euclid_apply (parallel_off AC BG g).
  euclid_apply (same_side_of_parallel AC BG g b).
  euclid_apply (proposition_31 f d e DE) as FH.
  euclid_apply (not_intersects_sym FH DE).
  euclid_apply (parallel_off FH DE e).
  euclid_apply (parallel_off FH DE d).
  euclid_apply (parallel_transversal_meets f BF AD FH).
  euclid_apply (intersection_lines FH AD) as h.
  euclid_apply (parallel_off DE FH h).
  euclid_apply (same_side_of_parallel FH DE d e).
  euclid_apply (same_side_of_parallel DE FH h f).
  euclid_apply (proposition_36' g b c a d e f h AD BF BG AC DE FH).
  euclid_apply (proposition_34 g a b c AD BF BG AC AB).
  euclid_apply (proposition_34 e f d h BF AD DE FH DF).
  euclid_apply (parallelogram_area d h e f AD BF DE FH).
  euclid_finish.
Qed.

End Prop38.

Print Assumptions proposition_38.
