(** * Euclid, Elements, Book I, Proposition 41

    "If a parallelogram has the same base with a triangle and is in the
    same parallels, then the parallelogram is double the triangle."

    Port of LeanEuclid's Book/Prop41.lean, step for step: join ac; the
    triangles abc and ebc are equal (I.37, in the form 37'), and the
    parallelogram is double abc (I.34); the case e = a (omitted by
    Euclid) needs only I.34.
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
    finds by itself: the convexity facts of the parallelogram (bridge
    lemma [fp_facts], Book1_Prop34.v; LeanEuclid's SMT theory has the
    extra axiom [parallelogram_same_side]).
    Also [proposition_41_pgram], in Euclid's words with Polygon.v's
    [pgram_area_is]: the parallelogram is double the triangle. *)

From SystemE Require Import Tactics Polygon Book1_Prop34 Book1_Prop37.

Section Prop41.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_41 : forall (a b c d e : Point)
    (AE BC AB CD BE CE : Line),
  form_parallelogram a d b c AE BC AB CD /\ form_triangle e b c BE BC CE /\
  on_line e AE /\ ~ intersects_line AE BC ->
  area a b c + area a c d = area e b c + area e b c.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a d b c AE BC AB CD).
  euclid_apply (line_from_points a c) as AC.
  euclid_apply (proposition_34 d a c b AE BC CD AB AC).
  euclid_cases (a = e).
  - (* Omitted by Euclid. *)
    euclid_finish.
  - euclid_apply (proposition_37' a b c e AB BC AC BE CE AE).
    euclid_finish.
Qed.

(** Euclid's reading: the parallelogram adcb (Polygon.v's area, the two
    triangles cut off by a diameter) is double the triangle ebc. *)
Corollary proposition_41_pgram : forall (a b c d e : Point) (A : Area)
    (AE BC AB CD BE CE : Line),
  form_parallelogram a d b c AE BC AB CD /\ form_triangle e b c BE BC CE /\
  on_line e AE /\ pgram_area_is a b c d A ->
  A = area e b c + area e b c.
Proof.
  euclid_intros.
  euclid_apply (proposition_41 a b c d e AE BC AB CD BE CE).
  euclid_finish.
Qed.

End Prop41.

Print Assumptions proposition_41.
Print Assumptions proposition_41_pgram.
