(** * Euclid, Elements, Book I, Proposition 8

    "If two triangles have the two sides equal to two sides respectively,
    and have also the base equal to the base, they will also have the
    angles equal which are contained by the equal straight lines."

    Port of LeanEuclid's Book/Prop08.lean, step for step:
      - superpose the triangle bca on the base ef, with a on the side of d
        ([superposition_full], LeanEuclid's form of the rule, derived from
        the errata rule in Book1_Prop4.v);
      - b falls on e and c on f;
      - if a fell elsewhere than d, there would be two triangles on ef, on
        the same side, with equal sides from e and from f: impossible by
        I.7.  So a falls on d, and the angles at a and d are equal.
    LeanEuclid's classical [by_cases d = g] is [euclid_cases], which is
    constructive for points. *)

From SystemE Require Import Tactics Book1_Prop4 Book1_Prop7.

Section Prop8.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_8 : forall (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  form_triangle a b c AB BC AC /\ form_triangle d e f DE EF DF /\
  length a b = length d e /\ length a c = length d f /\
  length b c = length e f ->
  angle b a c = angle e d f.
Proof.
  euclid_intros.
  euclid_apply (superposition_full b c a e f d BC AC AB EF) as c' g CG' EG.
  euclid_assert (c' = f).
  euclid_cases (d = g).
  - euclid_finish.
  - euclid_apply (proposition_7 e f d g EF DE DF EG CG').
    euclid_finish.
Qed.

End Prop8.

Print Assumptions proposition_8.
