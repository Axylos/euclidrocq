(** * Euclid, Elements, Book I, Proposition 25

    "If two triangles have the two sides equal to two sides respectively,
    but have the base greater than the base, they will also have the one
    of the angles contained by the equal straight lines greater than the
    other."

    Port of LeanEuclid's Book/Prop25.lean, step for step: suppose the
    angle bac is not greater than edf; if equal, the bases are equal
    (I.4); if less, bc is less than ef (I.24); either way a
    contradiction.  LeanEuclid's classical [by_cases] is [euclid_cases]
    under a goal of [False] (constructive).
    No extra steps were needed. *)

From SystemE Require Import Tactics Book1_Prop4 Book1_Prop24.

Section Prop25.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_25 : forall (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  form_triangle a b c AB BC AC /\ form_triangle d e f DE EF DF /\
  length a b = length d e /\ length a c = length d f /\
  length e f < length b c ->
  angle e d f < angle b a c.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_cases (angle b a c = angle e d f).
  - euclid_apply (proposition_4 a b c d e f AB BC AC DE EF DF).
    euclid_finish.
  - euclid_apply (proposition_24 d e f a b c DE EF DF AB BC AC).
    euclid_finish.
Qed.

End Prop25.

Print Assumptions proposition_25.
