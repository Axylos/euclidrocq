(** itauto + mag_linear: propositional case splits over magnitude facts. *)
Require Import SystemE.MagnitudeTactic.
Require Import SystemE.MagnitudeItauto.
Open Scope mag_scope.
Section T.
Context {S A : Type} `{Magnitude S} `{Magnitude A}.
Lemma c1 (x y z : S) : (x < y \/ x = z) -> z < y -> x < y.
Proof. itauto mag_linear. Qed.
Lemma c2 (x y z : S) (p q : A) : (x < y \/ p < q) -> (y <= x) -> (q < p \/ q = p) -> False.
Proof. itauto mag_linear. Qed.
Lemma c3 (x y : S) : x <= y -> x + x <= y + y.
Proof. itauto mag_linear. Qed.
(** Needs a case split on x < y (decidable via [DecP2_mlt]). *)
Lemma c4 (x y z : S) : (x < y -> z < y) -> x + z < y + y \/ y <= x.
Proof. itauto mag_linear. Qed.
Lemma c5 (x y z : S) : (x < y \/ x = y) -> (y < z \/ y = z) -> (x < z \/ x = z).
Proof. itauto mag_linear. Qed.
End T.
Section U.
Context {S : Type} `{Magnitude S}.
Lemma c6 (x y : S) : x < y \/ x = y \/ y < x.
Proof. itauto mag_linear. Qed.
Lemma c7 (x y z : S) : (x < y -> False) -> x <> y -> y < x.
Proof. itauto mag_linear. Qed.
(** Not valid (x = y). *)
Lemma c8 (x y : S) : x < y \/ y < x.
Proof. Fail itauto mag_linear. Abort.
End U.
Print Assumptions c4.
