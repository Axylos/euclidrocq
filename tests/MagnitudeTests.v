(** Tests for [mag_linear].  Compile: coqc -Q src SystemE tests/MagnitudeTests.v *)
Require Import SystemE.MagnitudeTactic.
Open Scope mag_scope.

Section T.
Context {S A : Type} `{Magnitude S} `{Magnitude A}.
Variable len : nat -> nat -> S.
Variable ang : nat -> nat -> nat -> A.

(** Prop. I.1 style equality chain. *)
Lemma prop1_chain a b c :
  len a c = len a b -> len b c = len b a -> len b a = len a b ->
  len a c = len b c /\ len b c = len a b.
Proof. mag_linear. Qed.

(** Common Notion 3: if equals are subtracted from equals ... *)
Lemma cn3 x y z w : x + z = y + w -> z = w -> x = y.
Proof. mag_linear. Qed.

(** Common Notion 2: equals added to equals. *)
Lemma cn2 a b c d : len a b = len c d -> len 1 2 = len 3 4 ->
  len a b + len 1 2 = len 3 4 + len c d.
Proof. mag_linear. Qed.

(** Whole greater than the part. *)
Lemma whole_part x y : 0m < y -> x < x + y.
Proof. mag_linear. Qed.

Lemma whole_part_le (x y : S) : x <= y + x.
Proof. mag_linear. Qed.

Lemma add_ineq (x y z w : S) : x < y -> z <= w -> x + z < y + w.
Proof. mag_linear. Qed.

Lemma trans_mix (x y z w : S) : x <= y -> y < z -> z <= w -> x < w.
Proof. mag_linear. Qed.

Lemma ge_gt (x y z : S) : x >= y -> y > z -> x > z.
Proof. mag_linear. Qed.

Lemma mmul2 (x : S) : mmul 2 x = x + x.
Proof. mag_linear. Qed.

Lemma mmul_ineq (x y : S) : x < y -> mmul 3 x < mmul 2 y + y.
Proof. mag_linear. Qed.

(** Needs a scaled combination: 2x < y and y < x + z and z <= x  are absurd
    only after doubling/adding. *)
Lemma scaled (x y z : S) : x + x < y -> y < x + z -> z <= x -> False.
Proof. mag_linear. Qed.

(** Two magnitude types, unrelated hypotheses mixed in context. *)
Lemma two_types a b c (p q : A) :
  ang a b c = p -> p < q -> len a b = len b c ->
  len b c = len a b /\ ang a b c < q.
Proof. mag_linear. Qed.

Lemma two_types_false a b c (p : A) (x : S) :
  x < len a b -> ang a b c < p -> p < ang a b c -> False.
Proof. mag_linear. Qed.

Lemma contradiction (x y z : S) : x < y -> y < z -> z < x -> False.
Proof. mag_linear. Qed.

Lemma conj_hyp (x y z : S) : x < y /\ y = z -> x < z.
Proof. mag_linear. Qed.

Lemma neg_hyp (x y z : S) : ~ x < y -> y < z -> ~ z <= x -> False.
Proof. Fail mag_linear. Abort.

Lemma neg_hyp2 (x y z : S) : ~ x < y -> z < y -> z < x.
Proof. mag_linear. Qed.

Lemma neq_hyp (x y : S) : x <> y -> x <= y -> x < y.
Proof. mag_linear. Qed.

Lemma neg_goal (x y : S) : x < y -> ~ y <= x.
Proof. mag_linear. Qed.

Lemma zero_sum (x y : S) : x + y = 0m -> x = 0m.
Proof. mag_linear. Qed.

(** Atoms with structure: opaque applications compared syntactically. *)
Lemma atoms_struct a b :
  len a b + len b a < len (a + 0)%nat b -> len a b < len (a + 0)%nat b.
Proof. mag_linear. Qed.

(** Unrelated hypotheses (over nat, a non-magnitude type) are ignored. *)
Lemma noise (n m : nat) (x y : S) :
  n <> m -> (n > 3)%nat -> (n = m -> False) -> x < y -> x <= y.
Proof. mag_linear. Qed.

(** ** Non-consequences: these must fail. *)
Lemma bad1 (x y : S) : x < y -> y < x.
Proof. Fail mag_linear. Abort.

Lemma bad2 (x y z : S) : x + y = z -> x = z.
Proof. Fail mag_linear. Abort.

(** Would need negative magnitudes: with y=0 it is false. *)
Lemma bad3 (x y : S) : x <= x + y -> 0m < y.
Proof. Fail mag_linear. Abort.

Lemma bad4 (x y z : S) : x < y + z -> x < y.
Proof. Fail mag_linear. Abort.

(** Relations never cross types. *)
Lemma bad5 (x : S) (p : A) : 0m < x -> 0m < p.
Proof. Fail mag_linear. Abort.

End T.

Print Assumptions prop1_chain.
Print Assumptions scaled.
Print Assumptions two_types.
