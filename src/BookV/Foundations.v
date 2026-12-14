(** * BookV/Foundations.v: the two extra requirements of Book V

    Book V reasons about magnitudes "in general".  Beyond the Common
    Notions encoded in [Magnitude] it needs two more facts, which are
    kept in separate classes so that Books I–IV assume nothing new
    (HANDOFF §4.2):

    - [MagnitudeDiff]: "take the less from the greater" leaves something
      (x < y -> exists z, x + z = y).  Used by V.8, V.25 and the
      trichotomy of ratios.
    - [Archimedean]: Definition V.4, "magnitudes are said to have a ratio
      to one another which can, when multiplied, exceed one another".
      Used by V.8 (hence V.9, V.14, V.16, V.19–V.25) and trichotomy.

    Both hold in the analytic model (model/BookV.v).

    The rest of the file derives the arithmetic of equimultiples that
    Book V uses: comparison of multiples of one magnitude, and the
    "Archimedean floor" (every x lies between consecutive multiples of a
    positive c), which replaces Euclid's "let n be the first multiple
    exceeding ...".  No classical logic: order is decided by [mlt_total]. *)

Require Import Arith Lia.
Require Export SystemE.MagnitudeTactic.

Local Open Scope mag_scope.

Class MagnitudeDiff (M : Type) `{Magnitude M} := {
  mag_diff : forall x y : M, x < y -> exists z, x + z = y
}.

(** Definition V.4, for one kind M: any positive x, multiplied, exceeds y. *)
Class Archimedean (M : Type) `{Magnitude M} := {
  archimedes : forall x y : M, 0m < x -> exists n, y < mmul n x
}.

Section Multiples.
Context {M : Type} `{Magnitude M}.
Implicit Types x y z c : M.

Lemma mmul_pos n x : n <> 0 -> 0m < x -> 0m < mmul n x.
Proof. intros N L. rewrite <- (mmul_zero n). now apply mmul_lt_mono. Qed.

Lemma mmul_le_self n x : n <> 0 -> x <= mmul n x.
Proof.
  intro N. pose proof (mmul_le_n 1 n x ltac:(lia)) as L.
  now rewrite mmul_1 in L.
Qed.

Lemma mmul_eq_zero n x : n <> 0 -> mmul n x = 0m -> x = 0m.
Proof.
  intros N E. apply mle_zero. rewrite <- E. now apply mmul_le_self.
Qed.

(** Strictly more copies of a positive magnitude make a greater one. *)
Lemma mmul_lt_n m n x : (m < n)%nat -> 0m < x -> mmul m x < mmul n x.
Proof.
  intros L P. replace n with (m + S (n - S m))%nat by lia.
  rewrite mmul_add_n. apply mlt_add_r. apply mmul_pos; [lia|exact P].
Qed.

(** Comparing multiples of one magnitude compares the counts. *)
Lemma mmul_lt_n_inv m n x : mmul m x < mmul n x -> (m < n)%nat.
Proof.
  intro L. destruct (Nat.lt_ge_cases m n) as [|G]; [assumption|].
  exfalso. apply (mle_not_lt _ _ (mmul_le_n n m x G)). exact L.
Qed.

Lemma mmul_comm_mul m n x : mmul m (mmul n x) = mmul n (mmul m x).
Proof. rewrite <- !mmul_mul. f_equal. lia. Qed.

Lemma mmul_lt_mono_inv n x y : mmul n x < mmul n y -> x < y.
Proof. apply mmul_lt_cancel. Qed.

Lemma mmul_le_cancel n x y : n <> 0 -> mmul n x <= mmul n y -> x <= y.
Proof.
  intros N [L|E]; [left; exact (mmul_lt_cancel _ _ _ L)
                  |right; exact (mmul_eq_cancel _ _ _ N E)].
Qed.

(** Order is decidable in Prop, so the usual "first n such that" exists. *)
Lemma mlt_dec_prop x y : x < y \/ ~ x < y.
Proof.
  destruct (mlt_total x y) as [L|[E|L]]; [now left|right|right].
  - subst. apply mlt_irrefl.
  - now apply mlt_asym.
Qed.

End Multiples.

Section Arch.
Context {M : Type} `{Magnitude M} `{!Archimedean M}.
Implicit Types x y z c : M.

(** The Archimedean floor: x lies between the k-th and the (k+1)-th
    multiple of a positive c.  This is Euclid's "the first multiple of c
    that exceeds x" (V.8), with the existence of "first" proved. *)
Lemma arch_floor c x : 0m < c ->
  exists k, mmul k c <= x /\ x < mmul (S k) c.
Proof.
  intro P. destruct (archimedes c x P) as [N L].
  induction N as [|N IH].
  - destruct (mzero_least _ L).
  - destruct (mlt_dec_prop x (mmul N c)) as [L'|L'].
    + exact (IH L').
    + exists N. split; [apply mnot_lt_le; exact L'|exact L].
Qed.

End Arch.
