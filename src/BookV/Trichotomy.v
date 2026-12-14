(** * BookV/Trichotomy.v: trichotomy of ratios (proved, not assumed)

    Euclid uses without proof that of two ratios one is greater or they
    are the same (V.10, V.18, XII.2); Joyce's guide to Def V.4 notes it
    needs Def V.4.  Trap T12: it must be proved, never assumed.

    - [ratio_exclusive]: at most one of a:b::c:d, a:b > c:d, c:d > a:b
      (no Archimedes needed; Definitions.v).
    - [proportional_of_not_greater]: if neither ratio is greater, they
      are the same.  Constructive; uses differences and Def V.4.
    - [ratio_trichotomy_nn]: the trichotomy cannot fail (constructive).
    - [ratio_trichotomy]: the disjunction itself.  This needs excluded
      middle (Classical_Prop.classic): deciding which ratio is greater is
      like deciding the order of two real numbers, which no constructive
      proof can do.  Nothing else in Book V depends on it. *)

Require Import Arith Lia Classical_Prop.
Require Export SystemE.BookV.Definitions.

Local Open Scope mag_scope.

Section Equal.
Context {M N : Type} `{Magnitude M} `{Magnitude N} `{!MagnitudeDiff N} `{!Archimedean N}.

(** If m·a = n·b but m·c < n·d, then a : b > c : d: take k with
    k·(n·d − m·c) > c; then (k m + 1)·a > (k n)·b, (k m + 1)·c < (k n)·d. *)
Lemma greater_of_equal_multiples (a b : M) (c d : N) m n :
  m <> 0 -> n <> 0 -> 0m < a ->
  mmul m a = mmul n b -> mmul m c < mmul n d -> greater_ratio a b c d.
Proof.
  intros Hm Hn Pa E L.
  destruct (mag_diff _ _ L) as [e He].
  assert (Pe : 0m < e) by (apply (mlt_add_pos (mmul m c)); now rewrite He).
  destruct (archimedes e c Pe) as [k Hk].
  assert (Kk : k <> 0) by (intros ->; exact (mzero_least _ Hk)).
  exists (S (k * m)), (k * n). repeat split; [lia|lia| |].
  - rewrite mmul_S, !mmul_mul, <- E. rewrite madd_comm. now apply mlt_add_r.
  - rewrite mmul_S, !mmul_mul, <- He, mmul_madd. left.
    rewrite madd_comm. apply madd_lt_mono_l. exact Hk.
Qed.

End Equal.

Section Tri.
Context {M N : Type} `{Magnitude M} `{Magnitude N}
  `{!MagnitudeDiff M} `{!Archimedean M} `{!MagnitudeDiff N} `{!Archimedean N}.
Implicit Types a b : M.
Implicit Types c d : N.

Lemma ratio_exclusive a b c d :
  ~ (proportional a b c d /\ greater_ratio a b c d) /\
  ~ (proportional a b c d /\ greater_ratio c d a b) /\
  ~ (greater_ratio a b c d /\ greater_ratio c d a b).
Proof.
  repeat split; intros [A B].
  - exact (proportional_not_greater _ _ _ _ A B).
  - exact (proportional_not_greater' _ _ _ _ A B).
  - exact (greater_ratio_asym _ _ _ _ A B).
Qed.

Lemma proportional_of_not_greater a b c d : 0m < a -> 0m < c ->
  ~ greater_ratio a b c d -> ~ greater_ratio c d a b -> proportional a b c d.
Proof.
  intros Pa Pc G1 G2. apply proportional_of_forward. intros m n Hm Hn.
  repeat split; intro K.
  - destruct (mlt_total (mmul m c) (mmul n d)) as [L|[E|L]]; [exact L|exfalso..].
    + apply G2. apply (greater_of_equal_multiples c d a b m n); auto.
    + apply G2. exists m, n. repeat split; auto; now left.
  - destruct (mlt_total (mmul m c) (mmul n d)) as [L|[E|L]]; [exfalso|exact E|exfalso].
    + apply G1. apply (greater_of_equal_multiples a b c d m n); auto.
    + apply G2. exists m, n. repeat split; auto; now right.
  - apply mlt_by_contra. intro L. apply G1. exists m, n. repeat split; auto.
Qed.

Lemma ratio_trichotomy_nn a b c d : 0m < a -> 0m < c ->
  ~ ~ (proportional a b c d \/ greater_ratio a b c d \/ greater_ratio c d a b).
Proof.
  intros Pa Pc Hn. apply Hn. left. apply proportional_of_not_greater; auto.
Qed.

(** The disjunctive form: uses [classic] (see the header). *)
Lemma ratio_trichotomy a b c d : 0m < a -> 0m < c ->
  proportional a b c d \/ greater_ratio a b c d \/ greater_ratio c d a b.
Proof.
  intros Pa Pc. apply NNPP. now apply ratio_trichotomy_nn.
Qed.

End Tri.
