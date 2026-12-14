(** * Numbers/BookVIII.v: Book VIII highlights -- VIII.14-17 (squares and
    cubes measuring one another)

    Library arithmetic is allowed (bridge [times_is_mul], BookVII_05_16.v).

    Deviation: Euclid proves VIII.14-15 through mean proportionals (VIII.11-12)
    and VIII.7 ("if the first measures the last, it measures the second").
    Those propositions are not formalised here; we instead reduce both
    numbers by their greatest common measure (VII.2, VII.33), so that the
    quotients are relatively prime (VII.22), and then use VII.27 (their
    squares and cubes are relatively prime) -- Book VII results only. *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32 Numbers.BookVII_33_39.

(** Shared step: a number relatively prime to a number it measures is the
    unit (it is a common measure of itself and the other). *)
Lemma rel_prime_self_measure : forall x y, 1 <= x -> rel_prime x y -> measures x y -> x = 1.
Proof. intros x y Hx Hr Hm. apply Hr; [apply measures_refl|exact Hm]. Qed.

(** ** Proposition VIII.14 *)

(** "If a square measures a square, then the side also measures the side;
    and, if the side measures the side, then the square also measures the
    square." *)
Theorem prop_VIII_14 : forall a b, 1 <= a -> 1 <= b ->
  (measures (times a a) (times b b) <-> measures a b).
Proof.
  intros a b Ha Hb. split.
  - intros [k Hk].
    destruct (prop_VII_33 a b Ha Hb) as (c & d & g & _ & Hc & Hd & _ & L).
    pose proof (prop_VII_22 c d L) as R. pose proof L as (Hc1 & Hd1 & _).
    assert (Hg : 1 <= g) by (apply (times_pos_inv_r c); lia).
    destruct (prop_VII_27 c d Hc1 Hd1 R) as [R2 _].
    assert (M : measures (times c c) (times d d)).
    { exists k. subst. to_mul. apply (Nat.mul_cancel_r _ _ (g * g)); [nia|]. nia. }
    apply rel_prime_self_measure in M; [|apply times_pos; auto|exact R2].
    assert (c = 1) by (to_mul; nia). subst c.
    exists d. subst. rewrite times_1_l. reflexivity.
  - intros [k Hk]. exists (times k k). subst. to_mul. ring.
Qed.

(** ** Proposition VIII.15 *)

(** "If a cubic number measures a cubic number, then the side also measures
    the side; and, if the side measures the side, then the cube also
    measures the cube." *)
Theorem prop_VIII_15 : forall a b, 1 <= a -> 1 <= b ->
  (measures (times a (times a a)) (times b (times b b)) <-> measures a b).
Proof.
  intros a b Ha Hb. split.
  - intros [k Hk].
    destruct (prop_VII_33 a b Ha Hb) as (c & d & g & _ & Hc & Hd & _ & L).
    pose proof (prop_VII_22 c d L) as R. pose proof L as (Hc1 & Hd1 & _).
    assert (Hg : 1 <= g) by (apply (times_pos_inv_r c); lia).
    destruct (prop_VII_27 c d Hc1 Hd1 R) as [_ R3].
    assert (M : measures (times c (times c c)) (times d (times d d))).
    { exists k. subst. to_mul. apply (Nat.mul_cancel_r _ _ (g * g * g)); [nia|]. nia. }
    apply rel_prime_self_measure in M; [|repeat apply times_pos; auto|exact R3].
    assert (c = 1) by (to_mul; nia). subst c.
    exists d. subst. rewrite times_1_l. reflexivity.
  - intros [k Hk]. exists (times k (times k k)). subst. to_mul. ring.
Qed.

(** ** Propositions VIII.16-17 *)

(** "If a square does not measure a square, then neither does the side
    measure the side; and, if the side does not measure the side, then
    neither does the square measure the square."  (From VIII.14.) *)
Theorem prop_VIII_16 : forall a b, 1 <= a -> 1 <= b ->
  (~ measures (times a a) (times b b) <-> ~ measures a b).
Proof. intros a b Ha Hb. rewrite prop_VIII_14 by auto. tauto. Qed.

(** VIII.17: the same for cubes (from VIII.15). *)
Theorem prop_VIII_17 : forall a b, 1 <= a -> 1 <= b ->
  (~ measures (times a (times a a)) (times b (times b b)) <-> ~ measures a b).
Proof. intros a b Ha Hb. rewrite prop_VIII_15 by auto. tauto. Qed.
