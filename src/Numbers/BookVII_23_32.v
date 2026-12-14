(** * Numbers/BookVII_23_32.v: relatively prime numbers and primes, VII.23-32

    Library arithmetic is allowed (bridge [times_is_mul], BookVII_05_16.v);
    no library gcd, divisibility or prime lemma is used. *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22.

(** The pattern of VII.24 and VII.30: if [d] is relatively prime to [a] and
    [d] measures [a b], then [d] measures [b].  Euclid: [a b = d e], so
    [d : a = b : e] (VII.19); [d, a] are least in their ratio (VII.21), so
    they measure [b, e] the same number of times (VII.20). *)
Lemma rel_prime_measures_product : forall d a b, 1 <= a -> 1 <= b ->
  rel_prime d a -> measures d (times a b) -> measures d b.
Proof.
  intros d a b Ha Hb Hr [e He].
  assert (Hab : 1 <= times a b) by (apply times_pos; auto).
  assert (Hd : 1 <= d) by (apply (times_pos_inv_r e); lia).
  assert (He1 : 1 <= e) by (apply (times_pos_inv_l e d); lia).
  assert (P : proportional d a b e).
  { apply prop_VII_19; auto. rewrite prop_VII_16. lia. }
  destruct (prop_VII_20 d a b e (prop_VII_21 d a Hd Ha Hr) (proportional_sym _ _ _ _ P)) as (k & Hk & _).
  now exists k.
Qed.

(** ** Proposition VII.23 *)

(** "If two numbers are relatively prime, then any number which measures
    one of them is relatively prime to the remaining number." *)
Theorem prop_VII_23 : forall a b d, rel_prime a b -> measures d a -> rel_prime d b.
Proof.
  intros a b d Hr Hd e He1 He2. apply Hr; [exact (measures_trans _ _ _ He1 Hd)|exact He2].
Qed.

(** ** Proposition VII.24 *)

(** "If two numbers are relatively prime to any number, then their product
    is also relatively prime to the same."  Euclid: let [d] measure [a b]
    and [c]; [d] is prime to [a] (VII.23), so it measures [b]
    ([rel_prime_measures_product], i.e. VII.19-21); but [b, c] are
    relatively prime. *)
Theorem prop_VII_24 : forall a b c, 1 <= a -> 1 <= b ->
  rel_prime a c -> rel_prime b c -> rel_prime (times a b) c.
Proof.
  intros a b c Ha Hb Hac Hbc d Hd1 Hd2.
  assert (Hda : rel_prime d a) by exact (prop_VII_23 c a d (rel_prime_sym _ _ Hac) Hd2).
  apply Hbc; [exact (rel_prime_measures_product d a b Ha Hb Hda Hd1)|exact Hd2].
Qed.

(** ** Proposition VII.25 *)

(** "If two numbers are relatively prime, then the product of one of them
    into itself is relatively prime to the remaining one." *)
Theorem prop_VII_25 : forall a b, 1 <= a -> rel_prime a b -> rel_prime (times a a) b.
Proof. intros a b Ha H. now apply prop_VII_24. Qed.

(** ** Proposition VII.26 *)

(** "If two numbers are relatively prime to each of two numbers, then
    their products are also relatively prime."  Euclid: VII.24 twice. *)
Theorem prop_VII_26 : forall a b c d, 1 <= a -> 1 <= b -> 1 <= c -> 1 <= d ->
  rel_prime a c -> rel_prime a d -> rel_prime b c -> rel_prime b d ->
  rel_prime (times a b) (times c d).
Proof.
  intros a b c d Ha Hb Hc Hd Hac Had Hbc Hbd.
  assert (H1 : rel_prime (times a b) c) by (apply prop_VII_24; auto).
  assert (H2 : rel_prime (times a b) d) by (apply prop_VII_24; auto).
  apply rel_prime_sym. apply prop_VII_24; auto; now apply rel_prime_sym.
Qed.

(** ** Proposition VII.27 *)

(** "If two numbers are relatively prime, and each multiplied by itself
    makes a certain number, then the products are relatively prime; and, if
    the original numbers multiplied by the products make certain numbers,
    then the latter are relatively prime." *)
Theorem prop_VII_27 : forall a b, 1 <= a -> 1 <= b -> rel_prime a b ->
  rel_prime (times a a) (times b b) /\ rel_prime (times a (times a a)) (times b (times b b)).
Proof.
  intros a b Ha Hb H.
  assert (Haa : 1 <= times a a) by (apply times_pos; auto).
  assert (Hbb : 1 <= times b b) by (apply times_pos; auto).
  assert (H1 : rel_prime (times a a) b) by (now apply prop_VII_25).
  assert (H2 : rel_prime (times b b) a) by (apply prop_VII_25; auto; now apply rel_prime_sym).
  assert (H3 : rel_prime (times a a) (times b b))
    by (apply rel_prime_sym, prop_VII_24; auto; now apply rel_prime_sym).
  split; auto.
  apply prop_VII_26; auto; try (apply times_pos; auto).
  now apply rel_prime_sym.
Qed.

(** ** Proposition VII.28 *)

(** "If two numbers are relatively prime, then the sum is also prime to
    each of them; and, if the sum of two numbers is relatively prime to any
    one of them, then the original numbers are also relatively prime." *)
Theorem prop_VII_28 : forall a b,
  (rel_prime a b -> rel_prime (a + b) a /\ rel_prime (a + b) b) /\
  (rel_prime (a + b) a -> rel_prime a b) /\
  (rel_prime (a + b) b -> rel_prime a b).
Proof.
  intros a b. split; [|split].
  - intros H. split.
    + intros d H1 H2. apply H; auto. eapply measures_add_inv; eauto.
    + intros d H1 H2. apply H; auto. rewrite Nat.add_comm in H1. eapply measures_add_inv; eauto.
  - intros H d H1 H2. apply H; auto. now apply measures_add.
  - intros H d H1 H2. apply H; auto. now apply measures_add.
Qed.

(** ** Proposition VII.29 *)

(** "Any prime number is relatively prime to any number which it does not
    measure." *)
Theorem prop_VII_29 : forall p a, prime p -> ~ measures p a -> rel_prime p a.
Proof.
  intros p a [Hp Hpr] Hn d H1 H2. destruct (Hpr d H1) as [E|E]; auto.
  subst. contradiction.
Qed.

(** ** Proposition VII.30 *)

(** "If two numbers, multiplied by one another make some number, and any
    prime number measures the product, then it also measures one of the
    original numbers."  (Euclid's lemma.)  Euclid: if [p] does not measure
    [a], they are relatively prime (VII.29); [a b = p e] gives
    [p : a = b : e] (VII.19), [p, a] are least (VII.21), so [p] measures [b]
    (VII.20).  Whether [p] measures [a] is decided by repeated subtraction
    ([measures_dec]), so no classical logic is used. *)
Theorem prop_VII_30 : forall p a b, prime p -> measures p (times a b) ->
  measures p a \/ measures p b.
Proof.
  intros p a b Hp H. destruct (measures_dec p a) as [Y|N]; [now left|right].
  destruct (Nat.eq_dec a 0) as [->|Ha]; [contradiction (N (measures_0 p))|].
  destruct (Nat.eq_dec b 0) as [->|Hb]; [apply measures_0|].
  apply (rel_prime_measures_product p a b); try lia; auto.
  now apply prop_VII_29.
Qed.

(** ** Proposition VII.31 *)

(** Bounded search: among [2 .. k-1], some number measures [n] or none
    does (decided by [measures_dec]). *)
Lemma divisor_search : forall n k,
  (exists d, 2 <= d /\ d < k /\ measures d n) \/ (forall d, 2 <= d -> d < k -> ~ measures d n).
Proof.
  intros n k. induction k as [|k [IH|IH]].
  - right. intros. lia.
  - left. destruct IH as (d & ? & ? & ?). exists d. repeat split; auto; lia.
  - destruct (measures_dec k n) as [Y|N].
    + destruct (le_lt_dec 2 k) as [L|L].
      * left. exists k. auto.
      * right. intros d H1 H2. apply IH; lia.
    + right. intros d H1 H2. destruct (Nat.eq_dec d k) as [->|E]; auto. apply IH; lia.
Qed.

(** Every number is prime or composite (Defs VII.11, VII.13). *)
Lemma prime_or_composite : forall n, 2 <= n -> prime n \/ composite n.
Proof.
  intros n Hn. destruct (divisor_search n n) as [(d & H1 & H2 & H3)|H].
  - right. exists d. auto.
  - left. split; auto. intros d Hd.
    pose proof (measures_le d n ltac:(lia) Hd). pose proof (measures_pos d n ltac:(lia) Hd).
    destruct (Nat.eq_dec d 1); auto. destruct (Nat.eq_dec d n); auto.
    exfalso. apply (H d); auto; lia.
Qed.

(** "Any composite number is measured by some prime number."
    Euclid: [a] is measured by [b]; if [b] is not prime it is measured by
    [c], and so on; "if it is not found, an infinite sequence of numbers
    will measure [a], each of which is less than the preceding, which is
    impossible in numbers."  This is the well-ordering of numbers, which
    Euclid states but does not prove (Joyce); here it is strong induction on
    [nat] ([lt_wf_ind]). *)
Theorem prop_VII_31 : forall a, composite a -> exists p, prime p /\ measures p a.
Proof.
  intros a. induction a as [a IH] using lt_wf_ind. intros (b & Hb & L & M).
  destruct (prime_or_composite b Hb) as [P|C].
  - exists b. auto.
  - destruct (IH b L C) as (p & Pp & Mp). exists p. split; auto.
    eapply measures_trans; eauto.
Qed.

(** ** Proposition VII.32 *)

(** "Any number either is prime or is measured by some prime number." *)
Theorem prop_VII_32 : forall a, 2 <= a -> prime a \/ exists p, prime p /\ measures p a.
Proof.
  intros a Ha. destruct (prime_or_composite a Ha) as [P|C]; auto.
  right. now apply prop_VII_31.
Qed.

(** Every number has a prime measure (itself, if it is prime). *)
Corollary prime_measure_exists : forall a, 2 <= a -> exists p, prime p /\ measures p a.
Proof.
  intros a Ha. destruct (prop_VII_32 a Ha) as [P|H]; auto.
  exists a. split; auto. apply measures_refl.
Qed.
