(** * Numbers/BookIX.v: Book IX highlights -- IX.13 (for the double
    sequence), IX.20 (infinitely many primes), IX.35 (for the double
    sequence), IX.36 (perfect numbers)

    Library arithmetic ([*], [^], [lia], [nia]) is allowed by the bridge
    [times_is_mul] (BookVII_05_16.v).  [2 ^ i] is Euclid's "numbers
    beginning from a unit in double proportion" (1, 2, 4, ...): each is the
    double of the one before, i.e. repeated multiplication, available after
    the bridge.  No library prime, gcd or divisibility lemma is used: the
    prime facts come from VII.29-32 proved in this development. *)

From Coq Require Import Arith Lia List.
Import ListNotations.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32.

Lemma measures_mul : forall a b, measures a b <-> exists k, b = k * a.
Proof.
  intros a b. unfold measures. split; intros [k Hk]; exists k; to_mul; auto.
Qed.

(** ** Proposition IX.20 *)

(** The product of a list of numbers ("the number produced" from them). *)
Fixpoint product (l : list nat) : nat :=
  match l with [] => 1 | x :: t => times x (product t) end.

Lemma product_measured : forall l p, In p l -> measures p (product l).
Proof.
  induction l as [|x t IH]; intros p H; [destruct H|]. simpl in H.
  destruct H as [->|H].
  - exists (product t). simpl. apply prop_VII_16.
  - eapply measures_trans; [now apply IH|]. exists x. reflexivity.
Qed.

Lemma product_pos : forall l, (forall p, In p l -> 1 <= p) -> 1 <= product l.
Proof.
  induction l as [|x t IH]; intros H; simpl; [lia|].
  apply times_pos; [apply H; now left|apply IH; intros; apply H; now right].
Qed.

(** "Prime numbers are more than any assigned multitude of prime numbers."
    Euclid takes three primes [A, B, C], the least number [DE] measured by
    them (VII.36), and [DE] plus a unit; this is prime or measured by a
    prime [G] (VII.31-32), and [G] is none of [A, B, C], for otherwise it
    would measure the unit.  Joyce notes the proof is given for three
    primes; here the assigned multitude is any finite list, and instead of
    the least common multiple we take the product of the list, which is
    also measured by each (the argument only uses that). *)
Theorem prop_IX_20 : forall l, (forall p, In p l -> prime p) ->
  exists q, prime q /\ ~ In q l.
Proof.
  intros l Hl.
  assert (Hpos : 1 <= product l)
    by (apply product_pos; intros p Hp; destruct (Hl p Hp); lia).
  destruct (prime_measure_exists (product l + 1) ltac:(lia)) as (q & Hq & Mq).
  exists q. split; auto. intros Hin.
  pose proof (measures_add_inv q _ 1 (product_measured l q Hin) Mq) as M1.
  destruct Hq as [Hq _]. apply measures_le in M1; lia.
Qed.

(** ** Powers of two: IX.13 for the double sequence *)

Lemma pow2_pos : forall i, 1 <= 2 ^ i.
Proof. intros i. pose proof (Nat.pow_nonzero 2 i ltac:(lia)). lia. Qed.

Lemma pow2_inj : forall i j, 2 ^ i = 2 ^ j -> i = j.
Proof.
  intros i j E. destruct (lt_eq_lt_dec i j) as [[L|L]|L]; auto;
    pose proof (Nat.pow_lt_mono_r 2 _ _ ltac:(lia) L); lia.
Qed.

Lemma prime_2 : prime 2.
Proof.
  split; auto. intros d Hd.
  pose proof (measures_le d 2 ltac:(lia) Hd). pose proof (measures_pos d 2 ltac:(lia) Hd). lia.
Qed.

(** IX.13 (case of the double sequence 1, 2, 4, ..., whose term after the
    unit, 2, is prime): "the greatest is measured by no other number except
    those which have a place among the proportional numbers."  Euclid argues
    via IX.11-12 and VII.30; here by induction with VII.29-30. *)
Theorem prop_IX_13_double : forall m d, measures d (2 ^ m) -> exists i, i <= m /\ d = 2 ^ i.
Proof.
  induction m as [|m IH]; intros d Hd.
  - simpl in Hd. exists 0. pose proof (measures_le d 1 ltac:(lia) Hd).
    pose proof (measures_pos d 1 ltac:(lia) Hd). simpl. lia.
  - pose proof (pow2_pos m) as Pm.
    destruct (measures_dec 2 d) as [[t Ht]|N].
    + (* 2 measures d: d = 2 t, and t measures 2^m *)
      apply measures_mul in Hd as [k Hk]. to_mul. simpl in Hk.
      assert (Mt : measures t (2 ^ m)) by (apply measures_mul; exists k; nia).
      destruct (IH t Mt) as (i & Hi & ->). exists (S i). split; [lia|]. simpl. lia.
    + (* otherwise d is prime to 2 (VII.29) and measures 2^m (VII.30 pattern) *)
      assert (R : rel_prime d 2) by (apply rel_prime_sym, prop_VII_29; auto using prime_2).
      assert (Hd' : measures d (times 2 (2 ^ m))) by (rewrite times_is_mul; exact Hd).
      pose proof (rel_prime_measures_product d 2 (2 ^ m) ltac:(lia) Pm R Hd') as M.
      destruct (IH d M) as (i & Hi & ->). exists i. split; auto.
Qed.

(** ** IX.35 for the double sequence *)

(** The sum of the numbers 1, 2, ..., 2^(k-1). *)
Definition double_sum (k : nat) : nat := sum (map (fun i => 2 ^ i) (seq 0 k)).

Lemma sum_app : forall l1 l2, sum (l1 ++ l2) = sum l1 + sum l2.
Proof. induction l1; intros; simpl; [|rewrite IHl1]; lia. Qed.

Lemma sum_map_scale : forall (s : nat) (f : nat -> nat) (l : list nat), sum (map (fun i => s * f i) l) = s * sum (map f l).
Proof. induction l; simpl; [lia|]. rewrite IHl. lia. Qed.

(** IX.35 for the double sequence: the excess of the next term over the
    first (2^k - 1) is to the sum as the excess of the second over the
    first (1) is to the first (1); i.e. the sum is 2^k - 1. *)
Lemma double_sum_succ : forall k, double_sum k + 1 = 2 ^ k.
Proof.
  induction k; [reflexivity|]. unfold double_sum in *.
  rewrite seq_S, map_app, sum_app. simpl. lia.
Qed.

(** ** Proposition IX.36 *)

(** "If as many numbers as we please beginning from a unit are set out
    continuously in double proportion until the sum of all becomes prime,
    and if the sum multiplied into the last makes some number, then the
    product is perfect."  With [k] terms 1, ..., 2^(k-1), sum [s]: if [s]
    is prime then [s] times 2^(k-1) is perfect.

    Euclid's two parts: the numbers 1, ..., 2^(k-1) and s, 2s, ...,
    2^(k-2) s measure the product and sum to it (IX.35); and nothing else
    measures it (IX.13 with VII.30).  Both are proved below; the second is
    the step Joyce singles out. *)
Theorem prop_IX_36 : forall k, prime (double_sum k) ->
  perfect (times (double_sum k) (2 ^ (k - 1))).
Proof.
  intros k Hs. destruct k as [|m]; [destruct Hs as [H _]; cbn in H; lia|].
  assert (Hm : 1 <= m) by (destruct m; [destruct Hs as [H _]; cbn in H; lia|lia]).
  replace (S m - 1) with m by lia.
  pose proof (double_sum_succ (S m)) as Es.
  remember (double_sum (S m)) as s eqn:Hsdef.
  pose proof Hs as [Hs2 _].
  rewrite Nat.pow_succ_r' in Es. (* s + 1 = 2 * 2^m *)
  pose proof (pow2_pos m) as Pm.
  set (l1 := map (fun i => 2 ^ i) (seq 0 (S m))).
  set (l2 := map (fun i => s * 2 ^ i) (seq 0 m)).
  rewrite times_is_mul.
  split; [nia|]. exists (l1 ++ l2). split; [|split].
  - (* no number is counted twice *)
    apply NoDup_app.
    + apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
      intros x y _ _ E. now apply pow2_inj.
    + apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
      intros x y _ _ E. apply Nat.mul_cancel_l in E; [now apply pow2_inj|lia].
    + intros d H1 H2. apply in_map_iff in H1 as (i & <- & Hi).
      apply in_map_iff in H2 as (j & E & Hj). apply in_seq in Hi, Hj.
      destruct (le_lt_dec i j) as [L|L].
      * pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) L). pose proof (pow2_pos j). nia.
      * (* 2^i = s 2^j with j < i would make the odd number s even *)
        replace i with (j + S (i - j - 1)) in E by lia.
        rewrite Nat.pow_add_r, Nat.pow_succ_r' in E.
        pose proof (pow2_pos j).
        assert (E' : s = 2 * 2 ^ (i - j - 1)) by (apply (Nat.mul_cancel_r _ _ (2 ^ j)); lia).
        lia.
  - (* exactly the parts of the product *)
    intros d. rewrite in_app_iff. split.
    + intros [H|H]; apply in_map_iff in H as (i & <- & Hi); apply in_seq in Hi.
      * pose proof (pow2_pos i).
        pose proof (Nat.pow_le_mono_r 2 i m ltac:(lia) ltac:(lia)).
        split; [lia|split; [nia|]]. apply measures_mul. exists (s * 2 ^ (m - i)).
        replace m with (i + (m - i)) at 1 by lia. rewrite Nat.pow_add_r. ring.
      * pose proof (pow2_pos i).
        pose proof (Nat.pow_lt_mono_r 2 i m ltac:(lia) ltac:(lia)).
        split; [nia|split; [nia|]]. apply measures_mul. exists (2 ^ (m - i)).
        replace m with (i + (m - i)) at 1 by lia. rewrite Nat.pow_add_r. ring.
    + intros (Hd & Lt & Md). destruct (measures_dec s d) as [[t Ht]|N].
      * (* s measures d: d = t s with t measuring 2^m *)
        right. rewrite times_is_mul in Ht.
        apply measures_mul in Md as [q Hq].
        assert (Mt : measures t (2 ^ m)).
        { apply measures_mul. exists q. apply (Nat.mul_cancel_l _ _ s); [lia|]. to_mul. nia. }
        destruct (prop_IX_13_double m t Mt) as (i & Hi & ->).
        assert (i <> m) by (intro; subst; lia).
        apply in_map_iff. exists i. split; [lia|]. apply in_seq. lia.
      * (* otherwise d is prime to s (VII.29) and measures 2^m *)
        left. assert (R : rel_prime d s) by (apply rel_prime_sym, prop_VII_29; auto).
        assert (Md' : measures d (times s (2 ^ m))) by (rewrite times_is_mul; exact Md).
        pose proof (rel_prime_measures_product d s (2 ^ m) ltac:(lia) Pm R Md') as M.
        destruct (prop_IX_13_double m d M) as (i & Hi & ->).
        apply in_map_iff. exists i. split; auto. apply in_seq. lia.
  - (* the parts sum to the product (IX.35) *)
    rewrite sum_app. unfold l1, l2. rewrite sum_map_scale.
    change (sum (map (fun i => 2 ^ i) (seq 0 (S m)))) with (double_sum (S m)).
    change (sum (map (fun i => 2 ^ i) (seq 0 m))) with (double_sum m).
    pose proof (double_sum_succ m) as D. rewrite <- Hsdef, <- D.
    change (sum (map (Nat.pow 2) (seq 0 m))) with (double_sum m). ring.
Qed.

(** Example: 6 = (1 + 2) 2 and 28 = (1 + 2 + 4) 4 are perfect, given that
    3 and 7 are prime. *)
Example prime_3 : prime 3.
Proof.
  split; [lia|]. intros d Hd.
  pose proof (measures_le d 3 ltac:(lia) Hd). destruct Hd as [k Hk]. to_mul.
  destruct d as [|[|[|[|d]]]]; lia.
Qed.

Example prime_7 : prime 7.
Proof.
  split; [lia|]. intros d Hd.
  pose proof (measures_le d 7 ltac:(lia) Hd). destruct Hd as [k Hk]. to_mul.
  destruct d as [|[|[|[|[|[|[|[|d]]]]]]]]; lia.
Qed.

Example perfect_6 : perfect 6.
Proof. exact (prop_IX_36 2 prime_3). Qed.

Example perfect_28 : perfect 28.
Proof. exact (prop_IX_36 3 prime_7). Qed.
