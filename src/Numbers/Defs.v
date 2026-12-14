(** * Numbers/Defs.v: Euclid's Book VII definitions

    Euclid's numbers (Book VII, Defs 1-2) are multitudes of units.  We model
    them by [nat]; the unit is [1] and "a number" is a [nat] that is at least
    [2].  Most propositions below are stated for every [n >= 1], i.e. they
    also admit the unit; this is a harmless strengthening (the Euclidean
    statement is the specialisation to numbers [>= 2]).  Where the unit must
    be excluded (prime, composite, ...) the condition [2 <= n] is explicit.

    ** Arithmetic discipline (HANDOFF §4.1, §4.1a; COVERAGE T15-T17)

    Multiplication is Euclid's (Def VII.15), [times m n] = [n] added to itself
    [m] times, by recursion.  It is the same recursion as [mmul] of
    Magnitude.v (equimultiples), specialised to numbers.  It is a constant
    distinct from [Nat.mul], so [lia] sees [times m n] as an opaque atom and
    cannot use commutativity or distributivity of multiplication.

    Before VII.16 (file BookVII_05_16.v), [lia] is used only on additive and
    order goals (Euclid's common notions on multitudes) and for counting (how
    many times something is added, i.e. the first argument of [times]).  No
    [Nat.mul], [ring], [nia], [Nat.gcd], [Nat.divide], [Znumtheory] or
    library prime lemma is used anywhere in src/Numbers before the bridge
    lemma [times_is_mul] (end of BookVII_05_16.v); library gcd/prime lemmas
    are never used at all. *)

From Coq Require Import Arith Lia List.
Import ListNotations.

(** ** Def VII.15: multiplication as repeated addition *)

Fixpoint times (m n : nat) : nat :=
  match m with
  | O => O
  | S k => n + times k n
  end.

(** ** Counting lemmas: facts about the *multitude of repetitions* *)

(** These concern only the first argument of [times], the count of how many
    times a number is laid down.  They are the numerical analogues of the
    equimultiple facts V.1-V.3 and follow from Def VII.15 by counting; no
    property of multiplication of numbers is used. *)

Lemma times_0_l : forall n, times 0 n = 0.
Proof. reflexivity. Qed.

Lemma times_S : forall m n, times (S m) n = n + times m n.
Proof. reflexivity. Qed.

Lemma times_1_l : forall n, times 1 n = n.
Proof. intros; simpl; lia. Qed.

(** Laying nothing down [m] times gives nothing. *)
Lemma times_0_r : forall m, times m 0 = 0.
Proof. induction m; simpl; auto. Qed.

(** Def VII.2: a number is the multitude of its units: [m] units make [m]. *)
Lemma times_1_r : forall m, times m 1 = m.
Proof. induction m; simpl; lia. Qed.

(** [m + k] copies of [n] are [m] copies together with [k] copies. *)
Lemma times_add_l : forall m k n, times (m + k) n = times m n + times k n.
Proof. induction m; intros; simpl; [lia|]. rewrite IHm. lia. Qed.

(** Taking away [k] copies from [m] copies leaves [m - k] copies. *)
Lemma times_sub_l : forall m k n, k <= m -> times (m - k) n = times m n - times k n.
Proof.
  intros m k n H. replace m with ((m - k) + k) at 2 by lia.
  rewrite times_add_l. lia.
Qed.

(** Repeating a positive number more often gives more. *)
Lemma times_lt_l : forall m k n, 1 <= n -> m < k -> times m n < times k n.
Proof.
  intros m k n Hn H. replace k with (m + (k - m)) by lia.
  rewrite times_add_l. destruct (k - m) eqn:E; [lia|]. simpl. lia.
Qed.

Lemma times_le_l : forall m k n, m <= k -> times m n <= times k n.
Proof.
  intros m k n H. replace k with (m + (k - m)) by lia.
  rewrite times_add_l. lia.
Qed.

Lemma times_cancel_l : forall m k n, 1 <= n -> times m n = times k n -> m = k.
Proof.
  intros m k n Hn H. destruct (lt_eq_lt_dec m k) as [[L|E]|L]; auto.
  - pose proof (times_lt_l _ _ _ Hn L). lia.
  - pose proof (times_lt_l _ _ _ Hn L). lia.
Qed.

Lemma times_lt_l_inv : forall m k n, times m n < times k n -> m < k.
Proof.
  intros m k n H. destruct (le_lt_dec k m) as [L|L]; auto.
  pose proof (times_le_l _ _ n L). lia.
Qed.

(** Repeating a greater number the same (positive) number of times gives
    more: additive, by pairing the copies one by one. *)
Lemma times_lt_r : forall m a b, 1 <= m -> a < b -> times m a < times m b.
Proof.
  induction m; intros a b Hm H; [lia|]. simpl.
  destruct m; simpl; [lia|]. specialize (IHm a b ltac:(lia) H). simpl in IHm. lia.
Qed.

Lemma times_le_r : forall m a b, a <= b -> times m a <= times m b.
Proof. induction m; intros; simpl; [lia|]. specialize (IHm a b H). lia. Qed.

Lemma times_cancel_r : forall m a b, 1 <= m -> times m a = times m b -> a = b.
Proof.
  intros m a b Hm H. destruct (lt_eq_lt_dec a b) as [[L|E]|L]; auto.
  - pose proof (times_lt_r _ _ _ Hm L). lia.
  - pose proof (times_lt_r _ _ _ Hm L). lia.
Qed.

Lemma times_lt_r_inv : forall m a b, times m a < times m b -> a < b.
Proof.
  intros m a b H. destruct (le_lt_dec b a) as [L|L]; auto.
  pose proof (times_le_r m _ _ L). lia.
Qed.

Lemma times_pos : forall m n, 1 <= m -> 1 <= n -> 1 <= times m n.
Proof. intros [|m] n Hm Hn; simpl; lia. Qed.

Lemma times_pos_inv_l : forall m n, 1 <= times m n -> 1 <= m.
Proof. intros [|m] n H; simpl in *; lia. Qed.

Lemma times_pos_inv_r : forall m n, 1 <= times m n -> 1 <= n.
Proof. intros m [|n] H; [rewrite times_0_r in H|]; lia. Qed.

(** A number laid down at least once is at least itself. *)
Lemma times_ge_r : forall m n, 1 <= m -> n <= times m n.
Proof. intros [|m] n H; simpl; lia. Qed.

(** "A multiple of a multiple": [m] copies of ([k] copies of [n]) are
    ([m] copies of [k]) copies of [n].  Counting only: a regrouping of the
    copies of [n].  (Numerical analogue of V.3; Euclid uses it tacitly.) *)
Lemma times_times_count : forall m k n, times m (times k n) = times (times m k) n.
Proof.
  induction m; intros; simpl; auto.
  rewrite times_add_l, IHm. reflexivity.
Qed.

(** ** Def VII.3-5: measure, part, parts, multiple *)

(** [measures a b]: [a] measures [b], i.e. [b] is [a] laid down some number
    of times ("[b] is measured by [a] according to [k]"). *)
Definition measures (a b : nat) : Prop := exists k, b = times k a.

(** Def VII.3: [a] is a part of [b], the less of the greater, when it
    measures the greater. *)
Definition part (a b : nat) : Prop := a < b /\ measures a b.

(** Def VII.4: but parts when it does not measure it. *)
Definition parts (a b : nat) : Prop := a < b /\ ~ measures a b.

(** Def VII.5: the greater is a multiple of the less when it is measured by
    the less. *)
Definition multiple (b a : nat) : Prop := a < b /\ measures a b.

(** Decidability of "measures": by repeated subtraction of [a] from [b]
    (no division is used).  Needed to split on "measures or not" without
    classical logic. *)
Lemma measures_0 : forall a, measures a 0.
Proof. intros a. exists 0. reflexivity. Qed.

Lemma measures_refl : forall a, measures a a.
Proof. intros a. exists 1. simpl. lia. Qed.

Lemma measures_1 : forall a, measures 1 a.
Proof. intros a. exists a. now rewrite times_1_r. Qed.

Lemma measures_add : forall d a b, measures d a -> measures d b -> measures d (a + b).
Proof.
  intros d a b [k Hk] [j Hj]. exists (k + j). rewrite times_add_l. lia.
Qed.

(** If [d] measures [a] and [b] with [a <= b], it measures the remainder
    [b - a] ("the less being subtracted from the greater"). *)
Lemma measures_sub : forall d a b, measures d a -> measures d b -> measures d (b - a).
Proof.
  intros d a b [k Hk] [j Hj]. subst.
  destruct (le_lt_dec k j) as [L|L].
  - exists (j - k). now rewrite times_sub_l.
  - exists 0. simpl. pose proof (times_le_l j k d ltac:(lia)). lia.
Qed.

Lemma measures_add_inv : forall d a b, measures d a -> measures d (a + b) -> measures d b.
Proof.
  intros d a b Ha Hab. replace b with ((a + b) - a) by lia. now apply measures_sub.
Qed.

Lemma measures_trans : forall a b c, measures a b -> measures b c -> measures a c.
Proof.
  intros a b c [k Hk] [j Hj]. subst. exists (times j k).
  apply times_times_count.
Qed.

Lemma measures_le : forall a b, 1 <= b -> measures a b -> a <= b.
Proof.
  intros a b Hb [k Hk]. subst. apply times_ge_r. eapply times_pos_inv_l; eauto.
Qed.

Lemma measures_pos : forall a b, 1 <= b -> measures a b -> 1 <= a.
Proof. intros a b Hb [k Hk]. subst. eapply times_pos_inv_r; eauto. Qed.

Lemma measures_antisym : forall a b, 1 <= a -> 1 <= b -> measures a b -> measures b a -> a = b.
Proof.
  intros a b Ha Hb Hab Hba.
  pose proof (measures_le a b Hb Hab). pose proof (measures_le b a Ha Hba). lia.
Qed.

Lemma measures_dec : forall a b, {measures a b} + {~ measures a b}.
Proof.
  intros a b. destruct a as [|a'].
  - destruct b as [|b'].
    + left. apply measures_0.
    + right. intros [k Hk]. rewrite times_0_r in Hk. lia.
  - remember (S a') as a.
    induction b as [b IH] using lt_wf_rec.
    destruct b as [|b']; [left; apply measures_0|].
    destruct (le_lt_dec a (S b')) as [L|L].
    + destruct (IH (S b' - a) ltac:(lia)) as [Y|N].
      * left. replace (S b') with (a + (S b' - a)) by lia.
        apply measures_add; [apply measures_refl|exact Y].
      * right. intros M. apply N. apply measures_sub; [apply measures_refl|exact M].
    + right. intros M. apply measures_le in M; lia.
Defined.

(** ** Def VII.6-10: even and odd *)

(** Def VII.6: divisible into two equal parts. *)
Definition even (n : nat) : Prop := exists h, n = h + h.

(** Def VII.7, first form: not divisible into two equal parts. *)
Definition odd (n : nat) : Prop := ~ even n.

(** Def VII.7, second form: differs by a unit from an even number.  The two
    forms are shown equivalent in [odd_iff_odd'] (a theorem, not assumed). *)
Definition odd' (n : nat) : Prop := exists h, n = h + h + 1.

Lemma odd_iff_odd' : forall n, odd n <-> odd' n.
Proof.
  intros n. unfold odd, odd', even. split.
  - intros H. induction n as [n IH] using lt_wf_ind.
    destruct n as [|[|n]].
    + exfalso. apply H. exists 0. lia.
    + exists 0. lia.
    + destruct (IH n ltac:(lia)) as [h Hh].
      * intros [h Hh]. apply H. exists (S h). lia.
      * exists (S h). lia.
  - intros [h Hh] [g Hg]. lia.
Qed.

(** Defs VII.8-10: measured by an even/odd number according to an even/odd
    number.  Both the measure and the multitude "according to" which it
    measures are numbers, so at least [2]: the unit is odd in the sense of
    Def VII.7 but is not a number, and must not count (otherwise every even
    [n] would be "even-times-odd" as [1] times [n], and IX.32-33 would
    fail). *)
Definition even_times_even (n : nat) : Prop :=
  exists a b, even a /\ even b /\ 1 <= a /\ 1 <= b /\ n = times b a.
Definition even_times_odd (n : nat) : Prop :=
  exists a b, even a /\ odd b /\ 1 <= a /\ 2 <= b /\ n = times b a.
Definition odd_times_odd (n : nat) : Prop :=
  exists a b, odd a /\ odd b /\ 2 <= a /\ 2 <= b /\ n = times b a.

(** ** Def VII.11-14: prime, relatively prime, composite *)

(** Def VII.11: measured by a unit alone (no number other than itself
    measures it). *)
Definition prime (p : nat) : Prop :=
  2 <= p /\ forall d, measures d p -> d = 1 \/ d = p.

(** Def VII.12: the unit is their only common measure. *)
Definition rel_prime (a b : nat) : Prop :=
  forall d, measures d a -> measures d b -> d = 1.

(** Def VII.13: measured by some number (other than itself). *)
Definition composite (n : nat) : Prop :=
  exists d, 2 <= d /\ d < n /\ measures d n.

(** Def VII.14: some number is a common measure. *)
Definition rel_composite (a b : nat) : Prop :=
  exists d, 2 <= d /\ measures d a /\ measures d b.

(** ** Def VII.16-19: plane, solid, square, cube *)

Definition plane (n : nat) : Prop := exists a b, 2 <= a /\ 2 <= b /\ n = times a b.
Definition solid (n : nat) : Prop :=
  exists a b c, 2 <= a /\ 2 <= b /\ 2 <= c /\ n = times c (times a b).
Definition square (n : nat) : Prop := exists a, 2 <= a /\ n = times a a.
Definition cube (n : nat) : Prop := exists a, 2 <= a /\ n = times a (times a a).

(** ** Def VII.20: proportional numbers *)

(** "Numbers are proportional when the first is the same multiple, or the
    same part, or the same parts, of the second that the third is of the
    fourth."

    - same multiple: [a = k b] and [c = k d];
    - same part:     [b = k a] and [d = k c];
    - same parts:    [a] is [m] of the [n]-th parts of [b], and [c] is [m]
      of the [n]-th parts of [d]: [b = n x, a = m x, d = n y, c = m y].

    Faithfulness note (gap repaired).  Read with Def VII.4 ("parts" = the
    less of the greater, not measuring it) the definition leaves out pairs
    such as 5 : 3, where the first is greater but not a multiple; yet Euclid
    needs them (alternating 5 : 10 = 3 : 6 in VII.13 gives 5 : 3 = 10 : 6).
    We therefore read "the same parts" without the restriction [m < n]:
    5 is five of the thirds of 3.  The three clauses are kept as Euclid
    states them; [proportional_iff_same_parts] shows the first two are the
    special cases [n = 1] and [m = 1] of the third.

    It is *not* defined as [a d = b c]: that is VII.19 (trap T16). *)

Definition same_multiple (a b c d : nat) : Prop :=
  exists k, a = times k b /\ c = times k d.

Definition same_part (a b c d : nat) : Prop :=
  exists k, b = times k a /\ d = times k c.

Definition same_parts (a b c d : nat) : Prop :=
  exists m n x y, 1 <= m /\ 1 <= n /\ 1 <= x /\ 1 <= y /\
    a = times m x /\ b = times n x /\ c = times m y /\ d = times n y.

Definition proportional (a b c d : nat) : Prop :=
  1 <= a /\ 1 <= b /\ 1 <= c /\ 1 <= d /\
  (same_multiple a b c d \/ same_part a b c d \/ same_parts a b c d).

Lemma same_parts_pos : forall a b c d, same_parts a b c d ->
  1 <= a /\ 1 <= b /\ 1 <= c /\ 1 <= d.
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & -> & -> & -> & ->).
  repeat split; apply times_pos; auto.
Qed.

Lemma proportional_iff_same_parts : forall a b c d,
  proportional a b c d <-> same_parts a b c d.
Proof.
  intros a b c d. split.
  - intros (Ha & Hb & Hc & Hd & [(k & -> & ->)|[(k & -> & ->)|H]]); auto.
    + exists k, 1, b, d. pose proof (times_pos_inv_l _ _ Ha).
      repeat split; auto; now rewrite times_1_l.
    + exists 1, k, a, c. pose proof (times_pos_inv_l _ _ Hb).
      repeat split; auto; now rewrite times_1_l.
  - intros H. pose proof (same_parts_pos _ _ _ _ H) as (? & ? & ? & ?).
    repeat split; auto.
Qed.

(** Def VII.21: similar plane numbers have their sides proportional. *)
Definition similar_plane (n n' : nat) : Prop :=
  exists a b a' b', 2 <= a /\ 2 <= b /\ 2 <= a' /\ 2 <= b' /\
    n = times a b /\ n' = times a' b' /\ proportional a b a' b'.

Definition similar_solid (n n' : nat) : Prop :=
  exists a b c a' b' c', 2 <= a /\ 2 <= b /\ 2 <= c /\ 2 <= a' /\ 2 <= b' /\ 2 <= c' /\
    n = times c (times a b) /\ n' = times c' (times a' b') /\
    proportional a b a' b' /\ proportional b c b' c'.

(** ** Def VII.22: perfect numbers *)

(** "A perfect number is that which is equal to the sum of its own parts."
    Its parts are the numbers (and the unit) less than it that measure it;
    each is counted once.  The list of them is not computed by a function;
    a perfect number is one for which some duplicate-free list of exactly
    its parts sums to it. *)
Fixpoint sum (l : list nat) : nat :=
  match l with [] => 0 | x :: t => x + sum t end.

Definition perfect (n : nat) : Prop :=
  2 <= n /\ exists l, NoDup l /\ (forall d, In d l <-> (1 <= d /\ d < n /\ measures d n)) /\
    sum l = n.
