(** * Numbers/BookVII_33_39.v: least numbers in a ratio, least common
    multiples, parts, VII.33-39

    Library arithmetic is allowed (bridge [times_is_mul], BookVII_05_16.v);
    no library gcd, lcm, divisibility or prime lemma is used. *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32.

(** ** Proposition VII.33 *)

(** "Given as many numbers as we please, to find the least of those which
    have the same ratio with them."  Euclid: divide each by their greatest
    common measure [g] (VII.2-3).  For two numbers (Euclid's proof treats
    the two-number case first and the three-number case the same way).
    Euclid shows leastness by contradiction via VII.20 and VII.16; here the
    quotients are shown relatively prime and VII.21 applies. *)
Theorem prop_VII_33 : forall a b, 1 <= a -> 1 <= b ->
  exists c d g, gcm a b g /\ a = times c g /\ b = times d g /\
    proportional c d a b /\ least_in_ratio c d.
Proof.
  intros a b Ha Hb. destruct (gcm_exists a b Ha Hb) as [g G].
  pose proof G as ([c Hc] & [d Hd] & Hg).
  assert (Hg1 : 1 <= g) by (apply (times_pos_inv_r c); lia).
  assert (Hc1 : 1 <= c) by (apply (times_pos_inv_l c g); lia).
  assert (Hd1 : 1 <= d) by (apply (times_pos_inv_l d g); lia).
  assert (P : proportional c d a b).
  { rewrite Hc, Hd, (prop_VII_16 c g), (prop_VII_16 d g). now apply prop_VII_17. }
  assert (R : rel_prime c d).
  { intros e [i Hi] [j Hj].
    assert (M : measures (times e g) g).
    { apply Hg.
      - exists i. rewrite Hc, Hi. to_mul. ring.
      - exists j. rewrite Hd, Hj. to_mul. ring. }
    apply measures_le in M; auto. assert (1 <= e) by (apply (times_pos_inv_r i); lia).
    to_mul. nia. }
  exists c, d, g. split; [exact G|]. split; [exact Hc|]. split; [exact Hd|].
  split; [exact P|]. now apply prop_VII_21.
Qed.

Corollary least_in_ratio_exists : forall a b, 1 <= a -> 1 <= b ->
  exists c d, proportional c d a b /\ least_in_ratio c d.
Proof.
  intros a b Ha Hb. destruct (prop_VII_33 a b Ha Hb) as (c & d & g & _ & _ & _ & H1 & H2). eauto.
Qed.

(** ** Least common multiples *)

Definition least_common_multiple (a b l : nat) : Prop :=
  1 <= l /\ measures a l /\ measures b l /\
  forall e, 1 <= e -> measures a e -> measures b e -> l <= e.

(** Division with remainder, by repeated subtraction of [l] (used by
    Euclid in VII.35 as "[l] measuring [e] leaves [r] less than itself"). *)
Lemma subtract_repeatedly : forall e l, 1 <= l -> exists q r, e = times q l + r /\ r < l.
Proof.
  intros e l Hl. induction e as [e IH] using lt_wf_ind.
  destruct (le_lt_dec l e) as [L|L].
  - destruct (IH (e - l) ltac:(lia)) as (q & r & E & R).
    exists (S q), r. simpl. lia.
  - exists 0, e. simpl. lia.
Qed.

(** ** Proposition VII.34 *)

(** "Given two numbers, to find the least number which they measure."
    Euclid: if [a, b] are relatively prime, their product; otherwise take
    [c, d] least in the ratio [a : b] (VII.33) and [l = a d = b c]
    (VII.19).  Both cases are the second construction (relatively prime
    numbers are least in their ratio, VII.21). *)
Theorem prop_VII_34 : forall a b, 1 <= a -> 1 <= b ->
  exists l, least_common_multiple a b l.
Proof.
  intros a b Ha Hb. destruct (least_in_ratio_exists a b Ha Hb) as (c & d & P & Lst).
  pose proof Lst as (Hc & Hd & _).
  assert (X : times c b = times d a) by (apply prop_VII_19; auto).
  exists (times a d). split; [apply times_pos; auto|split; [|split]].
  - exists d. exact (prop_VII_16 a d).
  - exists c. rewrite (prop_VII_16 a d), <- X. reflexivity.
  - intros e He [p Hp] [q Hq].
    (* a p = b q, so a : b = q : p (VII.19), hence c : d = q : p *)
    assert (Hp1 : 1 <= p) by (apply (times_pos_inv_l p a); lia).
    assert (Hq1 : 1 <= q) by (apply (times_pos_inv_l q b); lia).
    assert (P2 : proportional a b q p).
    { apply prop_VII_19; auto. rewrite (prop_VII_16 a p), (prop_VII_16 b q). lia. }
    destruct (prop_VII_20 c d q p Lst (proportional_sym _ _ _ _ (proportional_trans _ _ _ _ _ _ P P2)))
      as (k & Ek & Ek').
    assert (1 <= k) by (apply (times_pos_inv_l k d); lia).
    subst. to_mul. nia.
Qed.

(** ** Proposition VII.35 *)

(** "If two numbers measure any number, then the least number measured by
    them also measures the same."  Euclid: if [l] does not measure [e], it
    leaves a remainder [r < l]; [a, b] measure [e] and [q l], hence [r]; so
    [r] is a smaller number measured by both, which is impossible.  (When no
    remainder is left, [l] measures [e].) *)
Theorem prop_VII_35 : forall a b l e, least_common_multiple a b l ->
  measures a e -> measures b e -> measures l e.
Proof.
  intros a b l e (Hl & Hal & Hbl & Hleast) Hae Hbe.
  destruct (subtract_repeatedly e l Hl) as (q & r & E & R).
  assert (Mq : forall x, measures x l -> measures x (times q l)).
  { intros x Hx. eapply measures_trans; [exact Hx|]. exists q. reflexivity. }
  destruct r as [|r].
  - exists q. lia.
  - exfalso.
    assert (Ha : measures a (S r)).
    { replace (S r) with (e - times q l) by lia. exact (measures_sub _ _ _ (Mq a Hal) Hae). }
    assert (Hb : measures b (S r)).
    { replace (S r) with (e - times q l) by lia. exact (measures_sub _ _ _ (Mq b Hbl) Hbe). }
    specialize (Hleast (S r) ltac:(lia) Ha Hb). lia.
Qed.

(** ** Proposition VII.36 *)

(** "Given three numbers, to find the least number which they measure."
    Euclid: [l] least measured by [a, b] (VII.34); then the least measured
    by [l] and [c]; any number measured by [a, b, c] is measured by [l]
    (VII.35), hence by the second. *)
Theorem prop_VII_36 : forall a b c, 1 <= a -> 1 <= b -> 1 <= c ->
  exists m, 1 <= m /\ measures a m /\ measures b m /\ measures c m /\
    forall e, 1 <= e -> measures a e -> measures b e -> measures c e -> m <= e.
Proof.
  intros a b c Ha Hb Hc.
  destruct (prop_VII_34 a b Ha Hb) as [l Ll]. pose proof Ll as (Hl & Hal & Hbl & _).
  destruct (prop_VII_34 l c Hl Hc) as [m Lm]. pose proof Lm as (Hm & Hlm & Hcm & Hleast).
  exists m. repeat split; auto.
  - eapply measures_trans; eauto.
  - eapply measures_trans; eauto.
  - intros e He Hae Hbe Hce. apply Hleast; auto. eapply prop_VII_35; eauto.
Qed.

(** ** Propositions VII.37-39: parts called by the same name *)

(** [a] has a part called by the same name as [n] (an "[n]-th part"):
    [a] is some number [c] laid down [n] times. *)
Definition has_part_named (a n : nat) : Prop := exists c, a = times n c.

(** VII.37: "If a number is measured by any number, then the number
    measured has a part called by the same name as the measuring number."
    Euclid: [b] measures [a] according to [c]; the unit measures [b] as
    many times as [c] measures [a] (VII.15), i.e. [a = b c]. *)
Theorem prop_VII_37 : forall a b, measures b a -> has_part_named a b.
Proof.
  intros a b [c Hc]. exists c. rewrite Hc. apply prop_VII_16.
Qed.

(** VII.38: "If a number has any part whatever, then it is measured by a
    number called by the same name as the part."  (By VII.15.) *)
Theorem prop_VII_38 : forall a n, has_part_named a n -> measures n a.
Proof.
  intros a n [c Hc]. exists c. rewrite Hc. apply prop_VII_16.
Qed.

(** VII.39: "To find the number which is the least that has given parts."
    Euclid: the least number measured by the names of the parts (VII.36),
    by VII.37-38.  For three parts, as in Euclid. *)
Theorem prop_VII_39 : forall b c d, 1 <= b -> 1 <= c -> 1 <= d ->
  exists a, 1 <= a /\ has_part_named a b /\ has_part_named a c /\ has_part_named a d /\
    forall e, 1 <= e -> has_part_named e b -> has_part_named e c -> has_part_named e d -> a <= e.
Proof.
  intros b c d Hb Hc Hd.
  destruct (prop_VII_36 b c d Hb Hc Hd) as (a & Ha & H1 & H2 & H3 & H).
  exists a. repeat split; auto using prop_VII_37.
  intros e He E1 E2 E3. apply H; auto using prop_VII_38.
Qed.
