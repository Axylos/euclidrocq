(** * Numbers/BookIX_21_35.v: even and odd, IX.21-34; IX.35 (sum of a
    continued proportion) in general

    Even and odd are Defs VII.6-7 ([even], [odd], with the second form
    [odd'] shown equivalent in Defs.v).  "As many numbers as we please" are
    a list; their sum is [sum] (Defs.v).  Library arithmetic is allowed
    (bridge [times_is_mul], BookVII_05_16.v); no library parity, gcd or
    divisibility lemma is used.

    Faithfulness notes.
    - Defs VII.9-10 count only numbers: in "measured by an even number
      according to an odd number" the odd multitude is a number, not the
      unit (Defs.v).  IX.32 is stated, as Euclid proves it, for the numbers
      doubled from the dyad other than the dyad itself (4, 8, 16, ...); and
      IX.33 for numbers whose half is an odd *number* (not the unit), since
      2 = 2 x 1 is neither even-times-even nor even-times-odd.
    - IX.32 uses IX.13 for the double sequence ([prop_IX_13_double],
      BookIX.v), as Euclid does.
    - IX.34: Euclid halves repeatedly until an odd number is reached; the
      descent stops by the well-ordering of numbers ([lt_wf_ind]).
    - IX.35 is proved in general here (BookIX.v has the double sequence):
      separando for each pair (VII.19), then VII.12 ("as one antecedent is
      to one consequent, so are all the antecedents to all the
      consequents") step by step. *)

From Coq Require Import Arith Lia List.
Import ListNotations.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32 Numbers.BookVII_33_39
  Numbers.BookVIII_01_13 Numbers.BookIX.

Lemma odd_intro : forall n h, n = h + h + 1 -> odd n.
Proof. intros n h E. apply odd_iff_odd'. now exists h. Qed.

Lemma odd_elim : forall n, odd n -> exists h, n = h + h + 1.
Proof. intros n H. now apply odd_iff_odd' in H. Qed.

(** Every number (or the unit) is even or odd (Defs VII.6-7). *)
Lemma place_even_or_odd : forall n, even n \/ odd n.
Proof.
  induction n as [|n [[h Eh]|On]]; [left; exists 0; lia| |].
  - right. apply (odd_intro _ h). lia.
  - left. destruct (odd_elim n On) as [h Eh]. exists (S h). lia.
Qed.

(** ** Propositions IX.21-23: sums *)

(** "If as many even numbers as we please are added together, then the
    sum is even."  Euclid: each has a half; the halves together are the
    half of the whole. *)
Theorem prop_IX_21 : forall l, Forall even l -> even (sum l).
Proof.
  induction l as [|x t IH]; intros H; [exists 0; reflexivity|].
  inversion H as [|? ? [h Eh] Ht]; subst. destruct (IH Ht) as [k Ek].
  exists (h + k). simpl. lia.
Qed.

(** Euclid's step in IX.22-23: a unit taken from each odd number leaves an
    even number (Def VII.7); the remainders together are even (IX.21), and
    the units taken make the multitude of the numbers. *)
Lemma sum_odds : forall l, Forall odd l -> exists h, sum l = h + h + length l.
Proof.
  intros l H.
  assert (Ev : Forall even (map (fun x => x - 1) l)).
  { apply Forall_map. eapply Forall_impl; [|exact H].
    intros x Hx. destruct (odd_elim x Hx) as [h ->]. exists h. lia. }
  destruct (prop_IX_21 _ Ev) as [h Eh]. exists h. rewrite <- Eh.
  clear Ev Eh. induction l as [|x t IH]; [reflexivity|].
  inversion H as [|? ? Hx Ht]; subst. destruct (odd_elim x Hx) as [k ->].
  simpl. rewrite (IH Ht). lia.
Qed.

(** "If as many odd numbers as we please are added together, and their
    multitude is even, then the sum is even." *)
Theorem prop_IX_22 : forall l, Forall odd l -> even (length l) -> even (sum l).
Proof.
  intros l H [k Ek]. destruct (sum_odds l H) as [h Eh]. exists (h + k). lia.
Qed.

(** "If as many odd numbers as we please are added together, and their
    multitude is odd, then the sum is also odd." *)
Theorem prop_IX_23 : forall l, Forall odd l -> odd (length l) -> odd (sum l).
Proof.
  intros l H Hl. destruct (odd_elim _ Hl) as [k Ek]. destruct (sum_odds l H) as [h Eh].
  apply (odd_intro _ (h + k)). lia.
Qed.

(** ** Propositions IX.24-27: differences *)

(** "If an even number is subtracted from an even number, then the
    remainder is even."  (The halves subtracted leave the half.) *)
Theorem prop_IX_24 : forall a b, even a -> even b -> b <= a -> even (a - b).
Proof. intros a b [h Eh] [k Ek] L. exists (h - k). lia. Qed.

(** "If an odd number is subtracted from an even number, then the remainder
    is odd."  Euclid: take a unit from the odd number; the rest is even,
    the remainder of the even after it is even (IX.24), and the unit is
    still to be taken away. *)
Theorem prop_IX_25 : forall a b, even a -> odd b -> b <= a -> odd (a - b).
Proof.
  intros a b [h Eh] Hb L. destruct (odd_elim b Hb) as [k Ek].
  apply (odd_intro _ (h - k - 1)). lia.
Qed.

(** "If an odd number is subtracted from an odd number, then the remainder
    is even." *)
Theorem prop_IX_26 : forall a b, odd a -> odd b -> b <= a -> even (a - b).
Proof.
  intros a b Ha Hb L. destruct (odd_elim a Ha) as [h Eh]. destruct (odd_elim b Hb) as [k Ek].
  exists (h - k). lia.
Qed.

(** "If an even number is subtracted from an odd number, then the remainder
    is odd." *)
Theorem prop_IX_27 : forall a b, odd a -> even b -> b <= a -> odd (a - b).
Proof.
  intros a b Ha [k Ek] L. destruct (odd_elim a Ha) as [h Eh].
  apply (odd_intro _ (h - k)). lia.
Qed.

(** ** Propositions IX.28-29: products *)

(** [times a b] is [b] laid down [a] times (Def VII.15): the sum of [a]
    copies of [b]. *)
Lemma sum_repeat : forall a b, sum (repeat b a) = times a b.
Proof. induction a; intros; simpl; [reflexivity|]. now rewrite IHa. Qed.

(** "If an odd number multiplied by an even number makes some number, then
    the product is even."  Euclid: the product is made of as many evens as
    there are units in the odd one (Def VII.15), so it is even (IX.21). *)
Theorem prop_IX_28 : forall a b, odd a -> even b -> even (times a b).
Proof.
  intros a b _ Hb. rewrite <- sum_repeat. apply prop_IX_21, Forall_forall.
  intros x Hx. apply repeat_spec in Hx. now subst.
Qed.

(** "If an odd number multiplied by an odd number makes some number, then
    the product is odd."  Euclid: the product is made of an odd multitude
    of odd numbers (Def VII.15), so it is odd (IX.23). *)
Theorem prop_IX_29 : forall a b, odd a -> odd b -> odd (times a b).
Proof.
  intros a b Ha Hb. rewrite <- sum_repeat. apply prop_IX_23.
  - apply Forall_forall. intros x Hx. apply repeat_spec in Hx. now subst.
  - now rewrite repeat_length.
Qed.

(** ** Propositions IX.30-31 *)

Lemma even_times : forall k a, even a -> even (times k a).
Proof. intros k a [h ->]. exists (times k h). apply times_add_r. Qed.

(** "If an odd number measures an even number, then it also measures half
    of it."  Euclid: [b = c a]; [c] is not odd, for then [b] would be odd
    (IX.29); so [c] is even, [c = e + e], and [a] measures the half
    [e a]. *)
Theorem prop_IX_30 : forall a b h, odd a -> b = h + h -> measures a b -> measures a h.
Proof.
  intros a b h Ha Eb [c Ec].
  destruct (place_even_or_odd c) as [[e Ee]|Hc].
  - exists e. subst. rewrite times_add_l in Ec. lia.
  - exfalso. pose proof (prop_IX_29 c a Hc Ha) as O. rewrite <- Ec in O.
    apply O. exists h. exact Eb.
Qed.

(** "If an odd number is relatively prime to any number, then it is also
    relatively prime to its double."  Euclid: a common measure [d] of [a]
    and [2 b] is odd (it measures the odd [a]), so it measures the half [b]
    of [2 b] (IX.30); hence [d] is the unit. *)
Theorem prop_IX_31 : forall a b, odd a -> rel_prime a b -> rel_prime a (b + b).
Proof.
  intros a b Ha R d Hda Hdb. apply R; auto.
  assert (Hd : odd d).
  { intros Ed. destruct Hda as [k ->]. apply Ha. now apply even_times. }
  exact (prop_IX_30 d (b + b) b Hd eq_refl Hdb).
Qed.

(** ** Propositions IX.32-34 *)

(** "Each of the numbers which are continually doubled beginning from a
    dyad is even-times even only."  For [2^k], [k >= 2].  Euclid: [2^k] is
    measured by the dyad according to [2^(k-1)], which is even; and no odd
    number measures it, since only the numbers in the doubled sequence do
    (IX.13). *)
Theorem prop_IX_32 : forall k, 2 <= k ->
  even_times_even (2 ^ k) /\ ~ even_times_odd (2 ^ k).
Proof.
  intros k Hk. split.
  - exists 2, (2 ^ (k - 1)). split; [exists 1; lia|]. split.
    + exists (2 ^ (k - 2)). replace (k - 1) with (S (k - 2)) by lia. simpl. lia.
    + split; [lia|]. split; [apply pow2_pos|]. rewrite times_is_mul.
      replace k with (S (k - 1)) at 1 by lia. simpl. lia.
  - intros (a & b & Ea & Ob & Ha & Hb & E).
    assert (M : measures b (2 ^ k)) by (exists a; rewrite E; apply prop_VII_16).
    destruct (prop_IX_13_double k b M) as (i & _ & ->).
    destruct i as [|i]; [simpl in Hb; lia|].
    apply Ob. exists (2 ^ i). simpl. lia.
Qed.

(** "If a number has its half odd, then it is even-times odd only."  The
    half is an odd number [h >= 2] (see header).  Euclid: it is measured by
    the dyad according to [h]; if it were measured by an even number
    according to an even number, its half would be measured by a number
    according to an even number, and so be even. *)
Theorem prop_IX_33 : forall n h, n = h + h -> odd h -> 2 <= h ->
  even_times_odd n /\ ~ even_times_even n.
Proof.
  intros n h En Oh Hh. split.
  - exists 2, h. split; [exists 1; lia|]. split; auto. split; [lia|]. split; auto.
    rewrite times_is_mul. lia.
  - intros (a & b & [x Ex] & [y Ey] & Ha & Hb & E). apply Oh.
    exists (times y x). subst. rewrite times_add_l, times_add_r in E. lia.
Qed.

(** Halving repeatedly: every number is an odd number (perhaps the unit)
    laid down [2^k] times. *)
Lemma halve_down : forall n, 1 <= n -> exists k o, odd o /\ n = times o (2 ^ k).
Proof.
  induction n as [n IH] using lt_wf_ind. intros Hn.
  destruct (place_even_or_odd n) as [[h Eh]|On].
  - destruct (IH h ltac:(lia) ltac:(lia)) as (k & o & Oo & Eo).
    exists (S k), o. split; auto. rewrite Eh, Eo. to_mul. simpl. ring.
  - exists 0, n. split; auto. simpl. now rewrite times_1_r.
Qed.

(** "If a number neither is one of those which are continually doubled
    from a dyad, nor has its half odd, then it is both even-times-even and
    even-times-odd."  Euclid: its half is even, so it is measured by the
    dyad according to an even number; and halving repeatedly one comes to
    an odd number, not the unit (it is not in the doubled sequence), which
    measures it according to an even number. *)
Theorem prop_IX_34 : forall n h, n = h + h -> 1 <= h -> even h ->
  (forall k, n <> 2 ^ k) -> even_times_even n /\ even_times_odd n.
Proof.
  intros n h En Hh Eh Np. split.
  - exists 2, h. split; [exists 1; lia|]. split; auto. split; [lia|]. split; auto.
    rewrite times_is_mul. lia.
  - destruct (halve_down n ltac:(lia)) as (k & o & Oo & Eo).
    assert (Ho : 1 <= o) by (destruct o; [rewrite times_0_l in Eo; lia|lia]).
    destruct (Nat.eq_dec o 1) as [->|N1]; [rewrite times_1_l in Eo; now apply Np in Eo|].
    destruct k as [|k].
    + exfalso. simpl in Eo. rewrite times_1_r in Eo. subst o. apply Oo. now exists h.
    + exists (2 ^ S k), o. split; [exists (2 ^ k); simpl; lia|]. split; auto.
      split; [apply pow2_pos|]. split; [lia|exact Eo].
Qed.

(** ** Proposition IX.35 *)

(** The sum of the first [k] numbers [f 0 + ... + f (k-1)]. *)
Fixpoint psum (f : nat -> nat) (k : nat) : nat :=
  match k with 0 => 0 | S j => psum f j + f j end.

(** In a continued proportion whose first is less than the second, each is
    less than the next (VII.19). *)
Lemma cp_increasing : forall f n, cont_prop f n -> f 0 < f 1 ->
  forall i, S i <= n -> f i < f (S i).
Proof.
  intros f n Hc L i Hi. pose proof (cp_pos f n Hc) as Hf.
  pose proof (prop_cross _ _ _ _ (cp_first_ratio f n Hc i Hi)) as X.
  destruct (le_lt_dec (f (S i)) (f i)) as [G|G]; auto. exfalso.
  pose proof (Nat.mul_le_mono_l _ _ (f 0) G).
  pose proof (proj1 (Nat.mul_lt_mono_pos_r (f i) (f 0) (f 1) ltac:(apply Hf; lia)) L). lia.
Qed.

(** "If as many numbers as we please are in continued proportion, and
    there is subtracted from the second and the last numbers equal to the
    first, then the excess of the second is to the first as the excess of
    the last is to the sum of all those before it."  Euclid: each excess of
    a number over the one before is to that one as the excess of the second
    is to the first (separando); then the excesses together are to the
    numbers before together in the same ratio (VII.12). *)
Theorem prop_IX_35 : forall f n, cont_prop f n -> 1 <= n -> f 0 < f 1 ->
  proportional (f 1 - f 0) (f 0) (f n - f 0) (psum f n).
Proof.
  intros f n Hc Hn L. pose proof (cp_pos f n Hc) as Hf.
  pose proof (cp_increasing f n Hc L) as Inc.
  assert (Mono : forall i, i <= n -> f 0 <= f i).
  { induction i; intros Hi; [lia|]. pose proof (Inc i Hi). pose proof (IHi ltac:(lia)). lia. }
  (* separando: (f (i+1) - f i) : f i = (f 1 - f 0) : f 0 *)
  assert (Sep : forall i, S i <= n -> proportional (f 1 - f 0) (f 0) (f (S i) - f i) (f i)).
  { intros i Hi. pose proof (prop_cross _ _ _ _ (cp_first_ratio f n Hc i Hi)) as X.
    pose proof (Inc i Hi).
    apply cross_prop; [lia | apply Hf; lia | lia | apply Hf; lia |].
    rewrite Nat.mul_sub_distr_r, Nat.mul_sub_distr_l. lia. }
  (* adding the antecedents and the consequents, VII.12 *)
  assert (All : forall k, 1 <= k -> k <= n ->
            proportional (f 1 - f 0) (f 0) (f k - f 0) (psum f k)).
  { induction k as [|k IH]; intros Hk Hkn; [lia|].
    destruct (Nat.eq_dec k 0) as [->|Ek].
    - simpl. apply proportional_refl; [lia|apply Hf; lia].
    - pose proof (IH ltac:(lia) ltac:(lia)) as P.
      pose proof (prop_VII_12 _ _ _ _
                    (proportional_trans _ _ _ _ _ _ (proportional_sym _ _ _ _ P) (Sep k Hkn))) as Q.
      eapply proportional_trans; [exact P|].
      replace (f (S k) - f 0) with (f k - f 0 + (f (S k) - f k)) by (pose proof (Mono k ltac:(lia)); pose proof (Inc k Hkn); lia).
      exact Q. }
  now apply All.
Qed.
