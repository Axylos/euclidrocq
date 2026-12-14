(** * Numbers/BookVIII_01_13.v: continued proportions, VIII.1-13

    "As many numbers as we please in continued proportion" [A, B, C, ...]
    are modelled by a function [f] and a last index [n]: the numbers are
    [f 0, f 1, ..., f n] (so [n + 1] of them), each a number or the unit,
    with [f i : f (i+1) = f (i+1) : f (i+2)] (Def VII.20, part/parts).

    Library arithmetic ([*], [^], [lia], [nia], [ring]) is allowed, by the
    bridge [times_is_mul] (end of BookVII_05_16.v), justified by VII.5,
    VII.7 and VII.16.  Ratios are still Def VII.20; we pass to products only
    through VII.19 ([proportional_cross]).  No library gcd, divisibility or
    prime lemma is used.  [p ^ i] is [p] multiplied by itself [i] times
    (Euclid's "A multiplied by itself makes C, and by C makes D, ...").

    Gaps filled here (Euclid uses them without proof):
    - the ex aequali for any multitude of numbers ([ex_aequali]), which
      Euclid states in VII.14 for three and then uses for any number;
    - [seq_measure]: numbers in continued proportion whose extremes are
      relatively prime measure, the same number of times, any numbers in
      the same ratios (the step behind VIII.1 and VIII.8, from VII.14,
      VII.20-21);
    - [pow_rel_prime]: powers of relatively prime numbers are relatively
      prime (VII.27 is stated for squares and cubes; VIII.2 says "and so
      on").
    VIII.4 is proved in the strong form that the numbers found measure all
    others in the given ratios the same number of times (VII.35), which is
    what Euclid's argument shows. *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32 Numbers.BookVII_33_39.

(** ** Continued proportion *)

Definition cont_prop (f : nat -> nat) (n : nat) : Prop :=
  (forall i, i <= n -> 1 <= f i) /\
  (forall i, S (S i) <= n -> proportional (f i) (f (S i)) (f (S i)) (f (S (S i)))).

(** [f 0, ..., f n] and [g 0, ..., g n] taken two and two are in the same
    ratio. *)
Definition same_ratios (f g : nat -> nat) (n : nat) : Prop :=
  forall i, i < n -> proportional (f i) (f (S i)) (g i) (g (S i)).

(** "The least of those which have the same ratio with them." *)
Definition least_cont (f : nat -> nat) (n : nat) : Prop :=
  (forall i, i <= n -> 1 <= f i) /\
  forall g, (forall i, i <= n -> 1 <= g i) -> same_ratios g f n ->
    forall i, i <= n -> f i <= g i.

(** VII.19 in both directions, positivity read off the proportion. *)
Lemma prop_cross : forall a b c d, proportional a b c d -> a * d = b * c.
Proof.
  intros a b c d H. pose proof (proportional_pos _ _ _ _ H) as (? & ? & ? & ?).
  now apply proportional_cross.
Qed.

Lemma cross_prop : forall a b c d, 1 <= a -> 1 <= b -> 1 <= c -> 1 <= d ->
  a * d = b * c -> proportional a b c d.
Proof. intros. now apply proportional_cross. Qed.

(** If [a : b = c : d] and [a] measures [b], then [c] measures [d]
    (Def VII.20: the same multiple). *)
Lemma prop_measures : forall a b c d, proportional a b c d -> measures a b -> measures c d.
Proof.
  intros a b c d H [k Hk]. pose proof (proportional_pos _ _ _ _ H) as (Ha & ? & Hc & ?).
  apply prop_cross in H. exists k. to_mul. subst b.
  apply (Nat.mul_cancel_l _ _ a); [lia|]. rewrite H. ring.
Qed.

Lemma rel_prime_self : forall a, rel_prime a a -> a = 1.
Proof. intros a H. apply H; apply measures_refl. Qed.

Lemma rel_prime_1 : forall a, rel_prime 1 a.
Proof.
  intros a d H _. pose proof (measures_pos d 1 ltac:(lia) H).
  pose proof (measures_le d 1 ltac:(lia) H). lia.
Qed.

Lemma cp_pos : forall f n, cont_prop f n -> forall i, i <= n -> 1 <= f i.
Proof. intros f n [H _]. exact H. Qed.

(** Each pair is in the ratio of the first pair (V.11 analogue,
    [proportional_trans]). *)
Lemma cp_first_ratio : forall f n, cont_prop f n ->
  forall i, S i <= n -> proportional (f 0) (f 1) (f i) (f (S i)).
Proof.
  intros f n [Hp Hc]. induction i; intros Hi.
  - apply proportional_refl; apply Hp; lia.
  - eapply proportional_trans; [apply IHi; lia|]. apply Hc. lia.
Qed.

Lemma cp_of_first_ratio : forall f n, (forall i, i <= n -> 1 <= f i) ->
  (forall i, S i <= n -> proportional (f 0) (f 1) (f i) (f (S i))) -> cont_prop f n.
Proof.
  intros f n Hp H. split; auto. intros i Hi.
  eapply proportional_trans; [apply proportional_sym, H; lia|]. apply H. lia.
Qed.

Lemma same_ratios_sym : forall f g n, same_ratios f g n -> same_ratios g f n.
Proof. intros f g n H i Hi. now apply proportional_sym, H. Qed.

(** Numbers in the same ratios as numbers in continued proportion are in
    continued proportion. *)
Lemma same_ratios_cp : forall f g n, cont_prop f n -> (forall i, i <= n -> 1 <= g i) ->
  same_ratios f g n -> cont_prop g n.
Proof.
  intros f g n [Hf Hc] Hg H. split; auto. intros i Hi.
  eapply proportional_trans; [apply proportional_sym, H; lia|].
  eapply proportional_trans; [apply Hc; lia|]. apply H. lia.
Qed.

(** The numbers from the [i]-th on are in continued proportion. *)
Lemma cp_shift : forall f n i, cont_prop f n -> i <= n ->
  cont_prop (fun t => f (i + t)) (n - i).
Proof.
  intros f n i [Hp Hc] Hi. split.
  - intros t Ht. apply Hp. lia.
  - intros t Ht. replace (i + S t) with (S (i + t)) by lia.
    replace (i + S (S t)) with (S (S (i + t))) by lia. apply Hc. lia.
Qed.

(** ** Ex aequali for any multitude (VII.14 repeated) *)

Lemma ex_aequali : forall f g n, (forall i, i <= n -> 1 <= f i) ->
  (forall i, i <= n -> 1 <= g i) -> same_ratios f g n ->
  forall i j, i < j -> j <= n -> proportional (f i) (f j) (g i) (g j).
Proof.
  intros f g n Hf Hg H i j. induction j as [|j IH]; intros Hij Hj; [lia|].
  destruct (Nat.eq_dec i j) as [->|E]; [apply H; lia|].
  apply (prop_VII_14 _ (f j) _ _ (g j)); [apply IH; lia|apply H; lia].
Qed.

(** ** Least numbers in continued proportion *)

(** [geo p q n] is [p^n, p^(n-1) q, ..., q^n] (VIII.2's construction). *)
Definition geo (p q n i : nat) : nat := p ^ (n - i) * q ^ i.

Lemma pow_pos : forall p i, 1 <= p -> 1 <= p ^ i.
Proof. intros p i Hp. pose proof (Nat.pow_nonzero p i ltac:(lia)). lia. Qed.

Lemma geo_pos : forall p q n i, 1 <= p -> 1 <= q -> 1 <= geo p q n i.
Proof.
  intros. unfold geo. pose proof (pow_pos p (n - i)). pose proof (pow_pos q i). nia.
Qed.

Lemma geo_ratio : forall p q n i, 1 <= p -> 1 <= q -> S i <= n ->
  proportional (geo p q n i) (geo p q n (S i)) p q.
Proof.
  intros p q n i Hp Hq Hi. apply cross_prop; auto using geo_pos.
  unfold geo. replace (n - i) with (S (n - S i)) by lia. simpl. ring.
Qed.

Lemma geo_cp : forall p q n, 1 <= p -> 1 <= q -> cont_prop (geo p q n) n.
Proof.
  intros p q n Hp Hq. split; [intros; now apply geo_pos|]. intros i Hi.
  eapply proportional_trans; [apply geo_ratio; auto; lia|].
  apply proportional_sym, geo_ratio; auto.
Qed.

Lemma geo_0 : forall p q n, geo p q n 0 = p ^ n.
Proof. intros. unfold geo. rewrite Nat.sub_0_r. simpl. lia. Qed.

Lemma geo_n : forall p q n, geo p q n n = q ^ n.
Proof. intros. unfold geo. rewrite Nat.sub_diag. simpl. lia. Qed.

(** Powers of relatively prime numbers are relatively prime (VII.24,
    repeated; VII.27 is the case of squares and cubes). *)
Lemma pow_rel_prime_l : forall p q m, 1 <= p -> rel_prime p q -> rel_prime (p ^ m) q.
Proof.
  intros p q m Hp H. induction m; [apply rel_prime_1|].
  rewrite Nat.pow_succ_r', <- times_is_mul. apply prop_VII_24; auto using pow_pos.
Qed.

Lemma pow_rel_prime : forall p q m k, 1 <= p -> 1 <= q -> rel_prime p q ->
  rel_prime (p ^ m) (q ^ k).
Proof.
  intros p q m k Hp Hq H. apply rel_prime_sym, pow_rel_prime_l; auto using pow_pos.
  apply rel_prime_sym, pow_rel_prime_l; auto.
Qed.

(** Numbers in continued proportion with relatively prime extremes measure
    any numbers in the same ratios the same number of times.  Euclid's
    argument in VIII.1 (and VIII.8): ex aequali the extremes are in the same
    ratio (VII.14); relatively prime numbers are least in their ratio
    (VII.21) and so measure the others' extremes equally (VII.20); and then
    each number likewise. *)
Lemma seq_measure : forall f g n, (forall i, i <= n -> 1 <= f i) ->
  (forall i, i <= n -> 1 <= g i) -> rel_prime (f 0) (f n) -> same_ratios f g n ->
  exists k, 1 <= k /\ forall i, i <= n -> g i = times k (f i).
Proof.
  intros f g n Hf Hg Hr H. destruct n as [|n].
  - apply rel_prime_self in Hr. exists (g 0). split; [apply Hg; lia|].
    intros i Hi. replace i with 0 by lia. rewrite Hr, times_1_r. reflexivity.
  - pose proof (ex_aequali f g (S n) Hf Hg H) as X.
    destruct (rel_prime_measures_ratio (f 0) (f (S n)) (g 0) (g (S n)) Hr
                (proportional_sym _ _ _ _ (X 0 (S n) ltac:(lia) ltac:(lia)))) as (k & Ek & _).
    pose proof (Hg 0 ltac:(lia)) as G0. pose proof (Hf 0 ltac:(lia)) as F0.
    assert (Hk : 1 <= k) by (rewrite Ek in G0; now apply (times_pos_inv_l k (f 0))).
    exists k. split; auto. intros i Hi. destruct i as [|i]; [exact Ek|].
    pose proof (prop_cross _ _ _ _ (X 0 (S i) ltac:(lia) Hi)) as Y. to_mul.
    apply (Nat.mul_cancel_l _ _ (f 0)); [lia|]. rewrite Y, Ek. ring.
Qed.

(** ** Proposition VIII.1 *)

(** "If there are as many numbers as we please in continued proportion,
    and the extremes of them are relatively prime, then the numbers are the
    least of those which have the same ratio with them." *)
Theorem prop_VIII_1 : forall f n, cont_prop f n -> rel_prime (f 0) (f n) -> least_cont f n.
Proof.
  intros f n Hc Hr. pose proof (cp_pos f n Hc) as Hf. split; auto.
  intros g Hg H i Hi.
  destruct (seq_measure f g n Hf Hg Hr (same_ratios_sym _ _ _ H)) as (k & Hk & E).
  rewrite E by auto. now apply times_ge_r.
Qed.

(** ** Proposition VIII.2 *)

(** "To find numbers in continued proportion, as many as may be prescribed,
    and the least that are in a given ratio."  Euclid: let [p : q] be the
    ratio in least numbers (VII.33); [p] multiplied by itself and by [q],
    and so on, give [p^n, p^(n-1) q, ..., q^n], in the ratio [p : q]
    (VII.17-18); their extremes are relatively prime (VII.27, and
    [pow_rel_prime]), so they are least (VIII.1). *)
Theorem prop_VIII_2 : forall a b n, 1 <= a -> 1 <= b ->
  exists f, cont_prop f n /\ least_cont f n /\
    (forall i, i < n -> proportional (f i) (f (S i)) a b).
Proof.
  intros a b n Ha Hb.
  destruct (least_in_ratio_exists a b Ha Hb) as (p & q & P & Lpq).
  pose proof (prop_VII_22 p q Lpq) as R. destruct Lpq as (Hp & Hq & _).
  exists (geo p q n). split; [now apply geo_cp|]. split.
  - apply prop_VIII_1; [now apply geo_cp|]. rewrite geo_0, geo_n. now apply pow_rel_prime.
  - intros i Hi. eapply proportional_trans; [apply geo_ratio; auto|exact P].
Qed.

(** Porism: if three numbers in continued proportion are least, their
    extremes are squares, and if four, cubes (they are [p^2, q^2] and
    [p^3, q^3]); see [least_cont_geo] below. *)

(** ** Proposition VIII.3 *)

(** The least numbers in continued proportion are those built in VIII.2.
    Euclid: take [p, q] least in the ratio of the first two (VII.33) and
    build [p^n, ..., q^n] (VIII.2); these are least too, so the two sets of
    least numbers are equal. *)
Lemma least_cont_geo : forall f n, cont_prop f n -> least_cont f n -> 1 <= n ->
  exists p q, 1 <= p /\ 1 <= q /\ rel_prime p q /\ forall i, i <= n -> f i = geo p q n i.
Proof.
  intros f n Hc [Hf Hl] Hn.
  destruct (least_in_ratio_exists (f 0) (f 1) (Hf 0 ltac:(lia)) (Hf 1 Hn)) as (p & q & P & Lpq).
  pose proof (prop_VII_22 p q Lpq) as R. destruct Lpq as (Hp & Hq & _).
  assert (S1 : same_ratios f (geo p q n) n).
  { intros i Hi. eapply proportional_trans; [apply proportional_sym, (cp_first_ratio f n Hc); lia|].
    eapply proportional_trans; [apply proportional_sym, P|].
    apply proportional_sym, geo_ratio; auto. }
  assert (Lg : least_cont (geo p q n) n).
  { apply prop_VIII_1; [now apply geo_cp|]. rewrite geo_0, geo_n. now apply pow_rel_prime. }
  exists p, q. repeat split; auto. intros i Hi.
  pose proof (Hl (geo p q n) (fun i _ => geo_pos p q n i Hp Hq) (same_ratios_sym _ _ _ S1) i Hi).
  pose proof (proj2 Lg f Hf S1 i Hi). lia.
Qed.

(** "If as many numbers as we please in continued proportion are the least
    of those which have the same ratio with them, then the extremes of them
    are relatively prime." *)
Theorem prop_VIII_3 : forall f n, cont_prop f n -> least_cont f n -> rel_prime (f 0) (f n).
Proof.
  intros f n Hc Hl. destruct n as [|n].
  - (* a single least number is the unit *)
    destruct Hl as [Hf Hl].
    assert (S0 : same_ratios (fun _ => 1) f 0) by (intros i Hi; lia).
    pose proof (Hl (fun _ => 1) (fun _ _ => le_n 1) S0 0 ltac:(lia)).
    pose proof (Hf 0 ltac:(lia)). cbn beta in *. replace (f 0) with 1 by lia. apply rel_prime_1.
  - destruct (least_cont_geo f (S n) Hc Hl ltac:(lia)) as (p & q & Hp & Hq & R & E).
    rewrite !E by lia. rewrite geo_0, geo_n. now apply pow_rel_prime.
Qed.

(** Every continued proportion is a multiple of the least one: [f i = k p^(n-i) q^i]
    with [p, q] relatively prime (VIII.2 with VII.33, and [seq_measure]).
    This is the step Euclid takes in VIII.8 and later ("let the least
    numbers ... be taken"). *)
Lemma cp_geo : forall f n, cont_prop f n -> 1 <= n ->
  exists p q k, 1 <= p /\ 1 <= q /\ 1 <= k /\ rel_prime p q /\
    forall i, i <= n -> f i = times k (geo p q n i).
Proof.
  intros f n Hc Hn. pose proof (cp_pos f n Hc) as Hf.
  destruct (least_in_ratio_exists (f 0) (f 1) (Hf 0 ltac:(lia)) (Hf 1 Hn)) as (p & q & P & Lpq).
  pose proof (prop_VII_22 p q Lpq) as R. destruct Lpq as (Hp & Hq & _).
  assert (S1 : same_ratios (geo p q n) f n).
  { intros i Hi. eapply proportional_trans; [apply geo_ratio; auto|].
    eapply proportional_trans; [exact P|]. apply (cp_first_ratio f n Hc); lia. }
  destruct (seq_measure (geo p q n) f n (fun i _ => geo_pos p q n i Hp Hq) Hf
              ltac:(rewrite geo_0, geo_n; now apply pow_rel_prime) S1) as (k & Hk & E).
  exists p, q, k. auto.
Qed.

(** ** Proposition VIII.4 *)

(** "Given as many ratios as we please in least numbers, to find the least
    numbers in continued proportion in the given ratios."  The ratios are
    [a i : b i] for [i < n]; we find [f 0, ..., f n] with
    [f i : f (i+1) = a i : b i].  Euclid: take the least number [L]
    measured by [f n] and [a n] (VII.34) and continue with the numbers which
    [L] makes; leastness by VII.35 ("the least number measured by two
    numbers measures any number they measure").  Shown in the strong form:
    any numbers in the given ratios are the found ones each taken the same
    number of times. *)
Theorem prop_VIII_4 : forall (a b : nat -> nat) n,
  (forall i, i < n -> least_in_ratio (a i) (b i)) ->
  exists f, (forall i, i <= n -> 1 <= f i) /\
    (forall i, i < n -> proportional (f i) (f (S i)) (a i) (b i)) /\
    forall g, (forall i, i <= n -> 1 <= g i) ->
      (forall i, i < n -> proportional (g i) (g (S i)) (a i) (b i)) ->
      exists k, forall i, i <= n -> g i = times k (f i).
Proof.
  intros a b n. induction n as [|n IH]; intros Hl.
  - exists (fun _ => 1). split; [intros; lia|]. split; [intros; lia|].
    intros g _ _. exists (g 0). intros i Hi. replace i with 0 by lia. now rewrite times_1_r.
  - destruct IH as (f & Hf & Hr & Hm); [intros i Hi; apply Hl; lia|].
    pose proof (Hl n ltac:(lia)) as Ln. pose proof (prop_VII_22 _ _ Ln) as Rn.
    destruct Ln as (Ha & Hb & _).
    destruct (prop_VII_34 (f n) (a n) (Hf n ltac:(lia)) Ha) as [L HL].
    pose proof HL as (HL1 & [u Hu] & [v Hv] & _).
    assert (Hu1 : 1 <= u) by (apply (times_pos_inv_l u (f n)); lia).
    assert (Hv1 : 1 <= v) by (apply (times_pos_inv_l v (a n)); lia).
    exists (fun i => if i <=? n then times u (f i) else times v (b n)). split; [|split].
    + intros i Hi. destruct (i <=? n) eqn:E; apply times_pos; auto.
      apply Nat.leb_le in E. auto.
    + intros i Hi. destruct (Nat.eq_dec i n) as [->|Ein].
      * rewrite Nat.leb_refl. replace (S n <=? n) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite <- Hu, Hv. apply proportional_sym, prop_VII_17; auto.
      * replace (i <=? n) with true by (symmetry; apply Nat.leb_le; lia).
        replace (S i <=? n) with true by (symmetry; apply Nat.leb_le; lia).
        eapply proportional_trans; [|apply (Hr i); lia].
        apply proportional_sym, prop_VII_17; auto; apply Hf; lia.
    + intros g Hg Hgr.
      destruct (Hm g ltac:(intros; apply Hg; lia) ltac:(intros; apply Hgr; lia)) as [k Hk].
      destruct (rel_prime_measures_ratio (a n) (b n) (g n) (g (S n)) Rn (Hgr n ltac:(lia)))
        as (j & Ej & Ej').
      assert (M : measures L (g n)).
      { apply (prop_VII_35 (f n) (a n) L); auto; [exists k; apply Hk; lia|exists j; exact Ej]. }
      destruct M as [t Ht]. exists t. intros i Hi.
      pose proof (Hf n ltac:(lia)) as Fn.
      destruct (i <=? n) eqn:E.
      * apply Nat.leb_le in E. rewrite Hk by auto.
        assert (k = t * u).
        { pose proof (Hk n ltac:(lia)) as K. rewrite Ht, Hu in K. to_mul.
          apply (Nat.mul_cancel_r _ _ (f n)); [lia|]. rewrite <- K. ring. }
        subst k. to_mul. ring.
      * apply Nat.leb_gt in E. replace i with (S n) by lia. rewrite Ej'.
        assert (j = t * v).
        { rewrite Ht, Hv in Ej. to_mul. apply (Nat.mul_cancel_r _ _ (a n)); [lia|]. rewrite <- Ej. ring. }
        subst j. to_mul. ring.
Qed.

(** The numbers found are the least in the given ratios. *)
Corollary prop_VIII_4_least : forall (a b : nat -> nat) n,
  (forall i, i < n -> least_in_ratio (a i) (b i)) ->
  exists f, (forall i, i <= n -> 1 <= f i) /\
    (forall i, i < n -> proportional (f i) (f (S i)) (a i) (b i)) /\
    forall g, (forall i, i <= n -> 1 <= g i) ->
      (forall i, i < n -> proportional (g i) (g (S i)) (a i) (b i)) ->
      forall i, i <= n -> f i <= g i.
Proof.
  intros a b n Hl. destruct (prop_VIII_4 a b n Hl) as (f & Hf & Hr & Hm).
  exists f. split; auto. split; auto. intros g Hg Hgr i Hi.
  destruct (Hm g Hg Hgr) as [k Hk]. pose proof (Hg i Hi). rewrite Hk in * by auto.
  apply times_ge_r. eapply times_pos_inv_l; eauto.
Qed.

(** ** Proposition VIII.5 *)

(** "Plane numbers have to one another the ratio compounded of the ratios
    of their sides."  [c d : e f] is compounded of [c : e] and [d : f]: if
    [g : h = c : e] and [h : k = d : f], then [c d : e f = g : k].  Euclid:
    [c d : e d = c : e] (VII.18) and [e d : e f = d : f] (VII.17), then ex
    aequali (VII.14).  (Numbers [g, h, k] exist by VIII.4; e.g. [c d, e d,
    e f] themselves.) *)
Theorem prop_VIII_5 : forall c d e f g h k, 1 <= c -> 1 <= d -> 1 <= e -> 1 <= f ->
  proportional g h c e -> proportional h k d f ->
  proportional (times c d) (times e f) g k.
Proof.
  intros c d e f g h k Hc Hd He Hf H1 H2.
  pose proof (prop_VII_18 d c e Hd Hc He) as A.      (* c : e = c d : e d *)
  pose proof (prop_VII_17 e d f He Hd Hf) as B.      (* d : f = e d : e f *)
  apply proportional_sym. apply (prop_VII_14 _ h _ _ (times e d)).
  - eapply proportional_trans; eauto.
  - eapply proportional_trans; eauto.
Qed.

(** ** Proposition VIII.6 *)

(** "If there are as many numbers as we please in continued proportion, and
    the first does not measure the second, then neither does any other
    measure any other."  Euclid: take the least numbers [h] in the same
    ratio, as many as from [f i] to [f j] (VII.33, VIII.2); their extremes
    are relatively prime (VIII.3), and ex aequali [f i : f j = h 0 : h m]
    (VII.14).  If [f i] measured [f j], [h 0] would measure [h m], so [h 0]
    would be the unit; then [h 0] measures [h 1], and so [f 0] measures
    [f 1]. *)
Theorem prop_VIII_6 : forall f n, cont_prop f n -> 1 <= n -> ~ measures (f 0) (f 1) ->
  forall i j, i < j -> j <= n -> ~ measures (f i) (f j).
Proof.
  intros f n Hc Hn N i j Hij Hj M. pose proof (cp_pos f n Hc) as Hf.
  set (m := j - i). assert (Hm : m = j - i) by reflexivity. clearbody m.
  destruct (prop_VIII_2 (f 0) (f 1) m (Hf 0 ltac:(lia)) (Hf 1 Hn)) as (h & Hh & Lh & Rh).
  pose proof (prop_VIII_3 h m Hh Lh) as R.
  pose proof (cp_pos h m Hh) as Hh'.
  assert (S1 : same_ratios (fun t => f (i + t)) h m).
  { intros t Ht. eapply proportional_trans; [|apply proportional_sym, Rh; lia].
    apply proportional_sym. replace (i + S t) with (S (i + t)) by lia.
    apply (cp_first_ratio f n Hc). lia. }
  pose proof (ex_aequali (fun t => f (i + t)) h m ltac:(intros t Ht; apply Hf; lia) Hh' S1 0 m ltac:(lia) ltac:(lia)) as X.
  simpl in X. rewrite Nat.add_0_r in X. replace (i + m) with j in X by lia.
  pose proof (prop_measures _ _ _ _ X M) as Mh.
  assert (H0 : h 0 = 1) by (apply R; [apply measures_refl|exact Mh]).
  apply N. apply (prop_measures (h 0) (h 1)); [apply Rh; lia|].
  rewrite H0. apply measures_1.
Qed.

(** ** Proposition VIII.7 *)

(** "If there are as many numbers as we please in continued proportion, and
    the first measures the last, then it also measures the second."
    (From VIII.6.) *)
Theorem prop_VIII_7 : forall f n, cont_prop f n -> 1 <= n -> measures (f 0) (f n) ->
  measures (f 0) (f 1).
Proof.
  intros f n Hc Hn M. destruct (measures_dec (f 0) (f 1)) as [Y|N]; auto.
  exfalso. exact (prop_VIII_6 f n Hc Hn N 0 n ltac:(lia) ltac:(lia) M).
Qed.

(** ** Proposition VIII.8 *)

(** "If between two numbers there fall numbers in continued proportion with
    them, then, however many numbers fall between them in continued
    proportion, so many also fall in continued proportion between the
    numbers which have the same ratios with the original numbers."
    Euclid: take the least numbers [h] in the ratio (VIII.2); their
    extremes are relatively prime (VIII.3) and ex aequali in the ratio of
    the extremes (VII.14), so they measure [a, b] the same number of times
    (VII.20-21); multiply [h] by that number (VII.17). *)
Theorem prop_VIII_8 : forall f n a b, cont_prop f n -> 1 <= n ->
  proportional (f 0) (f n) a b ->
  exists g, cont_prop g n /\ g 0 = a /\ g n = b /\ same_ratios f g n.
Proof.
  intros f n a b Hc Hn P. pose proof (cp_pos f n Hc) as Hf.
  destruct (prop_VIII_2 (f 0) (f 1) n (Hf 0 ltac:(lia)) (Hf 1 Hn)) as (h & Hh & Lh & Rh).
  pose proof (prop_VIII_3 h n Hh Lh) as R. pose proof (cp_pos h n Hh) as Hh'.
  assert (S1 : same_ratios f h n).
  { intros t Ht. eapply proportional_trans; [|apply proportional_sym, Rh; lia].
    apply proportional_sym, (cp_first_ratio f n Hc). lia. }
  pose proof (ex_aequali f h n Hf Hh' S1 0 n ltac:(lia) ltac:(lia)) as X.
  destruct (rel_prime_measures_ratio (h 0) (h n) a b R
              (proportional_trans _ _ _ _ _ _ (proportional_sym _ _ _ _ P) X)) as (k & Ea & Eb).
  pose proof (proportional_pos _ _ _ _ P) as (_ & _ & Ha & _).
  assert (Hk : 1 <= k) by (rewrite Ea in Ha; now apply (times_pos_inv_l k (h 0))).
  assert (Sg : same_ratios h (fun i => times k (h i)) n).
  { intros t Ht. apply prop_VII_17; auto; apply Hh'; lia. }
  exists (fun i => times k (h i)). split; [|split; [auto|split; [auto|]]].
  - apply (same_ratios_cp h); auto. intros t Ht. apply times_pos; auto.
  - intros t Ht. eapply proportional_trans; [apply S1|apply Sg]; auto.
Qed.

(** ** Propositions VIII.9-10 *)

(** Numbers in continued proportion beginning from a unit are the powers
    of the number after the unit: "the unit measures [g 1] as [g i]
    measures [g (i+1)]" (Def VII.20, VII.15). *)
Lemma cp_from_unit : forall g n, cont_prop g n -> g 0 = 1 -> 1 <= n ->
  forall i, i <= n -> g i = g 1 ^ i.
Proof.
  intros g n Hc H0 Hn. induction i; intros Hi; [simpl; exact H0|].
  pose proof (prop_cross _ _ _ _ (cp_first_ratio g n Hc i Hi)) as X.
  rewrite H0, Nat.mul_1_l in X. rewrite X, IHi by lia. simpl. reflexivity.
Qed.

Lemma geo_1_l : forall p n i, i <= n -> geo 1 p n i = p ^ i.
Proof. intros. unfold geo. rewrite Nat.pow_1_l. lia. Qed.

(** "If two numbers are relatively prime, and numbers fall between them in
    continued proportion, then, however many numbers fall between them in
    continued proportion, so many also fall between each of them and a
    unit in continued proportion."  Euclid: the numbers are least (VIII.1),
    hence are [p^n, ..., q^n] (VIII.2-3), and [1, p, ..., p^n] and
    [1, q, ..., q^n] are in continued proportion (Def VII.20). *)
Theorem prop_VIII_9 : forall f n, cont_prop f n -> 1 <= n -> rel_prime (f 0) (f n) ->
  exists g h, cont_prop g n /\ g 0 = 1 /\ g n = f 0 /\
              cont_prop h n /\ h 0 = 1 /\ h n = f n.
Proof.
  intros f n Hc Hn R. pose proof (prop_VIII_1 f n Hc R) as L.
  destruct (least_cont_geo f n Hc L Hn) as (p & q & Hp & Hq & _ & E).
  exists (geo 1 p n), (geo 1 q n).
  rewrite !geo_1_l, !E, geo_0, geo_n by lia. simpl.
  repeat split; auto using geo_cp; apply geo_cp; auto.
Qed.

(** "If numbers fall between each of two numbers and a unit in continued
    proportion, then however many numbers fall between each of them and a
    unit in continued proportion, so many also fall between the numbers
    themselves in continued proportion."  Euclid: the numbers from the unit
    are powers of [g 1] and of [h 1]; multiplying them together gives
    [p^n, p^(n-1) q, ..., q^n] (VII.17-18). *)
Theorem prop_VIII_10 : forall g h n, 1 <= n -> cont_prop g n -> g 0 = 1 ->
  cont_prop h n -> h 0 = 1 -> exists f, cont_prop f n /\ f 0 = g n /\ f n = h n.
Proof.
  intros g h n Hn Hg G0 Hh H0.
  pose proof (cp_pos g n Hg 1 Hn). pose proof (cp_pos h n Hh 1 Hn).
  exists (geo (g 1) (h 1) n). split; [now apply geo_cp|].
  rewrite geo_0, geo_n, (cp_from_unit g n Hg G0 Hn n), (cp_from_unit h n Hh H0 Hn n); auto.
Qed.

(** ** Propositions VIII.11-12 *)

(** Def V.9-10 (for numbers): [x] has to [y] the duplicate ratio of [a : b]
    when a number falls between them with [x : m = m : y = a : b]; the
    triplicate when two do. *)
Definition duplicate (x y a b : nat) : Prop :=
  exists m, proportional x m a b /\ proportional m y a b.

Definition triplicate (x y a b : nat) : Prop :=
  exists m1 m2, proportional x m1 a b /\ proportional m1 m2 a b /\ proportional m2 y a b.

(** "Between two square numbers there is one mean proportional number, and
    the square has to the square the duplicate ratio of that which the side
    has to the side."  Euclid: [a : b = a a : a b] (VII.17) and
    [a : b = a b : b b] (VII.18). *)
Theorem prop_VIII_11 : forall a b, 1 <= a -> 1 <= b ->
  proportional (times a a) (times a b) (times a b) (times b b) /\
  duplicate (times a a) (times b b) a b.
Proof.
  intros a b Ha Hb.
  pose proof (prop_VII_17 a a b Ha Ha Hb) as A.
  pose proof (prop_VII_18 b a b Hb Ha Hb) as B.
  split.
  - eapply proportional_trans; [apply proportional_sym, A|exact B].
  - exists (times a b). split; now apply proportional_sym.
Qed.

(** "Between two cubic numbers there are two mean proportional numbers,
    and the cube has to the cube the triplicate ratio of that which the
    side has to the side."  The means are [a (a b)] and [b (a b)]. *)
Theorem prop_VIII_12 : forall a b, 1 <= a -> 1 <= b ->
  cont_prop (fun i => match i with
                      | 0 => times a (times a a) | 1 => times a (times a b)
                      | 2 => times b (times a b) | _ => times b (times b b) end) 3 /\
  triplicate (times a (times a a)) (times b (times b b)) a b.
Proof.
  intros a b Ha Hb.
  assert (Haa : 1 <= times a a) by (apply times_pos; auto).
  assert (Hab : 1 <= times a b) by (apply times_pos; auto).
  assert (Hbb : 1 <= times b b) by (apply times_pos; auto).
  (* a : b = a a : a b = a (a a) : a (a b)  (VII.17 twice) *)
  assert (P1 : proportional a b (times a (times a a)) (times a (times a b))).
  { eapply proportional_trans; [apply (prop_VII_17 a a b); auto|].
    apply prop_VII_17; auto. }
  (* a : b = a (a b) : b (a b)  (VII.18) *)
  assert (P2 : proportional a b (times a (times a b)) (times b (times a b)))
    by (apply prop_VII_18; auto).
  (* a : b = a b : b b = b (a b) : b (b b)  (VII.18, VII.17) *)
  assert (P3 : proportional a b (times b (times a b)) (times b (times b b))).
  { eapply proportional_trans; [apply (prop_VII_18 b a b); auto|].
    apply prop_VII_17; auto. }
  split.
  - apply cp_of_first_ratio.
    + intros [|[|[|i]]] _; repeat apply times_pos; auto.
    + intros [|[|[|i]]] Hi; simpl; try lia.
      * apply proportional_refl; repeat apply times_pos; auto.
      * eapply proportional_trans; [apply proportional_sym, P1|exact P2].
      * eapply proportional_trans; [apply proportional_sym, P1|exact P3].
  - exists (times a (times a b)), (times b (times a b)).
    split; [|split]; apply proportional_sym; auto.
Qed.

(** ** Proposition VIII.13 *)

(** Duplicate ratios of the same ratio are the same: if [a : b = c : d]
    then [a a : b b = c c : d d].  Euclid (in VIII.13): the means [a b] and
    [c d] (VIII.11) give [a a : a b = a : b = c : d = c c : c d] and
    [a b : b b = c d : d d], then ex aequali (VII.14). *)
Lemma duplicate_same : forall a b c d, proportional a b c d ->
  proportional (times a a) (times b b) (times c c) (times d d).
Proof.
  intros a b c d P. pose proof (proportional_pos _ _ _ _ P) as (Ha & Hb & Hc & Hd).
  destruct (prop_VIII_11 a b Ha Hb) as [_ (m & A1 & A2)].
  destruct (prop_VIII_11 c d Hc Hd) as [_ (m' & C1 & C2)].
  apply (prop_VII_14 _ m _ _ m').
  - eapply proportional_trans; [exact A1|]. eapply proportional_trans; [exact P|].
    now apply proportional_sym.
  - eapply proportional_trans; [exact A2|]. eapply proportional_trans; [exact P|].
    now apply proportional_sym.
Qed.

(** Likewise for triplicate ratios (VIII.12, VII.14 twice). *)
Lemma triplicate_same : forall a b c d, proportional a b c d ->
  proportional (times a (times a a)) (times b (times b b))
               (times c (times c c)) (times d (times d d)).
Proof.
  intros a b c d P. pose proof (proportional_pos _ _ _ _ P) as (Ha & Hb & Hc & Hd).
  destruct (prop_VIII_12 a b Ha Hb) as [_ (m1 & m2 & A1 & A2 & A3)].
  destruct (prop_VIII_12 c d Hc Hd) as [_ (n1 & n2 & C1 & C2 & C3)].
  assert (T : forall x y u v, proportional x y a b -> proportional u v c d -> proportional x y u v).
  { intros x y u v H1 H2. eapply proportional_trans; [exact H1|].
    eapply proportional_trans; [exact P|]. now apply proportional_sym. }
  apply (prop_VII_14 _ m2 _ _ n2); [|now apply T].
  apply (prop_VII_14 _ m1 _ _ n1); now apply T.
Qed.

(** "If there are as many numbers as we please in continued proportion, and
    each multiplied by itself makes some number, then the products are
    proportional; and, if the original numbers multiplied by the products
    make certain numbers, then the latter are also proportional." *)
Theorem prop_VIII_13 : forall f n, cont_prop f n ->
  cont_prop (fun i => times (f i) (f i)) n /\
  cont_prop (fun i => times (f i) (times (f i) (f i))) n.
Proof.
  intros f n Hc. pose proof (cp_pos f n Hc) as Hf. destruct Hc as [_ Hc]. split; split.
  - intros i Hi. apply times_pos; auto.
  - intros i Hi. now apply duplicate_same, Hc.
  - intros i Hi. repeat apply times_pos; auto.
  - intros i Hi. now apply triplicate_same, Hc.
Qed.
