(** * Numbers/BookVII_17_22.v: products in proportion, VII.19, least numbers

    Library arithmetic ([Nat.mul], [lia], [nia]) is allowed from here on,
    by the bridge [times_is_mul] (end of BookVII_05_16.v), justified by
    VII.5, VII.7 and VII.16.  Proportion is still Def VII.20 (part/parts);
    the cross-multiplication criterion is VII.19, proved here Euclid's way. *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16.

(** ** Proposition VII.17 *)

(** "If a number multiplied by two numbers makes certain numbers, then the
    numbers so produced have the same ratio as the numbers multiplied."
    [b : c = a b : a c].  Euclid: the unit measures [a] as many times as
    [b] measures [a b] (Def VII.15, VII.15), so [b] is the same part of [a b]
    as the unit is of [a], and likewise [c] of [a c]; so [b : ab = c : ac]
    and alternately (VII.13).  In part/parts form: [b], [c] are [b] and [c]
    units, and [a b], [a c] are [b] and [c] copies of [a] (VII.16). *)
Theorem prop_VII_17 : forall a b c, 1 <= a -> 1 <= b -> 1 <= c ->
  proportional b c (times a b) (times a c).
Proof.
  intros a b c Ha Hb Hc. apply proportional_iff_same_parts.
  exists b, c, 1, a. rewrite !times_1_r, (prop_VII_16 a b), (prop_VII_16 a c).
  repeat split; auto.
Qed.

(** ** Proposition VII.18 *)

(** "If two numbers multiplied by any number make certain numbers, then the
    numbers so produced have the same ratio as the multipliers."
    [b : c = b a : c a].  Euclid: [b a = a b], [c a = a c] (VII.16), then
    VII.17. *)
Theorem prop_VII_18 : forall a b c, 1 <= a -> 1 <= b -> 1 <= c ->
  proportional b c (times b a) (times c a).
Proof.
  intros a b c Ha Hb Hc. rewrite (prop_VII_16 b a), (prop_VII_16 c a).
  now apply prop_VII_17.
Qed.

(** ** Proposition VII.19 *)

(** "If four numbers are proportional, then the number produced from the
    first and fourth equals the number produced from the second and third;
    and, if the number produced from the first and fourth equals that
    produced from the second and third, then the four numbers are
    proportional."  Euclid's proof, with [g = a c], [e = a d], [f = b c]:
    [c : d = g : e] (VII.17), [a : b = g : f] (VII.18).  It uses the
    analogues of V.11 ([proportional_trans]), V.9
    ([proportional_same_first]) and V.7 for numbers, which Book VII never
    proves (Joyce); they are proved in BookVII_05_16.v. *)
Theorem prop_VII_19 : forall a b c d, 1 <= a -> 1 <= b -> 1 <= c -> 1 <= d ->
  (proportional a b c d <-> times a d = times b c).
Proof.
  intros a b c d Ha Hb Hc Hd.
  pose proof (prop_VII_17 a c d Ha Hc Hd) as H17.       (* c : d = g : e *)
  pose proof (prop_VII_18 c a b Hc Ha Hb) as H18.       (* a : b = g : f *)
  split.
  - intros H. (* a : b = c : d = g : e, and a : b = g : f, so g : e = g : f *)
    assert (E1 : proportional (times a c) (times a d) (times a c) (times b c)).
    { eapply proportional_trans; [apply proportional_sym; eapply proportional_trans; eauto|].
      exact H18. }
    now apply proportional_same_first in E1.
  - intros E. (* e = f: so c : d = g : e = g : f = a : b *)
    rewrite E in H17. apply proportional_sym.
    eapply proportional_trans; [exact H17|]. now apply proportional_sym.
Qed.

(** VII.19 in library notation (available after the bridge). *)
Corollary proportional_cross : forall a b c d, 1 <= a -> 1 <= b -> 1 <= c -> 1 <= d ->
  (proportional a b c d <-> a * d = b * c).
Proof. intros. rewrite <- !times_is_mul. now apply prop_VII_19. Qed.

(** ** Least numbers in a ratio *)

(** "The least numbers of those which have the same ratio with them." *)
Definition least_in_ratio (a b : nat) : Prop :=
  1 <= a /\ 1 <= b /\ forall c d, proportional c d a b -> a <= c /\ b <= d.

(** ** Proposition VII.20 *)

(** "The least numbers of those which have the same ratio with them measure
    those which have the same ratio the same number of times, the greater
    the greater and the less the less."

    Euclid argues that [a] cannot be "parts" of [c], since then [b] would
    be the same parts of [d] and one of the parts of [c] and of [d] would be
    smaller numbers in the ratio.  That step presupposes that "the same
    parts" can be read off with the same denominator from both pairs, which
    Book VII never shows.  We instead subtract [a, b] from [c, d] as often
    as possible, VII.11 keeping the remainders in the ratio; leastness rules
    out a remainder less than [a]. *)
Theorem prop_VII_20 : forall a b c d, least_in_ratio a b -> proportional c d a b ->
  exists k, c = times k a /\ d = times k b.
Proof.
  intros a b c. induction c as [c IH] using lt_wf_ind. intros d Hl H.
  destruct Hl as (Ha & Hb & Hl). destruct (Hl c d H) as [Lc Ld].
  pose proof (proportional_pos _ _ _ _ H) as (Hc & Hd & _ & _).
  pose proof (proj1 (proportional_cross c d a b Hc Hd Ha Hb) H) as X.
  destruct (Nat.eq_dec c a) as [E|E].
  - subst. exists 1. rewrite !times_1_l. split; auto.
    rewrite (Nat.mul_comm d a) in X. apply Nat.mul_cancel_l in X; lia.
  - assert (d <> b).
    { intro Edb. rewrite Edb, (Nat.mul_comm b a) in X. apply Nat.mul_cancel_r in X; lia. }
    assert (H11 : proportional (c - a) (d - b) c d)
      by (apply prop_VII_11; [exact H|lia]).
    assert (H' : proportional (c - a) (d - b) a b) by (eapply proportional_trans; eauto).
    destruct (IH (c - a) ltac:(lia) (d - b) (conj Ha (conj Hb Hl)) H') as (k & Ek & Ek').
    exists (S k). simpl. lia.
Qed.

(** ** Proposition VII.21 *)

Lemma rel_prime_sym : forall a b, rel_prime a b -> rel_prime b a.
Proof. intros a b H d H1 H2. now apply H. Qed.

(** Relatively prime numbers measure every pair in their ratio the same
    number of times.  Proof by antenaresis: subtract the less from the
    greater in both pairs together (VII.7-8 keep the ratio, and a common
    measure of the new pair measures the old), until the relatively prime
    pair reaches unit : unit. *)
Lemma rel_prime_measures_ratio : forall a b c d, rel_prime a b ->
  proportional c d a b -> exists k, c = times k a /\ d = times k b.
Proof.
  intros a b. remember (a + b) as s eqn:Hs. revert a b Hs.
  induction s as [s IH] using lt_wf_ind. intros a b Hs c d Hr H.
  pose proof (proportional_pos _ _ _ _ H) as (Hc & Hd & Ha & Hb).
  apply proportional_iff_same_parts in H.
  destruct (lt_eq_lt_dec a b) as [[L|E]|L].
  - apply sp_sym in H. pose proof (sp_lt _ _ _ _ H L) as L2.
    pose proof (sp_sym _ _ _ _ (sp_sub _ _ _ _ H L)) as H'.
    assert (Hr' : rel_prime a (b - a)).
    { intros e He1 He2. apply Hr; auto. replace b with (a + (b - a)) by lia.
      now apply measures_add. }
    destruct (IH (a + (b - a)) ltac:(lia) a (b - a) eq_refl c (d - c) Hr'
                (proj2 (proportional_iff_same_parts _ _ _ _) H')) as (k & E1 & E2).
    exists k. rewrite !times_is_mul in E1, E2 |- *. split; [auto|].
    assert (k * a <= k * b) by (apply Nat.mul_le_mono_l; lia).
    rewrite Nat.mul_sub_distr_l in E2. rewrite ?times_is_mul. lia.
  - subst. assert (b = 1) by (apply Hr; apply measures_refl). subst.
    assert (c = d) by (apply sp_sym in H; eapply sp_eq; eauto). subst.
    exists d. now rewrite times_1_r.
  - apply sp_inv, sp_sym in H. pose proof (sp_lt _ _ _ _ H L) as L2.
    pose proof (sp_sym _ _ _ _ (sp_sub _ _ _ _ H L)) as H'.
    assert (Hr' : rel_prime b (a - b)).
    { intros e He1 He2. apply Hr; auto. replace a with (b + (a - b)) by lia.
      now apply measures_add. }
    destruct (IH (b + (a - b)) ltac:(lia) b (a - b) eq_refl d (c - d) Hr'
                (proj2 (proportional_iff_same_parts _ _ _ _) H')) as (k & E1 & E2).
    exists k. rewrite !times_is_mul in E1, E2 |- *. split; [|auto].
    assert (k * b <= k * a) by (apply Nat.mul_le_mono_l; lia).
    rewrite Nat.mul_sub_distr_l in E2. rewrite ?times_is_mul. lia.
Qed.

(** "Numbers relatively prime to one another are the least of those which
    have the same ratio with them."

    Gap repaired: Euclid supposes smaller numbers [c, d] in the ratio and
    applies VII.20 to them, but VII.20 is about the *least* numbers, which
    [c, d] are not known to be (nor are least numbers yet known to exist;
    that is VII.33).  [rel_prime_measures_ratio] gives the needed fact
    directly: [a, b] measure [c, d] the same number of times, so
    [a <= c]. *)
Theorem prop_VII_21 : forall a b, 1 <= a -> 1 <= b -> rel_prime a b -> least_in_ratio a b.
Proof.
  intros a b Ha Hb Hr. split; [auto|split; [auto|]].
  intros c d H. pose proof (proportional_pos _ _ _ _ H) as (Hc & Hd & _).
  destruct (rel_prime_measures_ratio a b c d Hr H) as (k & -> & ->).
  to_mul. destruct k; simpl in *; lia.
Qed.

(** ** Proposition VII.22 *)

(** "The least numbers of those which have the same ratio with them are
    relatively prime to one another."  Euclid: if a number [e] measured
    both, [a = f e], [b = g e], then [e f = a], [e g = b] (VII.16), so
    [f : g = a : b] (VII.17) with [f < a], against leastness. *)
Theorem prop_VII_22 : forall a b, least_in_ratio a b -> rel_prime a b.
Proof.
  intros a b (Ha & Hb & Hl) e [f Hf] [g Hg].
  assert (He : 1 <= e) by (apply (times_pos_inv_r f); lia).
  assert (1 <= f) by (apply (times_pos_inv_l f e); lia).
  assert (1 <= g) by (apply (times_pos_inv_l g e); lia).
  rewrite (prop_VII_16 f e) in Hf. rewrite (prop_VII_16 g e) in Hg.
  pose proof (prop_VII_17 e f g He ltac:(auto) ltac:(auto)) as P.
  rewrite <- Hf, <- Hg in P. destruct (Hl f g P) as [L _].
  to_mul. destruct e as [|[|e]]; [lia|reflexivity|nia].
Qed.
