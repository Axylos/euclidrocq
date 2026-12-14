(** * Numbers/BookVII_05_16.v: the theory of parts, VII.5-16

    VII.5-8 are the distributive laws in Euclid's language of parts; VII.9-10
    alternate parts; VII.11-14 are the first facts about proportional
    numbers; VII.15-16 give commutativity of multiplication.  Up to the
    bridge lemma [times_is_mul] at the end of this file, [lia] is used only
    on additive/order goals in which [times _ _] terms are opaque atoms, and
    for counting (HANDOFF §4.1a, COVERAGE T15). *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04.

(** ** Proposition VII.5 *)

(** "If a number is a part of a number, and another is the same part of
    another, then the sum is also the same part of the sum that the one is
    of the one."  [b = n a] and [d = n c] give [b + d = n (a + c)].
    Euclid's proof: divide [b] into the [n] numbers equal to [a] and [d]
    into the [n] numbers equal to [c], and pair them off -- an induction on
    [n] whose steps are additive rearrangements. *)
Theorem prop_VII_5 : forall n a b c d,
  b = times n a -> d = times n c -> b + d = times n (a + c).
Proof.
  induction n; intros a b c d -> ->; simpl; auto.
  rewrite <- (IHn a (times n a) c (times n c)); auto. lia.
Qed.

(** VII.5 in operational form: multiplying a sum. *)
Lemma times_add_r : forall n a c, times n (a + c) = times n a + times n c.
Proof. intros. symmetry. now apply prop_VII_5. Qed.

(** ** Proposition VII.6 *)

(** "If a number is parts of a number, and another is the same parts of
    another, then the sum is also the same parts of the sum that the one is
    of the one."  Euclid's proof: split each into its parts and apply VII.5
    to the parts. *)
Theorem prop_VII_6 : forall m n x y a b c d,
  a = times m x -> b = times n x -> c = times m y -> d = times n y ->
  a + c = times m (x + y) /\ b + d = times n (x + y).
Proof.
  intros m n x y a b c d Ha Hb Hc Hd. split; now apply prop_VII_5.
Qed.

Corollary prop_VII_6_parts : forall a b c d, same_parts a b c d ->
  same_parts (a + c) (b + d) a b.
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd).
  destruct (prop_VII_6 m n x y a b c d Ha Hb Hc Hd) as [E1 E2].
  exists m, n, (x + y), x. repeat split; auto; lia.
Qed.

(** ** Proposition VII.7 *)

(** "If a number is that part of a number which a subtracted number is of a
    subtracted number, then the remainder is also the same part of the
    remainder that the whole is of the whole."  [b = n a], [d = n c],
    [c <= a] give [b - d = n (a - c)].  Euclid: by VII.5, the remainder
    [a - c] laid down [n] times, together with [d], makes [b]. *)
Theorem prop_VII_7 : forall n a b c d, c <= a ->
  b = times n a -> d = times n c -> b - d = times n (a - c).
Proof.
  intros n a b c d L -> ->.
  pose proof (prop_VII_5 n (a - c) (times n (a - c)) c (times n c) eq_refl eq_refl) as E.
  replace (a - c + c) with a in E by lia. lia.
Qed.

Lemma times_sub_r : forall n a c, c <= a -> times n (a - c) = times n a - times n c.
Proof. intros. symmetry. now apply prop_VII_7. Qed.

(** ** Proposition VII.8 *)

(** "If a number is the same parts of a number that a subtracted number is
    of a subtracted number, then the remainder is also the same parts of the
    remainder that the whole is of the whole."  By VII.7 on the parts. *)
Theorem prop_VII_8 : forall m n x y a b c d, y <= x ->
  a = times m x -> b = times n x -> c = times m y -> d = times n y ->
  a - c = times m (x - y) /\ b - d = times n (x - y).
Proof.
  intros m n x y a b c d L Ha Hb Hc Hd. split; now apply prop_VII_7.
Qed.

(** ** Proposition VII.9 *)

(** The engine of VII.9: [b] consists of [n] numbers each equal to [a],
    [d] of [n] numbers each equal to [c]; if [a] is [m] of the parts [x]
    then each of the [n] pieces of [b] is [m] parts, and by VII.5 (VII.6)
    [b] is [m] times the sum of [n] copies of [x].  The induction on [n] is
    Euclid's "and so on" over the pieces. *)
Lemma times_swap : forall n m x, times n (times m x) = times m (times n x).
Proof.
  induction n; intros m x; simpl.
  - now rewrite times_0_r.
  - rewrite IHn. symmetry. apply times_add_r.
Qed.

(** "If a number is a part of a number, and another is the same part of
    another, then alternately, whatever part or parts the first is of the
    third, the same part, or the same parts, is the second of the fourth."
    [b = n a], [d = n c]; if [a] is [m] parts [x] of which [c] is [k],
    then [b] is [m] parts ([n x]) of which [d] is [k]. *)
Theorem prop_VII_9 : forall n m k x a b c d,
  b = times n a -> d = times n c -> a = times m x -> c = times k x ->
  b = times m (times n x) /\ d = times k (times n x).
Proof.
  intros n m k x a b c d -> -> -> ->. split; apply times_swap.
Qed.

(** VII.9 in the language of Def VII.20.  The common measure of [a] and [c]
    used is the unit (VII.4, relatively prime case); any other choice gives
    the same proportion. *)
Corollary prop_VII_9_prop : forall a b c d, 1 <= a -> 1 <= c ->
  same_part a b c d -> 1 <= b -> proportional a c b d.
Proof.
  intros a b c d Ha Hc (n & Hb & Hd) Hb1.
  apply proportional_iff_same_parts.
  assert (Hn : 1 <= n) by (apply (times_pos_inv_l n a); lia).
  exists a, c, 1, (times n 1).
  destruct (prop_VII_9 n a c 1 a b c d Hb Hd ltac:(now rewrite times_1_r)
              ltac:(now rewrite times_1_r)) as [E1 E2].
  rewrite times_1_r in *. repeat split; auto; rewrite ?times_1_r; lia.
Qed.

(** ** Proposition VII.10 *)

(** "If a number is parts of a number, and another is the same parts of
    another, then alternately, whatever parts or part the first is of the
    third, the same parts or the same part is the second of the fourth."

    Euclid passes through VII.9 twice and then uses, for numbers, the
    transitivity of "the same part or parts" (the analogue of V.11, never
    proved in Book VII; see [proportional_trans] below).  We avoid it here
    by measuring [x] and [y] by the unit and applying the engine of VII.9
    ([times_swap]) directly. *)
Theorem prop_VII_10 : forall a b c d, same_parts a b c d -> proportional a c b d.
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd).
  apply proportional_iff_same_parts.
  exists x, y, (times m 1), (times n 1). rewrite !times_1_r.
  repeat split; auto; subst;
    rewrite <- (times_1_r x) at 1 || rewrite <- (times_1_r y) at 1;
    rewrite times_swap; rewrite !times_1_r; reflexivity.
Qed.

(** ** Proposition VII.11 *)

(** "If a whole is to a whole as a subtracted number is to a subtracted
    number, then the remainder is to the remainder as the whole is to the
    whole."  Euclid: by VII.7 / VII.8. *)
Theorem prop_VII_11 : forall a b c d, proportional a b c d -> c < a ->
  proportional (a - c) (b - d) a b.
Proof.
  intros a b c d H L. apply proportional_iff_same_parts in H.
  apply proportional_iff_same_parts.
  destruct H as (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd).
  assert (y < x) by (apply (times_lt_r_inv m); lia).
  destruct (prop_VII_8 m n x y a b c d ltac:(lia) Ha Hb Hc Hd) as [E1 E2].
  exists m, n, (x - y), x. repeat split; auto; lia.
Qed.

(** ** Proposition VII.12 *)

(** "If any number of numbers are proportional, then one of the antecedents
    is to one of the consequents as the sum of the antecedents is to the sum
    of the consequents."  For two ratios (Euclid's proof treats two); the
    general case follows by repeating it, with [proportional_trans]. *)
Theorem prop_VII_12 : forall a b c d, proportional a b c d ->
  proportional a b (a + c) (b + d).
Proof.
  intros a b c d H. apply proportional_iff_same_parts in H.
  apply proportional_iff_same_parts.
  destruct H as (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd).
  destruct (prop_VII_6 m n x y a b c d Ha Hb Hc Hd) as [E1 E2].
  exists m, n, x, (x + y). repeat split; auto; lia.
Qed.

(** ** Proposition VII.13 *)

(** "If four numbers are proportional, then they are also proportional
    alternately."  Euclid: by VII.9 or VII.10 according as the first is a
    part or parts of the second. *)
Theorem prop_VII_13 : forall a b c d, proportional a b c d -> proportional a c b d.
Proof.
  intros a b c d H. apply proportional_iff_same_parts in H. now apply prop_VII_10.
Qed.

(** ** Facts about number proportion that Euclid uses without proof *)

(** Joyce (VII.10, VII.14, VII.19): Book VII uses the analogues of V.7, V.9
    and V.11 for numbers without proving them.  They are proved here before
    their first use.  Transitivity (V.11) is proved by antenaresis: both
    pairs are reduced together by subtracting the less from the greater,
    VII.7-8 keeping them in the same ratio, until two equal numbers are
    reached (the method of VII.1-2; cf. Book X's definition of ratio). *)

Lemma proportional_pos : forall a b c d, proportional a b c d ->
  1 <= a /\ 1 <= b /\ 1 <= c /\ 1 <= d.
Proof. intros a b c d (H1 & H2 & H3 & H4 & _). auto. Qed.

Lemma sp_sym : forall a b c d, same_parts a b c d -> same_parts c d a b.
Proof.
  intros a b c d (m & n & x & y & ?). exists m, n, y, x. intuition.
Qed.

Lemma sp_inv : forall a b c d, same_parts a b c d -> same_parts b a d c.
Proof.
  intros a b c d (m & n & x & y & ?). exists n, m, x, y. intuition.
Qed.

Lemma sp_lt : forall a b c d, same_parts a b c d -> a < b -> c < d.
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & -> & -> & -> & ->) L.
  apply times_lt_l; auto. eapply times_lt_l_inv; eauto.
Qed.

Lemma sp_eq : forall a b c d, same_parts a b c d -> a = b -> c = d.
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & -> & -> & -> & ->) E.
  apply times_cancel_l in E; [now subst|exact Hx].
Qed.

(** Subtracting the less from the greater keeps the ratio (VII.7-8). *)
Lemma sp_sub : forall a b c d, same_parts a b c d -> a < b ->
  same_parts a (b - a) c (d - c).
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd) L.
  assert (m < n) by (apply (times_lt_l_inv _ _ x); lia).
  exists m, (n - m), x, y. repeat split; auto; try lia; subst; now rewrite times_sub_l by lia.
Qed.

(** Adding back (VII.5-6, counting). *)
Lemma sp_add : forall a b c d, same_parts a b c d -> same_parts a (a + b) c (c + d).
Proof.
  intros a b c d (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd).
  exists m, (m + n), x, y. repeat split; auto; try lia; subst; now rewrite times_add_l.
Qed.

Lemma sp_trans : forall a b c d e f,
  same_parts a b c d -> same_parts c d e f -> same_parts a b e f.
Proof.
  intros a b. remember (a + b) as s eqn:Hs. revert a b Hs.
  induction s as [s IH] using lt_wf_ind. intros a b Hs c d e f H1 H2.
  pose proof (same_parts_pos _ _ _ _ H1) as (Ha & Hb & Hc & Hd).
  pose proof (same_parts_pos _ _ _ _ H2) as (_ & _ & He & Hf).
  destruct (lt_eq_lt_dec a b) as [[L|E]|L].
  - pose proof (sp_lt _ _ _ _ H1 L) as L2. pose proof (sp_lt _ _ _ _ H2 L2) as L3.
    pose proof (IH (a + (b - a)) ltac:(lia) a (b - a) eq_refl c (d - c) e (f - e)
                   (sp_sub _ _ _ _ H1 L) (sp_sub _ _ _ _ H2 L2)) as R.
    apply sp_add in R. now replace (a + (b - a)) with b in R by lia;
      replace (e + (f - e)) with f in R by lia.
  - subst. pose proof (sp_eq _ _ _ _ H1 eq_refl). subst.
    pose proof (sp_eq _ _ _ _ H2 eq_refl). subst.
    exists 1, 1, b, f. rewrite !times_1_l. repeat split; auto.
  - apply sp_inv in H1, H2.
    pose proof (sp_lt _ _ _ _ H1 L) as L2. pose proof (sp_lt _ _ _ _ H2 L2) as L3.
    pose proof (IH (b + (a - b)) ltac:(lia) b (a - b) eq_refl d (c - d) f (e - f)
                   (sp_sub _ _ _ _ H1 L) (sp_sub _ _ _ _ H2 L2)) as R.
    apply sp_add, sp_inv in R. now replace (b + (a - b)) with a in R by lia;
      replace (f + (e - f)) with e in R by lia.
Qed.

(** Analogue of V.11 for numbers (Euclid uses it in VII.14, VII.19, ...). *)
Lemma proportional_trans : forall a b c d e f,
  proportional a b c d -> proportional c d e f -> proportional a b e f.
Proof.
  intros a b c d e f H1 H2. rewrite proportional_iff_same_parts in *. eapply sp_trans; eauto.
Qed.

Lemma proportional_sym : forall a b c d, proportional a b c d -> proportional c d a b.
Proof. intros. rewrite proportional_iff_same_parts in *. now apply sp_sym. Qed.

(** Inversion (analogue of V.7 Cor.). *)
Lemma proportional_inv : forall a b c d, proportional a b c d -> proportional b a d c.
Proof. intros. rewrite proportional_iff_same_parts in *. now apply sp_inv. Qed.

Lemma proportional_refl : forall a b, 1 <= a -> 1 <= b -> proportional a b a b.
Proof.
  intros a b Ha Hb. apply proportional_iff_same_parts.
  exists a, b, 1, 1. rewrite !times_1_r. repeat split; auto.
Qed.

(** Analogue of V.9: numbers having the same ratio to the same number are
    equal (stated for the second term). *)
Lemma proportional_same_first : forall g e f, proportional g e g f -> e = f.
Proof.
  intros g e f H. apply proportional_iff_same_parts in H.
  destruct H as (m & n & x & y & Hm & Hn & Hx & Hy & Ha & Hb & Hc & Hd).
  assert (x = y) by (apply (times_cancel_r m); auto; lia). subst. lia.
Qed.

(** ** Proposition VII.14 *)

(** "If there are any number of numbers, and others equal to them in
    multitude, which taken two and two together are in the same ratio, then
    they are also in the same ratio ex aequali."  For three and three.
    Euclid: alternately [a : d = b : e] and [b : e = c : f] (VII.13), so
    [a : d = c : f] (V.11 analogue, [proportional_trans]), and alternately
    [a : c = d : f]. *)
Theorem prop_VII_14 : forall a b c d e f,
  proportional a b d e -> proportional b c e f -> proportional a c d f.
Proof.
  intros a b c d e f H1 H2.
  apply prop_VII_13. apply prop_VII_13 in H1, H2.
  eapply proportional_trans; eauto.
Qed.

(** ** Proposition VII.15 *)

(** "If a unit measures any number, and another number measures any other
    number the same number of times, then alternately the unit measures the
    third number the same number of times that the second measures the
    fourth."  The unit measures [a] [a] times ([a = times a 1]); [b]
    measures [c] [a] times ([c = times a b]); then the unit measures [b] as
    many times as [a] measures [c]: [c = times b a].  Euclid: by VII.9. *)
Theorem prop_VII_15 : forall a b c, c = times a b -> c = times b a.
Proof.
  intros a b c Hc.
  destruct (prop_VII_9 a 1 b 1 1 a b c (eq_sym (times_1_r a)) Hc
              (eq_sym (times_1_r 1)) (eq_sym (times_1_r b))) as [_ E].
  now rewrite times_1_r in E.
Qed.

(** ** Proposition VII.16 *)

(** "If two numbers multiplied by one another make certain numbers, then
    the numbers so produced equal one another."  [a b = b a].  Euclid: by
    Def VII.15 and VII.15. *)
Theorem prop_VII_16 : forall a b, times a b = times b a.
Proof. intros a b. now apply prop_VII_15. Qed.

(** ** Bridge to library arithmetic *)

(** At this point Euclid's multiplication has been shown to satisfy
    - commutativity: [prop_VII_16];
    - distributivity over sums: [times_add_r] (VII.5) and [times_add_l]
      (counting), and over differences: [times_sub_r] (VII.7),
      [times_sub_l];
    - associativity: [times_times_count] (multiple of a multiple), together
      with VII.16;
    - units: [times_1_l], [times_1_r].
    These are the semiring laws that [ring], [nia] and [lia] use for [*].
    Since [times] is also literally the recursion defining [Nat.mul], we
    record the identification.  **From here on (VII.17 onward), [Nat.mul],
    [lia], [nia] and [ring] may be used on numbers**, justified by VII.5,
    VII.7 and VII.16 (HANDOFF §4.1a, row "Nat.mul_comm").  Library gcd,
    divisibility and prime lemmas remain unused throughout. *)
Lemma times_is_mul : forall a b, times a b = a * b.
Proof. induction a; intros; simpl; auto. Qed.

(** Replace Euclid's [times] by [*] everywhere (allowed only after this
    point, see above). *)
Ltac to_mul := repeat match goal with
  | H : context [times ?a ?b] |- _ => rewrite (times_is_mul a b) in H
  | |- context [times ?a ?b] => rewrite (times_is_mul a b)
  end.
