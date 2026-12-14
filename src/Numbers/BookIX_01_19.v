(** * Numbers/BookIX_01_19.v: squares and cubes as products, numbers in
    continued proportion from a unit, primes measuring them, third and
    fourth proportionals, IX.1-19 (IX.13 in general; the double case is in
    BookIX.v)

    Library arithmetic is allowed (bridge [times_is_mul], BookVII_05_16.v);
    ratios are Def VII.20, passed to products only through VII.19.  No
    library gcd, divisibility or prime lemma is used.

    "As many numbers as we please beginning from a unit in continued
    proportion" are [g 0 = 1, g 1, ..., g n] with [cont_prop g n]
    (BookVIII_01_13.v); the number after the unit, [g 1], is a number
    ([2 <= g 1]).

    Notes on Euclid's proofs:
    - IX.12: Euclid argues by contradiction through VII.29, VII.19-20 and
      IX.11, descending through the terms; the same descent is an induction
      with VII.30 (which Euclid's argument re-proves inline).
    - IX.13: Euclid's proof (via IX.12, IX.11, VII.30) is arranged here as
      an induction on the number of terms, as for the double sequence in
      BookIX.v.
    - IX.18-19: Euclid's case analyses are incomplete (Heath: IX.19's text
      treats cases wrongly, and IX.18-19 really turn on "the first measures
      the product of the second and third"); we prove that criterion, which
      is the content of both, from VII.19. *)

From Coq Require Import Arith Lia List.
Import ListNotations.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32 Numbers.BookVII_33_39
  Numbers.BookVIII_01_13 Numbers.BookVIII Numbers.BookVIII_18_27 Numbers.BookIX.

(** ** Propositions IX.1-2 *)

(** "If two similar plane numbers multiplied by one another make some
    number, then the product is square."  Euclid: [x x : x y = x : y]
    (VII.17); one mean falls between [x, y] (VIII.18), so one falls between
    [x x] and [x y] (VIII.8); [x x] is square, so [x y] is (VIII.22). *)
Theorem prop_IX_1 : forall x y c d e f, sim_plane x y c d e f -> 2 <= x ->
  square (times x y).
Proof.
  intros x y c d e f S Hx. destruct (prop_VIII_18 x y c d e f S) as [M _].
  pose proof (proportional_pos _ _ _ _ M) as (_ & _ & _ & Hy).
  pose proof (prop_VII_17 x x y ltac:(lia) ltac:(lia) Hy) as P.
  destruct (prop_VIII_8 _ 2 _ _ (cp3 _ _ _ M) ltac:(lia) P) as (g & Hg & G0 & G2 & _).
  pose proof (cp3_inv g Hg) as Q. rewrite G0, G2 in Q.
  apply (prop_VIII_22 _ _ _ Q); [exists x; auto|]. to_mul. nia.
Qed.

Corollary prop_IX_1_similar : forall x y, similar_plane x y -> square (times x y).
Proof.
  intros x y H. destruct (similar_plane_sim x y H) as (c & d & e & f & S).
  apply (prop_IX_1 x y c d e f S). destruct H as (a & b & a1 & b1 & Ha & Hb & _ & _ & -> & _).
  to_mul. nia.
Qed.

(** "If two numbers multiplied by one another make a square number, then
    they are similar plane numbers."  Euclid: [x x : x y = x : y] (VII.17);
    one mean falls between the squares [x x] and [x y] (VIII.11), so one
    falls between [x] and [y] (VIII.8), and they are similar plane numbers
    (VIII.20). *)
Theorem prop_IX_2 : forall x y, 1 <= x -> 1 <= y -> square (times x y) ->
  exists c d e f, sim_plane x y c d e f.
Proof.
  intros x y Hx Hy (t & Ht & E).
  destruct (prop_VIII_11 x t Hx ltac:(lia)) as [M _].
  pose proof (prop_VII_17 x x y Hx Hx Hy) as P. rewrite E in P.
  destruct (prop_VIII_8 _ 2 _ _ (cp3 _ _ _ M) ltac:(lia) (proportional_sym _ _ _ _ P))
    as (g & Hg & G0 & G2 & _).
  pose proof (cp3_inv g Hg) as Q. rewrite G0, G2 in Q.
  exact (prop_VIII_20 _ _ _ Q).
Qed.

(** ** Propositions IX.3-6 *)

(** "If a cubic number multiplied by itself makes some number, then the
    product is a cube."  Euclid shows [1, s, s s, a] and [s s, a, a a]
    carry the same ratios, so that [a a] is the cube of [s s] (VII.15-17);
    that is the computation below. *)
Theorem prop_IX_3 : forall a, cube a -> cube (times a a).
Proof.
  intros a (s & Hs & ->). exists (times s s). split; [to_mul; nia|]. to_mul. ring.
Qed.

(** "If a cubic number multiplied by a cubic number makes some number, then
    the product is a cube."  Euclid: [a a] is a cube (IX.3), and
    [a a : a b = a : b] (VII.17), the ratio of a cube to a cube; so [a b]
    is a cube (VIII.25). *)
Theorem prop_IX_4 : forall a b, cube a -> cube b -> cube (times a b).
Proof.
  intros a b Ca Cb. pose proof (prop_IX_3 a Ca) as Caa.
  pose proof Ca as (s & Hs & Ea). pose proof Cb as (t & Ht & Eb).
  assert (Ha : 2 <= a) by (rewrite Ea; to_mul; nia).
  assert (Hb : 2 <= b) by (rewrite Eb; to_mul; nia).
  pose proof (prop_VII_17 a a b ltac:(lia) ltac:(lia) ltac:(lia)) as P.
  rewrite Ea in P at 1. rewrite Eb in P at 1.
  apply (prop_VIII_25 (times a a) (times a b) s t); try lia.
  - now apply proportional_sym.
  - exact Caa.
  - to_mul. nia.
Qed.

(** "If a cubic number multiplied by any number makes a cubic number, then
    the multiplied number is also cubic."  Euclid: [a a] is a cube (IX.3)
    and [a a : a b = a : b] (VII.17), so [a : b] is the ratio of a cube to
    a cube, and [a] is a cube, so [b] is (VIII.25). *)
Theorem prop_IX_5 : forall a b, cube a -> cube (times a b) -> 2 <= b -> cube b.
Proof.
  intros a b Ca Cab Hb. pose proof (prop_IX_3 a Ca) as (s & Hs & Es).
  pose proof Cab as (t & Ht & Et).
  assert (Ha : 2 <= a) by (destruct Ca as (u & Hu & ->); to_mul; nia).
  pose proof (prop_VII_17 a a b ltac:(lia) ltac:(lia) ltac:(lia)) as P.
  rewrite Es in P at 1. rewrite Et in P at 1.
  exact (prop_VIII_25 a b s t ltac:(lia) ltac:(lia) P Ca Hb).
Qed.

(** "If a number multiplied by itself makes a cubic number, then it itself
    is also cubic."  Euclid: with [b = a a] and [c = a b], [a : b = b : c]
    (VII.17); [b, c] are cubes, so two means fall between them (VIII.12),
    and so between [a] and [b] (VIII.8); [b] is a cube, so [a] is
    (VIII.23, read from [b] back to [a]). *)
Theorem prop_IX_6 : forall a, 2 <= a -> cube (times a a) -> cube a.
Proof.
  intros a Ha (s & Hs & Eb).
  set (b := times a a) in *.
  assert (Hb : 1 <= b) by (subst b; to_mul; nia).
  pose proof (prop_VII_17 a a b ltac:(lia) ltac:(lia) Hb) as P.   (* a : b = b : a b *)
  fold b in P.
  destruct (prop_VIII_12 s a ltac:(lia) ltac:(lia)) as [C _].
  assert (P' : proportional (times s (times s s)) (times a (times a a)) a b).
  { rewrite <- Eb. replace (times a (times a a)) with (times a b) by (subst b; reflexivity).
    now apply proportional_sym. }
  destruct (prop_VIII_8 _ 3 a b C ltac:(lia) P') as (g & Hg & G0 & G3 & _).
  destruct (cp4_inv g Hg) as [Q1 Q2]. rewrite G0 in Q1. rewrite G3 in Q2.
  (* read backwards: b, g 2, g 1, a *)
  apply (prop_VIII_23 b (g 2) (g 1) a).
  - apply proportional_sym, proportional_inv. exact Q2.
  - apply proportional_sym, proportional_inv. exact Q1.
  - exists s. auto.
  - exact Ha.
Qed.

(** ** Proposition IX.7 *)

(** "If a composite number multiplied by any number makes some number, then
    the product is solid."  Euclid: [a = d e] (Def VII.13), so
    [a b = b (d e)]. *)
Theorem prop_IX_7 : forall a b, composite a -> 2 <= b -> solid (times a b).
Proof.
  intros a b (d & Hd & Lt & [k Hk]) Hb.
  assert (2 <= k) by (destruct k as [|[|k]]; simpl in Hk; [lia|lia|lia]).
  exists k, d, b. repeat split; auto. rewrite Hk. to_mul. ring.
Qed.

(** ** Propositions IX.8-10 *)

Lemma from_unit_ge2 : forall g n, cont_prop g n -> g 0 = 1 -> 2 <= g 1 ->
  forall i, 1 <= i -> i <= n -> 2 <= g i.
Proof.
  intros g n Hc H0 H1 i Hi Hin. rewrite (cp_from_unit g n Hc H0 ltac:(lia) i Hin).
  destruct i as [|i]; [lia|]. rewrite Nat.pow_succ_r'. pose proof (pow_pos (g 1) i). nia.
Qed.

Lemma from_unit_2 : forall g n, cont_prop g n -> g 0 = 1 -> 2 <= n ->
  g 2 = times (g 1) (g 1).
Proof.
  intros g n Hc H0 Hn. rewrite (cp_from_unit g n Hc H0 ltac:(lia) 2 Hn). to_mul. simpl. ring.
Qed.

(** Places are counted: each place is even or odd (Def VII.6-7), and is
    three times some count plus at most two (repeated subtraction). *)
Lemma place_parity : forall i, (exists h, i = h + h) \/ (exists h, i = h + h + 1).
Proof.
  induction i as [|i [[h E]|[h E]]]; [left; exists 0; lia|right; exists h; lia|left; exists (S h); lia].
Qed.

Lemma place_mod3 : forall i, exists j r, i = 3 * j + r /\ r < 3.
Proof.
  induction i as [|i (j & r & E & R)]; [exists 0, 0; lia|].
  destruct (Nat.eq_dec r 2) as [->|N]; [exists (S j), 0; lia|exists j, (S r); lia].
Qed.

Lemma cp_step : forall g n i, cont_prop g n -> S (S i) <= n ->
  proportional (g i) (g (S i)) (g (S i)) (g (S (S i))).
Proof. intros g n i [_ H] Hi. now apply H. Qed.

(** "If as many numbers as we please beginning from a unit are in continued
    proportion, then the third from the unit is square as are also those
    which successively leave out one, the fourth is cubic as are also all
    those which leave out two, and the seventh is at once cubic and square
    as are also those which leave out five."  Euclid: the third is [a a]
    (unit : a = a : third); then VIII.22 repeatedly; the fourth is [a a a],
    then VIII.23 repeatedly. *)
Theorem prop_IX_8 : forall g n, cont_prop g n -> g 0 = 1 -> 2 <= g 1 ->
  (forall i, 1 <= i -> 2 * i <= n -> square (g (2 * i))) /\
  (forall i, 1 <= i -> 3 * i <= n -> cube (g (3 * i))) /\
  (forall i, 1 <= i -> 6 * i <= n -> square (g (6 * i)) /\ cube (g (6 * i))).
Proof.
  intros g n Hc H0 H1. pose proof (from_unit_ge2 g n Hc H0 H1) as G2.
  assert (Sq : forall i, 1 <= i -> 2 * i <= n -> square (g (2 * i))).
  { induction i as [|i IH]; intros Hi Hin; [lia|].
    destruct (Nat.eq_dec i 0) as [->|Ei].
    - exists (g 1). split; auto. apply (from_unit_2 g n); auto.
    - replace (2 * S i) with (S (S (2 * i))) in * by lia.
      apply (prop_VIII_22 (g (2 * i)) (g (S (2 * i)))); [apply (cp_step g n _ Hc); lia|apply IH; lia|apply G2; lia]. }
  assert (Cu : forall i, 1 <= i -> 3 * i <= n -> cube (g (3 * i))).
  { induction i as [|i IH]; intros Hi Hin; [lia|].
    destruct (Nat.eq_dec i 0) as [->|Ei].
    - exists (g 1). split; auto. change (3 * 1) with 3 in *. rewrite (cp_from_unit g n Hc H0 ltac:(lia) 3) by lia.
      to_mul. simpl. ring.
    - replace (3 * S i) with (S (S (S (3 * i)))) in * by lia.
      apply (prop_VIII_23 (g (3 * i)) (g (S (3 * i))) (g (S (S (3 * i)))));
        [apply (cp_step g n _ Hc); lia|apply (cp_step g n _ Hc); lia|apply IH; lia|apply G2; lia]. }
  split; [exact Sq|split; [exact Cu|]].
  intros i Hi Hin. split.
  - replace (6 * i) with (2 * (3 * i)) by lia. apply Sq; lia.
  - replace (6 * i) with (3 * (2 * i)) by lia. apply Cu; lia.
Qed.

(** "If as many numbers as we please beginning from a unit are in continued
    proportion, and the number after the unit is square, then all the rest
    are also square; and, if the number after the unit is cubic, then all
    the rest are also cubic."  Euclid: the next is [a a], square (and a
    cube by IX.3); the next [a (a a)] is a cube (IX.4); then VIII.22
    (VIII.23) repeatedly. *)
Theorem prop_IX_9 : forall g n, cont_prop g n -> g 0 = 1 ->
  (square (g 1) -> forall i, 1 <= i -> i <= n -> square (g i)) /\
  (cube (g 1) -> forall i, 1 <= i -> i <= n -> cube (g i)).
Proof.
  intros g n Hc H0. split.
  - intros S1. assert (H1 : 2 <= g 1) by (destruct S1 as (s & Hs & ->); to_mul; nia).
    pose proof (from_unit_ge2 g n Hc H0 H1) as G2.
    induction i as [i IH] using lt_wf_ind. intros Hi Hin.
    destruct (Nat.eq_dec i 1) as [->|E1]; [exact S1|].
    destruct (Nat.eq_dec i 2) as [->|E2].
    + exists (g 1). split; auto. apply (from_unit_2 g n); auto.
    + replace i with (S (S (i - 2))) in * by lia.
      apply (prop_VIII_22 (g (i - 2)) (g (S (i - 2)))); [apply (cp_step g n _ Hc); lia|apply IH; lia|apply G2; lia].
  - intros C1. assert (H1 : 2 <= g 1) by (destruct C1 as (s & Hs & ->); to_mul; nia).
    pose proof (from_unit_ge2 g n Hc H0 H1) as G2.
    induction i as [i IH] using lt_wf_ind. intros Hi Hin.
    destruct (Nat.eq_dec i 1) as [->|E1]; [exact C1|].
    assert (C2 : 2 <= n -> cube (g 2)).
    { intros Hn. rewrite (from_unit_2 g n Hc H0 Hn). now apply prop_IX_3. }
    destruct (Nat.eq_dec i 2) as [->|E2]; [now apply C2|].
    destruct (Nat.eq_dec i 3) as [->|E3].
    + replace (g 3) with (times (g 1) (g 2)).
      * apply prop_IX_4; auto. apply C2. lia.
      * rewrite (from_unit_2 g n Hc H0 ltac:(lia)), (cp_from_unit g n Hc H0 ltac:(lia) 3 Hin).
        to_mul. simpl. ring.
    + replace i with (S (S (S (i - 3)))) in * by lia.
      apply (prop_VIII_23 (g (i - 3)) (g (S (i - 3))) (g (S (S (i - 3)))));
        [apply (cp_step g n _ Hc); lia|apply (cp_step g n _ Hc); lia|apply IH; lia|apply G2; lia].
Qed.

(** "If as many numbers as we please beginning from a unit are in continued
    proportion, and the number after the unit is not square, then neither
    is any other square except the third from the unit and all those which
    leave out one; and, if the number after the unit is not cubic, then
    neither is any other cubic except the fourth from the unit and all
    those which leave out two."  Euclid: if a number in an odd place were
    square, then, with the square before it (IX.8), the ratio of the third
    to the second (the same as theirs) would be that of a square to a
    square, and the third is square, so the second would be (VIII.24).
    Likewise for cubes (VIII.25), using IX.6 for the third. *)
Theorem prop_IX_10 : forall g n, cont_prop g n -> g 0 = 1 -> 2 <= g 1 ->
  (~ square (g 1) -> forall i, 1 <= i -> i <= n -> (square (g i) <-> even i)) /\
  (~ cube (g 1) -> forall i, 1 <= i -> i <= n -> (cube (g i) <-> measures 3 i)).
Proof.
  intros g n Hc H0 H1. destruct (prop_IX_8 g n Hc H0 H1) as (Sq & Cu & _).
  pose proof (cp_from_unit g n Hc H0) as Pw. set (p := g 1) in *.
  split.
  - intros N i Hi Hin. split.
    + intros Si. destruct (place_parity i) as [[h Eh]|[h Eh]]; [exists h; lia|exfalso].
      destruct (Nat.eq_dec h 0) as [->|Eh0].
      * replace i with 1 in Si by lia. exact (N Si).
      * (* g (2h) is square; g (2h+1) : g (2h) = g 2 : g 1 *)
        destruct (Sq h ltac:(lia) ltac:(lia)) as (u & Hu & Eu).
        destruct Si as (t & Ht & Et).
        apply N. apply (prop_VIII_24 (g 2) p t u); try lia.
        -- rewrite <- Et, <- Eu. apply cross_prop.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 2). lia.
           ++ lia.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 i). lia.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 (2 * h)). lia.
           ++ subst i. replace (h + h + 1) with (2 * h + 1) by lia. rewrite !Pw by lia. rewrite Nat.pow_add_r. simpl. ring.
        -- exists p. split; auto. apply (from_unit_2 g n); auto. lia.
    + intros [h Eh]. replace i with (2 * h) by lia. apply Sq; lia.
  - intros N i Hi Hin. split.
    + intros Ci. destruct (measures_dec 3 i) as [Y|M3]; auto. exfalso.
      assert (Ex : exists j r, i = 3 * j + r /\ (r = 1 \/ r = 2)).
      { destruct (place_mod3 i) as (j & r & Ei & Hr). exists j, r. split; auto.
        destruct (Nat.eq_dec r 0) as [->|E0]; [|lia].
        exfalso. apply M3. exists j. to_mul. lia. }
      destruct Ex as (j & r & Ei & Hr).
      assert (Cg2 : 2 <= n -> cube (g 2) -> cube p).
      { intros Hn C2. rewrite (from_unit_2 g n Hc H0 Hn) in C2. now apply prop_IX_6. }
      destruct (Nat.eq_dec j 0) as [->|Ej0].
      * destruct Hr as [->| ->]; simpl in Ei; subst i; [exact (N Ci)|].
        exact (N (Cg2 Hin Ci)).
      * destruct (Cu j ltac:(lia) ltac:(lia)) as (u & Hu & Eu).
        destruct Ci as (t & Ht & Et).
        assert (G3 : cube (g 3)).
        { exists p. split; auto. rewrite (Pw ltac:(lia) 3) by lia. to_mul. simpl. ring. }
        destruct Hr as [->| ->].
        -- (* g (3j+1) : g (3j) = g 3 : g 2, so g 2 would be a cube *)
           apply N, Cg2; [lia|].
           apply (prop_VIII_25 (g 3) (g 2) t u); try lia; auto.
           ++ rewrite <- Et, <- Eu. apply cross_prop.
              ** pose proof (from_unit_ge2 g n Hc H0 H1 3). lia.
              ** pose proof (from_unit_ge2 g n Hc H0 H1 2). lia.
              ** pose proof (from_unit_ge2 g n Hc H0 H1 i). lia.
              ** pose proof (from_unit_ge2 g n Hc H0 H1 (3 * j)). lia.
              ** rewrite !Pw by lia. subst i. rewrite Nat.pow_add_r. simpl. ring.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 2). lia.
        -- (* g (3j+2) : g (3j) = g 3 : g 1, so g 1 would be a cube *)
           apply N. apply (prop_VIII_25 (g 3) p t u); try lia; auto.
           rewrite <- Et, <- Eu. apply cross_prop.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 3). lia.
           ++ lia.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 i). lia.
           ++ pose proof (from_unit_ge2 g n Hc H0 H1 (3 * j)). lia.
           ++ rewrite !Pw by lia. subst i. rewrite Nat.pow_add_r. simpl. ring.
    + intros [h Eh]. to_mul. replace i with (3 * h) by lia. apply Cu; lia.
Qed.

(** ** Proposition IX.11 *)

(** "If as many numbers as we please beginning from a unit are in continued
    proportion, then the less measures the greater according to some one
    of the numbers which appear among the proportional numbers."  Corollary:
    the measuring number has the same place from the unit as the number
    according to which it measures has from the measured number, backwards.
    Euclid: ex aequali the unit is to [g (j-i)] as [g i] is to [g j]
    (VII.14), so the unit measures [g (j-i)] as [g i] measures [g j]
    (Def VII.20). *)
Theorem prop_IX_11 : forall g n, cont_prop g n -> g 0 = 1 ->
  forall i j, i <= j -> j <= n -> g j = times (g (j - i)) (g i) /\ measures (g i) (g j).
Proof.
  intros g n Hc H0 i j Hij Hj.
  assert (E : g j = times (g (j - i)) (g i)).
  { destruct (Nat.eq_dec i j) as [<-|Ne].
    - rewrite Nat.sub_diag, H0, times_1_l. reflexivity.
    - assert (S1 : same_ratios g (fun t => g (i + t)) (j - i)).
      { intros t Ht. eapply proportional_trans; [apply proportional_sym, (cp_first_ratio g n Hc); lia|].
        replace (i + S t) with (S (i + t)) by lia. apply (cp_first_ratio g n Hc). lia. }
      pose proof (ex_aequali g (fun t => g (i + t)) (j - i) ltac:(intros; apply (cp_pos g n Hc); lia)
                    ltac:(intros; apply (cp_pos g n Hc); lia) S1 0 (j - i) ltac:(lia) ltac:(lia)) as X.
      apply prop_cross in X. cbn beta in X. rewrite Nat.add_0_r, H0 in X.
      replace (i + (j - i)) with j in X by lia. to_mul. lia. }
  split; auto. exists (g (j - i)). exact E.
Qed.

(** ** Proposition IX.12 *)

(** "If as many numbers as we please beginning from a unit are in continued
    proportion, then by however many prime numbers the last is measured,
    the next to the unit is also measured by the same."  (See header: VII.30
    with IX.11, by induction.) *)
Theorem prop_IX_12 : forall g n, cont_prop g n -> g 0 = 1 -> 1 <= n ->
  forall p, prime p -> measures p (g n) -> measures p (g 1).
Proof.
  intros g n Hc H0 Hn p Hp. induction n as [|m IH]; [lia|]. intros M.
  destruct (Nat.eq_dec m 0) as [->|Em]; [exact M|].
  assert (Hc' : cont_prop g m) by (destruct Hc as [A B]; split; intros; [apply A|apply B]; lia).
  destruct (prop_IX_11 g (S m) Hc H0 1 (S m) ltac:(lia) ltac:(lia)) as [E _].
  replace (S m - 1) with m in E by lia. rewrite E in M.
  destruct (prop_VII_30 p _ _ Hp M) as [A|A]; auto. apply IH; auto. lia.
Qed.

(** ** Proposition IX.13 *)

(** "If as many numbers as we please beginning from a unit are in continued
    proportion, and the number after the unit is prime, then the greatest
    is not measured by any except those which have a place among the
    proportional numbers."  (See header.) *)
Theorem prop_IX_13 : forall g n, cont_prop g n -> g 0 = 1 -> prime (g 1) ->
  forall d, measures d (g n) -> exists i, i <= n /\ d = g i.
Proof.
  intros g n Hc H0 Hp. pose proof (cp_pos g n Hc) as Hg.
  induction n as [|m IH]; intros d Hd.
  - exists 0. split; auto. rewrite H0 in *.
    pose proof (measures_le d 1 ltac:(lia) Hd). pose proof (measures_pos d 1 ltac:(lia) Hd). lia.
  - assert (Hc' : cont_prop g m) by (destruct Hc as [A B]; split; intros; [apply A|apply B]; lia).
    specialize (IH Hc' ltac:(intros; apply Hg; lia)).
    pose proof Hp as [Hp2 _].
    destruct (prop_IX_11 g (S m) Hc H0 1 (S m) ltac:(lia) ltac:(lia)) as [E _].
    replace (S m - 1) with m in E by lia.
    destruct (measures_dec (g 1) d) as [[t Ht]|N].
    + (* g 1 measures d: d = t (g 1) and t measures g m *)
      destruct Hd as [k Hk]. rewrite E, Ht in Hk.
      assert (Mt : measures t (g m)).
      { exists k. to_mul. apply (Nat.mul_cancel_r _ _ (g 1)); [lia|]. rewrite Hk. ring. }
      destruct (IH t Mt) as (i & Hi & ->).
      exists (S i). split; [lia|].
      destruct (prop_IX_11 g (S m) Hc H0 1 (S i) ltac:(lia) ltac:(lia)) as [E' _].
      replace (S i - 1) with i in E' by lia. rewrite Ht, E'. reflexivity.
    + (* otherwise d is prime to g 1 (VII.29) and measures g m (VII.30 pattern) *)
      assert (R : rel_prime d (g 1)) by (apply rel_prime_sym, prop_VII_29; auto).
      assert (Hd' : measures d (times (g 1) (g m))) by (rewrite prop_VII_16, <- E; exact Hd).
      pose proof (rel_prime_measures_product d (g 1) (g m) ltac:(lia) ltac:(apply Hg; lia) R Hd') as M.
      destruct (IH d M) as (i & Hi & ->). exists i. split; auto.
Qed.

(** ** Proposition IX.14 *)

(** "If a number is the least that is measured by prime numbers, then it
    is not measured by any other prime number except those originally
    measuring it."  Euclid: if a prime [q] not among them measured [a],
    [a = q f]; each of the primes measures [q f], and not [q] (both being
    prime and different), so it measures [f] (VII.30); then [f], less than
    [a], is measured by them all, against leastness. *)
Theorem prop_IX_14 : forall (l : list nat) a, (forall p, In p l -> prime p) ->
  1 <= a -> (forall p, In p l -> measures p a) ->
  (forall e, 1 <= e -> (forall p, In p l -> measures p e) -> a <= e) ->
  forall q, prime q -> measures q a -> In q l.
Proof.
  intros l a Hl Ha Hm Hleast q Hq [f Hf].
  destruct (in_dec Nat.eq_dec q l) as [Y|N]; auto. exfalso.
  pose proof Hq as [Hq2 _].
  assert (Hf1 : 1 <= f) by (rewrite Hf in Ha; now apply (times_pos_inv_l f q)).
  assert (Mf : forall p, In p l -> measures p f).
  { intros p Hp. pose proof (Hm p Hp) as M. rewrite Hf, prop_VII_16 in M.
    destruct (prop_VII_30 p q f (Hl p Hp) M) as [A|A]; auto.
    destruct Hq as [_ Hq']. destruct (Hq' p A) as [E|E].
    - destruct (Hl p Hp). lia.
    - subst. contradiction. }
  pose proof (Hleast f Hf1 Mf). rewrite Hf in *. to_mul. nia.
Qed.

(** ** Proposition IX.15 *)

(** "If three numbers in continued proportion are the least of those which
    have the same ratio with them, then the sum of any two is relatively
    prime to the remaining number."  Euclid: they are [p p, p q, q q] with
    [p, q] least, hence relatively prime (VIII.2, VII.22); [p + q] is prime
    to each of [p, q] (VII.28); then VII.24-25 give
    [(p + q) p] prime to [q q], [(p + q) q] prime to [p p], and
    [(p + q) (p + q)] prime to [p q], hence so is [p p + q q]. *)
Lemma rel_prime_eq_l : forall a a' b, a = a' -> rel_prime a b -> rel_prime a' b.
Proof. intros; subst; auto. Qed.

Theorem prop_IX_15 : forall f, cont_prop f 2 -> least_cont f 2 ->
  rel_prime (f 0 + f 1) (f 2) /\ rel_prime (f 1 + f 2) (f 0) /\ rel_prime (f 0 + f 2) (f 1).
Proof.
  intros f Hc Hl. destruct (least_cont_geo f 2 Hc Hl ltac:(lia)) as (p & q & Hp & Hq & R & E).
  rewrite !E by lia.
  replace (geo p q 2 0) with (p * p) by (unfold geo; simpl; ring).
  replace (geo p q 2 1) with (p * q) by (unfold geo; simpl; ring).
  replace (geo p q 2 2) with (q * q) by (unfold geo; simpl; ring).
  destruct (proj1 (prop_VII_28 p q) R) as [Rp Rq].              (* p+q prime to p, q *)
  assert (Hpq : 1 <= p + q) by lia.
  assert (Sq : forall x y, 1 <= y -> rel_prime x y -> rel_prime x (times y y)).
  { intros x y Hy H. apply rel_prime_sym, prop_VII_24; auto; now apply rel_prime_sym. }
  split; [|split].
  - apply (rel_prime_eq_l (times (p + q) p)); [to_mul; ring|].
    rewrite <- (times_is_mul q q). apply Sq; auto. apply prop_VII_24; auto.
  - apply (rel_prime_eq_l (times (p + q) q)); [to_mul; ring|].
    rewrite <- (times_is_mul p p). apply Sq; auto. apply prop_VII_24; auto.
    now apply rel_prime_sym.
  - assert (R2 : rel_prime (times (p + q) (p + q)) (times p q)).
    { apply prop_VII_25; auto. apply rel_prime_sym, prop_VII_24; auto; now apply rel_prime_sym. }
    intros d M1 M2. apply R2; [|now rewrite times_is_mul].
    replace (times (p + q) (p + q)) with ((p * p + q * q) + (p * q + p * q)) by (to_mul; ring).
    apply measures_add; auto. apply measures_add; auto.
Qed.

(** ** Propositions IX.16-17 *)

(** "If two numbers are relatively prime, then the second is not to any
    other number as the first is to the second."  Euclid: if [a : b = b : c],
    [a, b] are least (VII.21), so [a] measures [b] (VII.20); and [a]
    measures itself, against their being relatively prime. *)
Theorem prop_IX_16 : forall a b c, 2 <= a -> rel_prime a b -> ~ proportional a b b c.
Proof.
  intros a b c Ha R P.
  destruct (rel_prime_measures_ratio a b b c R (proportional_sym _ _ _ _ P)) as (k & Ek & _).
  assert (a = 1) by (apply R; [apply measures_refl|exists k; exact Ek]). lia.
Qed.

(** "If there are as many numbers as we please in continued proportion, and
    the extremes of them are relatively prime, then the last is not to any
    other number as the first is to the second."  Euclid: if
    [f 0 : f 1 = f n : c], alternately [f 0 : f n = f 1 : c] (VII.13);
    [f 0, f n] are least (VII.21), so [f 0] measures [f 1] (VII.20); then
    each measures the next (Def VII.20), so [f 0] measures [f n], against
    their being relatively prime. *)
Theorem prop_IX_17 : forall f n c, cont_prop f n -> 1 <= n -> 2 <= f 0 ->
  rel_prime (f 0) (f n) -> ~ proportional (f 0) (f 1) (f n) c.
Proof.
  intros f n c Hc Hn H0 R P. apply prop_VII_13 in P.
  destruct (rel_prime_measures_ratio _ _ _ _ R (proportional_sym _ _ _ _ P)) as (k & Ek & _).
  assert (M : forall i, i <= n -> measures (f 0) (f i)).
  { induction i; intros Hi; [apply measures_refl|].
    apply (measures_trans _ (f i)); [apply IHi; lia|].
    apply (prop_measures (f 0) (f 1)); [apply (cp_first_ratio f n Hc); lia|exists k; exact Ek]. }
  assert (f 0 = 1) by (apply R; [apply measures_refl|apply M; lia]). lia.
Qed.

(** ** Propositions IX.18-19 *)

(** "Given two numbers, to investigate whether it is possible to find a
    third proportional to them."  It is possible exactly when the first
    measures the square of the second: [a c = b b] (VII.19).  (When [a, b]
    are relatively prime and [a] is a number it is impossible, IX.16.) *)
Theorem prop_IX_18 : forall a b, 1 <= a -> 1 <= b ->
  (exists c, proportional a b b c) <-> measures a (times b b).
Proof.
  intros a b Ha Hb. split.
  - intros [c P]. exists c. pose proof (prop_cross _ _ _ _ P). to_mul. lia.
  - intros [c Hc]. exists c. to_mul.
    assert (1 <= c) by (destruct c; simpl in Hc; nia).
    apply cross_prop; auto. lia.
Qed.

(** "Given three numbers, to investigate when it is possible to find a
    fourth proportional to them."  Exactly when the first measures the
    product of the second and third (VII.19). *)
Theorem prop_IX_19 : forall a b c, 1 <= a -> 1 <= b -> 1 <= c ->
  (exists d, proportional a b c d) <-> measures a (times b c).
Proof.
  intros a b c Ha Hb Hc. split.
  - intros [d P]. exists d. pose proof (prop_cross _ _ _ _ P). to_mul. lia.
  - intros [d Hd]. exists d. to_mul.
    assert (1 <= d) by (destruct d; simpl in Hd; nia).
    apply cross_prop; auto. lia.
Qed.
