(** * BookV/Prop12_16.v: Euclid V.12–V.16

    - V.12 ("any number" of proportional pairs) uses lists and [msum].
    - V.13 is stated as Euclid states it; its mirror image
      ([prop_V_13_r]: a:b > c:d and c:d :: e:f give a:b > e:f), which
      Euclid uses tacitly in V.14 and V.20 (Heath's note on V.13), is
      proved too.
    - V.14, V.16 are for one kind of magnitude: alternando compares a
      with c, so all four must be of one kind (trap T14).  Positivity
      hypotheses (0 < a, 0 < b) are Def V.4's "have a ratio": without
      them V.14 fails (a : 0 :: c : 0 for any a > c > 0). *)

Require Import Arith Lia List.
Require Export SystemE.BookV.Prop07_11.
Import ListNotations.

Local Open Scope mag_scope.

Section Sums.
Context {M : Type} `{Magnitude M}.

Lemma msum_le {A} m n (f g : A -> M) (l : list A) :
  Forall (fun p => mmul m (f p) <= mmul n (g p)) l ->
  mmul m (msum (map f l)) <= mmul n (msum (map g l)).
Proof.
  induction 1 as [|p l Hp _ IH]; simpl.
  - rewrite !mmul_zero. now right.
  - rewrite !mmul_madd. now apply madd_le_mono.
Qed.

Lemma msum_eq {A} m n (f g : A -> M) (l : list A) :
  Forall (fun p => mmul m (f p) = mmul n (g p)) l ->
  mmul m (msum (map f l)) = mmul n (msum (map g l)).
Proof.
  induction 1 as [|p l Hp _ IH]; simpl.
  - now rewrite !mmul_zero.
  - now rewrite !mmul_madd, Hp, IH.
Qed.

Lemma msum_repeat (x : M) k : msum (repeat x k) = mmul k x.
Proof. induction k; simpl; congruence. Qed.

End Sums.

Section Prop12.
Context {M : Type} `{Magnitude M}.

(** V.12: if any number of magnitudes are proportional, a : b :: a_i : b_i
    for every i, then as one antecedent is to one consequent, so are all
    the antecedents to all the consequents. *)
Theorem prop_V_12 (a b : M) (l : list (M * M)) :
  Forall (fun p => proportional a b (fst p) (snd p)) l ->
  proportional a b (a + msum (map fst l)) (b + msum (map snd l)).
Proof.
  intro F. apply proportional_of_forward. intros m n Hm Hn.
  rewrite !mmul_madd.
  assert (Each : forall p, In p l ->
            alike (mmul m a) (mmul n b) (mmul m (fst p)) (mmul n (snd p))).
  { intros p Ip. rewrite Forall_forall in F. now apply F. }
  repeat split; intro K.
  - apply madd_lt_le_mono; [exact K|].
    apply msum_le, Forall_forall. intros p Ip.
    left. apply (Each p Ip), K.
  - rewrite K. f_equal.
    apply msum_eq, Forall_forall. intros p Ip. apply (Each p Ip), K.
  - apply madd_lt_le_mono; [exact K|].
    apply msum_le, Forall_forall. intros p Ip.
    left. apply (Each p Ip), K.
Qed.

(** V.15: parts have the same ratio as their equimultiples taken in
    corresponding order.  Euclid's proof: m·a and m·b are sums of m
    copies of a and b, and V.12 applies. *)
Theorem prop_V_15 (a b : M) m : m <> 0 ->
  proportional a b (mmul m a) (mmul m b).
Proof.
  intro Hm. destruct m as [|k]; [lia|].
  pose proof (prop_V_12 a b (repeat (a, b) k)) as P12.
  rewrite !map_repeat, !msum_repeat in P12. simpl in P12.
  apply P12. apply Forall_forall. intros p Ip.
  apply repeat_spec in Ip. subst p. apply proportional_refl.
Qed.

End Prop12.

Section Prop13.
Context {M N P : Type} `{Magnitude M} `{Magnitude N} `{Magnitude P}.

(** V.13: if a : b :: c : d and c : d > e : f then a : b > e : f. *)
Theorem prop_V_13 (a b : M) (c d : N) (e f : P) :
  proportional a b c d -> greater_ratio c d e f -> greater_ratio a b e f.
Proof.
  intros Pr (m & n & Hm & Hn & L1 & L2).
  exists m, n. repeat split; auto.
  apply (Pr m n Hm Hn), L1.
Qed.

(** The mirror form: a : b > c : d and c : d :: e : f give a : b > e : f. *)
Theorem prop_V_13_r (a b : M) (c d : N) (e f : P) :
  greater_ratio a b c d -> proportional c d e f -> greater_ratio a b e f.
Proof.
  intros (m & n & Hm & Hn & L1 & L2) Pr.
  exists m, n. repeat split; auto.
  apply (alike_le _ _ _ _ (Pr m n Hm Hn)), L2.
Qed.

End Prop13.

Section Prop14.
Context {M : Type} `{Magnitude M} `{!MagnitudeDiff M} `{!Archimedean M}.
Implicit Types a b c d : M.

(** V.14: if a : b :: c : d, then a >, =, < c gives b >, =, < d. *)
Theorem prop_V_14 a b c d : 0m < a -> 0m < b ->
  proportional a b c d ->
  (c < a -> d < b) /\ (a = c -> b = d) /\ (a < c -> b < d).
Proof.
  intros Pa Pb Pr. repeat split; intro K.
  - (* a : b > c : b (V.8); a : b :: c : d, so c : d > c : b (V.13);
       so d < b (V.10) *)
    destruct (prop_V_8 a c b K Pb) as [G _].
    pose proof (prop_V_13 c d a b c b (proportional_sym _ _ _ _ Pr) G) as G'.
    exact (proj2 (prop_V_10 b d c) G').
  - (* a : b :: a : d, so b = d (V.9) *)
    subst c. exact (proj2 (prop_V_9 b d a Pa) Pr).
  - (* c : b > a : b (V.8); a : b :: c : d, so c : b > c : d (V.13);
       so b < d (V.10) *)
    destruct (prop_V_8 c a b K Pb) as [G _].
    pose proof (prop_V_13_r c b a b c d G Pr) as G'.
    exact (proj2 (prop_V_10 d b c) G').
Qed.

(** V.16 (alternando, Def V.12): if four magnitudes of one kind are
    proportional, a : b :: c : d, they are also proportional
    alternately, a : c :: b : d.  Euclid's proof: m·a : m·b :: a : b ::
    c : d :: n·c : n·d (V.15, V.11), then V.14. *)
Theorem prop_V_16 a b c d : 0m < a -> 0m < b ->
  proportional a b c d -> proportional a c b d.
Proof.
  intros Pa Pb Pr. apply proportional_of_forward. intros m n Hm Hn.
  assert (P' : proportional (mmul m a) (mmul m b) (mmul n c) (mmul n d)).
  { apply (prop_V_11 _ _ a b).
    - apply proportional_sym, prop_V_15, Hm.
    - apply (prop_V_11 _ _ c d); [exact Pr|]. apply prop_V_15, Hn. }
  destruct (prop_V_14 _ _ _ _ (mmul_pos m a Hm Pa) (mmul_pos m b Hm Pb) P')
    as (T1 & T2 & T3).
  repeat split; assumption.
Qed.

End Prop14.
