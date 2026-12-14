(** * BookV/Prop20_25.v: Euclid V.20–V.25 (ex aequali and V.25)

    a, b, c are of one kind M and d, e, f of a kind N, possibly different
    (ex aequali never compares across the two rows).  Positivity of the
    middle terms is Def V.4's "have a ratio" (V.8/V.9 need it).

    - V.20 uses V.13 in both directions (Heath's note: Euclid uses the
      mirror form of V.13 tacitly).
    - V.22 is stated for "any number" of magnitudes (lists), by induction
      from the three-term case, which is Euclid's proof.
    - V.25 needs remainders a = c + g, b = d + h ([MagnitudeDiff]). *)

Require Import Arith Lia List.
Require Export SystemE.BookV.Prop17_19.
Import ListNotations.

Local Open Scope mag_scope.

Section Exaequali.
Context {M N : Type} `{Magnitude M} `{Magnitude N}
  `{!MagnitudeDiff M} `{!Archimedean M} `{!MagnitudeDiff N} `{!Archimedean N}.
Implicit Types a b c : M.
Implicit Types d e f : N.

(** V.20: if a : b :: d : e and b : c :: e : f (ex aequali), then
    a >, =, < c gives d >, =, < f. *)
Theorem prop_V_20 a b c d e f : 0m < b -> 0m < e ->
  proportional a b d e -> proportional b c e f ->
  (c < a -> f < d) /\ (a = c -> d = f) /\ (a < c -> d < f).
Proof.
  intros Pb Pe P1 P2.
  pose proof (prop_V_7_cor _ _ _ _ P2) as P2'.            (* c : b :: f : e *)
  repeat split; intro K.
  - destruct (prop_V_8 a c b K Pb) as [G _].              (* a : b > c : b *)
    pose proof (prop_V_13 d e a b c b (proportional_sym _ _ _ _ P1) G) as G1.
    pose proof (prop_V_13_r d e c b f e G1 P2') as G2.      (* d : e > f : e *)
    exact (proj1 (prop_V_10 d f e) G2).
  - subst c.                                             (* d : e :: a : b :: f : e *)
    pose proof (prop_V_11 _ _ _ _ _ _ (proportional_sym _ _ _ _ P1) P2') as P3.
    exact (proj1 (prop_V_9 d f e Pe) P3).
  - destruct (prop_V_8 c a b K Pb) as [G _].              (* c : b > a : b *)
    pose proof (prop_V_13 f e c b a b (proportional_sym _ _ _ _ P2') G) as G1.
    pose proof (prop_V_13_r f e a b d e G1 P1) as G2.       (* f : e > d : e *)
    exact (proj1 (prop_V_10 f d e) G2).
Qed.

(** V.21: if a : b :: e : f and b : c :: d : e (perturbed proportion),
    then a >, =, < c gives d >, =, < f. *)
Theorem prop_V_21 a b c d e f : 0m < b -> 0m < e ->
  proportional a b e f -> proportional b c d e ->
  (c < a -> f < d) /\ (a = c -> d = f) /\ (a < c -> d < f).
Proof.
  intros Pb Pe P1 P2.
  pose proof (prop_V_7_cor _ _ _ _ P2) as P2'.            (* c : b :: e : d *)
  repeat split; intro K.
  - destruct (prop_V_8 a c b K Pb) as [G _].              (* a : b > c : b *)
    pose proof (prop_V_13 e f a b c b (proportional_sym _ _ _ _ P1) G) as G1.
    pose proof (prop_V_13_r e f c b e d G1 P2') as G2.      (* e : f > e : d *)
    exact (proj2 (prop_V_10 d f e) G2).
  - subst c.                                             (* e : f :: a : b :: e : d *)
    pose proof (prop_V_11 _ _ _ _ _ _ (proportional_sym _ _ _ _ P1) P2') as P3.
    symmetry. exact (proj2 (prop_V_9 f d e Pe) P3).
  - destruct (prop_V_8 c a b K Pb) as [G _].              (* c : b > a : b *)
    pose proof (prop_V_13 e d c b a b (proportional_sym _ _ _ _ P2') G) as G1.
    pose proof (prop_V_13_r e d a b e f G1 P1) as G2.       (* e : d > e : f *)
    exact (proj2 (prop_V_10 f d e) G2).
Qed.

(** V.22 for three: a : b :: d : e and b : c :: e : f give a : c :: d : f.
    Euclid: equimultiples m·a, m·d; n·b, n·e; p·c, p·f are again
    proportional (V.4), and V.20 compares m·a with p·c. *)
Theorem prop_V_22_three a b c d e f : 0m < b -> 0m < e ->
  proportional a b d e -> proportional b c e f -> proportional a c d f.
Proof.
  intros Pb Pe P1 P2. apply proportional_of_forward. intros m p Hm Hp.
  set (n := 1%nat).
  assert (Hn : n <> 0) by (unfold n; lia).
  pose proof (prop_V_4 m n _ _ _ _ Hm Hn P1) as Q1.
  pose proof (prop_V_4 n p _ _ _ _ Hn Hp P2) as Q2.
  destruct (prop_V_20 _ _ _ _ _ _ (mmul_pos n b Hn Pb) (mmul_pos n e Hn Pe) Q1 Q2)
    as (T1 & T2 & T3).
  repeat split; assumption.
Qed.

(** V.23 (perturbed): a : b :: e : f and b : c :: d : e give a : c :: d : f.
    Euclid: m·a : m·b :: e : f :: n·e : n·f (V.15, V.11), and
    m·b : n·c :: m·d : n·e (V.4); then V.21. *)
Theorem prop_V_23 a b c d e f : 0m < b -> 0m < e ->
  proportional a b e f -> proportional b c d e -> proportional a c d f.
Proof.
  intros Pb Pe P1 P2. apply proportional_of_forward. intros m n Hm Hn.
  assert (Q1 : proportional (mmul m a) (mmul m b) (mmul n e) (mmul n f)).
  { apply (prop_V_11 _ _ a b).
    - apply proportional_sym, prop_V_15, Hm.
    - apply (prop_V_11 _ _ e f); [exact P1|]. apply prop_V_15, Hn. }
  pose proof (prop_V_4 m n _ _ _ _ Hm Hn P2) as Q2.
  destruct (prop_V_21 _ _ _ _ _ _ (mmul_pos m b Hm Pb) (mmul_pos n e Hn Pe) Q1 Q2)
    as (T1 & T2 & T3).
  repeat split; assumption.
Qed.

(** V.24: if a : c :: d : f and b : c :: e : f then
    (a + b) : c :: (d + e) : f.  Euclid: c : b :: f : e (V.7 Por.),
    so a : b :: d : e (V.22), so (a + b) : b :: (d + e) : e (V.18), and
    with b : c :: e : f, (a + b) : c :: (d + e) : f (V.22). *)
Theorem prop_V_24 a b c d e f :
  0m < a -> 0m < b -> 0m < c -> 0m < d -> 0m < e -> 0m < f ->
  proportional a c d f -> proportional b c e f ->
  proportional (a + b) c (d + e) f.
Proof.
  intros Pa Pb Pc Pd Pe Pf P1 P2.
  pose proof (prop_V_7_cor _ _ _ _ P2) as P2'.
  pose proof (prop_V_22_three _ _ _ _ _ _ Pc Pf P1 P2') as P3.
  pose proof (prop_V_18 _ _ _ _ Pa Pd P3) as P4.
  exact (prop_V_22_three _ _ _ _ _ _ Pb Pe P4 P2).
Qed.

End Exaequali.

(** ** V.22 for any number of magnitudes *)

(** [ratio_chain a d l]: with l = [(b1,e1); …; (bk,ek)], the consecutive
    ratios agree: a : b1 :: d : e1, b1 : b2 :: e1 : e2, … *)
Fixpoint ratio_chain {M N} `{Magnitude M} `{Magnitude N}
    (a : M) (d : N) (l : list (M * N)) : Prop :=
  match l with
  | [] => True
  | (b, e) :: l' => proportional a b d e /\ ratio_chain b e l'
  end.

Lemma last_cons {A} (x y : A) l : last (x :: l) y = last l x.
Proof.
  revert x y. induction l as [|z l IH]; intros x y; [reflexivity|].
  change (last (z :: l) y = last (z :: l) x). rewrite !IH. reflexivity.
Qed.

Section Prop22.
Context {M N : Type} `{Magnitude M} `{Magnitude N}
  `{!MagnitudeDiff M} `{!Archimedean M} `{!MagnitudeDiff N} `{!Archimedean N}.

(** V.22: if there are any number of magnitudes a, b1, …, bk and as many
    d, e1, …, ek, which taken two and two are in the same ratio, then ex
    aequali the first is to the last as the first to the last. *)
Theorem prop_V_22 (a : M) (d : N) (l : list (M * N)) :
  l <> [] -> ratio_chain a d l ->
  Forall (fun p => 0m < fst p /\ 0m < snd p) l ->
  proportional a (fst (last l (a, d))) d (snd (last l (a, d))).
Proof.
  revert a d. induction l as [|[b e] l IH]; intros a d Ne Ch Pos.
  - contradiction.
  - destruct Ch as [P1 Ch]. inversion Pos as [|? ? [Pb Pe] Pos']; subst.
    rewrite last_cons. destruct l as [|q l'].
    + exact P1.
    + specialize (IH b e ltac:(discriminate) Ch Pos').
      exact (prop_V_22_three _ _ _ _ _ _ Pb Pe P1 IH).
Qed.

End Prop22.

Section Prop25.
Context {M : Type} `{Magnitude M} `{!MagnitudeDiff M} `{!Archimedean M}.
Implicit Types a b c d : M.

(** V.25: if four magnitudes are proportional, a : b :: c : d, the
    greatest (a) and the least (d) together exceed the other two.
    Euclid: cut off a = c + g, b = d + h; then g : h :: a : b (V.19),
    a > b, so g > h; add c + d to both. *)
Theorem prop_V_25 a b c d : 0m < d ->
  b < a -> c < a -> d < b -> d < c ->
  proportional a b c d -> b + c < a + d.
Proof.
  intros Pd Lba Lca Ldb Ldc Pr.
  destruct (mag_diff _ _ Lca) as [g Hg].                 (* a = c + g *)
  destruct (mag_diff _ _ Ldb) as [h Hh].                 (* b = d + h *)
  assert (Pc : 0m < c) by mag_linear.
  assert (Pg : 0m < g) by (subst a; mag_linear).
  subst a b.
  pose proof (prop_V_19 c g d h Pc Pg Pd Pr) as P19.     (* g : h :: a : b *)
  destruct (proportional_unit _ _ _ _ P19) as (_ & _ & A3).
  assert (Lhg : h < g) by (apply A3; exact Lba).
  mag_linear.
Qed.

End Prop25.
