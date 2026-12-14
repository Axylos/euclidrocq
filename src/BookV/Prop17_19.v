(** * BookV/Prop17_19.v: Euclid V.17–V.19

    Wholes and remainders are written with explicit sums (separando as
    (a+b) : b :: (c+d) : d  =>  a : b :: c : d), so no subtraction is
    needed (COVERAGE row 69).

    Repairs:
    - V.18 (componendo): Euclid argues by contradiction, assuming a
      fourth proportional to b, a+b, d exists (J:V.18; trap T13).  We
      use Joyce's alternative direct proof: for m < n, m(a+b) vs n·b
      is m·a vs (n−m)·b after removing m·b, which matches m·c vs (n−m)·d;
      for n <= m both sides are greater.
    - V.19, Porism (convertendo): Euclid's argument runs through V.19,
      i.e. alternando, which restricts it to one kind (Heath's note).  We
      give Heath's proof: separando, invertendo, componendo, which works
      for two kinds. *)

Require Import Arith Lia.
Require Export SystemE.BookV.Prop12_16.

Local Open Scope mag_scope.

Section Prop17.
Context {M N : Type} `{Magnitude M} `{Magnitude N}.

(** V.17 (separando, Def V.15): if (a + b) : b :: (c + d) : d then
    a : b :: c : d.  Euclid's proof: compare m·(a+b) with (m+n)·b. *)
Theorem prop_V_17 (a b : M) (c d : N) :
  proportional (a + b) b (c + d) d -> proportional a b c d.
Proof.
  intro Pr. apply proportional_of_forward. intros m n Hm Hn.
  specialize (Pr m (m + n)%nat Hm ltac:(lia)).
  rewrite !mmul_madd, !mmul_add_n in Pr.
  destruct Pr as (A1 & A2 & A3).
  repeat split; intro K.
  - assert (mmul m c + mmul m d < mmul m d + mmul n d) by (apply A1; mag_linear).
    mag_linear.
  - assert (mmul m c + mmul m d = mmul m d + mmul n d) by (apply A2; mag_linear).
    mag_linear.
  - assert (mmul m d + mmul n d < mmul m c + mmul m d) by (apply A3; mag_linear).
    mag_linear.
Qed.

(** V.18 (componendo, Def V.14): if a : b :: c : d then
    (a + b) : b :: (c + d) : d.  Joyce's proof, no fourth proportional. *)
Theorem prop_V_18 (a b : M) (c d : N) : 0m < a -> 0m < c ->
  proportional a b c d -> proportional (a + b) b (c + d) d.
Proof.
  intros Pa Pc Pr. apply proportional_of_forward. intros m n Hm Hn.
  rewrite !mmul_madd.
  pose proof (mmul_pos m a Hm Pa). pose proof (mmul_pos m c Hm Pc).
  destruct (Nat.le_gt_cases n m) as [L|L].
  - (* n <= m: m·a + m·b > n·b, and likewise for c, d *)
    pose proof (mmul_le_n n m b L). pose proof (mmul_le_n n m d L).
    repeat split; intro K; mag_linear.
  - (* m < n: n = m + k; cancel m·b, m·d and use a : b :: c : d at (m, k) *)
    replace n with (m + (n - m))%nat by lia. rewrite !mmul_add_n.
    destruct (Pr m (n - m)%nat Hm ltac:(lia)) as (A1 & A2 & A3).
    repeat split; intro K.
    + assert (mmul m c < mmul (n - m) d) by (apply A1; mag_linear). mag_linear.
    + assert (mmul m c = mmul (n - m) d) by (apply A2; mag_linear). mag_linear.
    + assert (mmul (n - m) d < mmul m c) by (apply A3; mag_linear). mag_linear.
Qed.

(** V.19, Porism (convertendo, Def V.16): if (a + b) : b :: (c + d) : d
    then (a + b) : a :: (c + d) : c.  Heath's proof. *)
Theorem prop_V_19_cor (a b : M) (c d : N) : 0m < b -> 0m < d ->
  proportional (a + b) b (c + d) d -> proportional (a + b) a (c + d) c.
Proof.
  intros Pb Pd Pr.
  pose proof (prop_V_17 _ _ _ _ Pr) as Sep.            (* a : b :: c : d *)
  pose proof (prop_V_7_cor _ _ _ _ Sep) as Inv.         (* b : a :: d : c *)
  pose proof (prop_V_18 _ _ _ _ Pb Pd Inv) as Comp.     (* (b+a) : a :: (d+c) : c *)
  now rewrite (madd_comm a b), (madd_comm c d).
Qed.

End Prop17.

Section Prop19.
Context {M : Type} `{Magnitude M} `{!MagnitudeDiff M} `{!Archimedean M}.
Implicit Types a b c d : M.

(** V.19: if as a whole (a + b) is to a whole (c + d), so is a part
    subtracted (a) to a part subtracted (c), then the remainder b is to
    the remainder d as whole to whole.  One kind (alternando). *)
Theorem prop_V_19 a b c d : 0m < a -> 0m < b -> 0m < c ->
  proportional (a + b) (c + d) a c -> proportional b d (a + b) (c + d).
Proof.
  intros Pa Pb Pc Pr.
  assert (Pab : 0m < a + b) by mag_linear.
  assert (Pcd : 0m < c + d) by mag_linear.
  (* alternando: (a + b) : a :: (c + d) : c *)
  pose proof (prop_V_16 _ _ _ _ Pab Pcd Pr) as Alt.
  (* separando: b : a :: d : c *)
  rewrite (madd_comm a b), (madd_comm c d) in Alt.
  pose proof (prop_V_17 _ _ _ _ Alt) as Sep.
  (* alternando: b : d :: a : c *)
  pose proof (prop_V_16 _ _ _ _ Pb Pa Sep) as Alt2.
  (* and a : c :: (a + b) : (c + d) *)
  exact (prop_V_11 _ _ _ _ _ _ Alt2 (proportional_sym _ _ _ _ Pr)).
Qed.

End Prop19.
