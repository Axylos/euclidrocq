(** * BookV/Prop07_11.v: Euclid V.7–V.11

    Repairs:
    - V.8: Euclid takes "the first multiple of D greater than ..." without
      saying why one exists; that is Def V.4.  Here: [arch_floor]
      (Foundations.v), proved from [Archimedean] by induction.  The
      excess of the greater over the less needs [MagnitudeDiff].  Euclid
      splits into cases (excess less / not less than the other part); one
      choice of multiples covers both.
    - V.10: Euclid's proof (by contradiction, through V.8/V.9) silently
      uses trichotomy of ratios.  We use Joyce's direct proof (J:V.10)
      from Def V.7: if n·a > m·c >= n·b then n·a > n·b, so a > b.  No
      Archimedes, no positivity.
    - V.9: proved as Euclid does, from V.8 and the exclusion of a
      proportion and a greater ratio ([proportional_not_greater]), which
      is immediate from Defs V.5, V.7. *)

Require Import Arith Lia.
Require Export SystemE.BookV.Prop01_06.

Local Open Scope mag_scope.

Lemma alike_flip {M N} `{Magnitude M} `{Magnitude N} (x y : M) (u v : N) :
  alike x y u v -> alike y x v u.
Proof.
  intros (A1 & A2 & A3). repeat split; try tauto.
  - intro E. symmetry. apply A2. now symmetry.
  - intro E. symmetry. apply A2. now symmetry.
Qed.

Section Prop7.
Context {M N : Type} `{Magnitude M} `{Magnitude N}.

(** V.7: equal magnitudes have to the same the same ratio, and the same
    has to equal magnitudes the same ratio. *)
Theorem prop_V_7 (a b c : M) :
  a = b -> proportional a c b c /\ proportional c a c b.
Proof. intros <-. split; apply proportional_refl. Qed.

(** V.7, Porism (invertendo, Def V.13): if a : b :: c : d then
    b : a :: d : c.  Different kinds allowed. *)
Theorem prop_V_7_cor (a b : M) (c d : N) :
  proportional a b c d -> proportional b a d c.
Proof. intros Pr m n Hm Hn. apply alike_flip, Pr; assumption. Qed.

End Prop7.

Section Prop8.
Context {M : Type} `{Magnitude M} `{!MagnitudeDiff M} `{!Archimedean M}.
Implicit Types a b c : M.

(** V.8: of unequal magnitudes the greater has to the same a greater
    ratio than the less has; and the same has to the less a greater ratio
    than it has to the greater.  (c has a ratio to a, b: 0 < c.) *)
Theorem prop_V_8 a b c : b < a -> 0m < c ->
  greater_ratio a c b c /\ greater_ratio c b c a.
Proof.
  intros L Pc.
  (* the excess e of a over b *)
  destruct (mag_diff _ _ L) as [e He].
  assert (Pe : 0m < e) by (apply (mlt_add_pos b); now rewrite He).
  (* a multiple k·e exceeding c (Def V.4) *)
  destruct (archimedes e c Pe) as [k Hk].
  assert (Kk : k <> 0) by (intros ->; exact (mzero_least _ Hk)).
  (* the first multiple (j+1)·c exceeding k·b *)
  destruct (arch_floor c (mmul k b) Pc) as [j [Fj FSj]].
  (* then (j+1)·c < k·a, since (j+1)·c = c + j·c <= c + k·b < k·e + k·b *)
  assert (Ka : mmul (S j) c < mmul k a).
  { rewrite <- He, mmul_madd, mmul_S. mag_linear. }
  split.
  - exists k, (S j). repeat split; [lia|lia|exact Ka|now left].
  - exists (S j), k. repeat split; [lia|lia|exact FSj|now left].
Qed.

(** V.9: magnitudes which have the same ratio to the same are equal;
    and those to which the same has the same ratio are equal. *)
Theorem prop_V_9 a b c : 0m < c ->
  (proportional a c b c -> a = b) /\ (proportional c a c b -> a = b).
Proof.
  intro Pc. split; intro Pr;
    destruct (mlt_total a b) as [L|[E|L]]; auto; exfalso;
    destruct (prop_V_8 _ _ c L Pc) as [G1 G2].
  - exact (proportional_not_greater' _ _ _ _ Pr G1).
  - exact (proportional_not_greater _ _ _ _ Pr G1).
  - exact (proportional_not_greater _ _ _ _ Pr G2).
  - exact (proportional_not_greater' _ _ _ _ Pr G2).
Qed.

End Prop8.

Section Prop10.
Context {M : Type} `{Magnitude M}.
Implicit Types a b c : M.

(** V.10: of magnitudes having a ratio to the same, that which has the
    greater ratio is greater; and that to which the same has the greater
    ratio is less.  Joyce's direct proof. *)
Theorem prop_V_10 a b c :
  (greater_ratio a c b c -> b < a) /\ (greater_ratio c b c a -> b < a).
Proof.
  split; intros (m & n & Hm & Hn & L1 & L2).
  - (* n·c < m·a and m·b <= n·c, so m·b < m·a *)
    apply (mmul_lt_cancel m). exact (mle_lt_trans _ _ _ L2 L1).
  - (* n·b < m·c <= n·a *)
    apply (mmul_lt_cancel n). exact (mlt_le_trans _ _ _ L1 L2).
Qed.

End Prop10.

(** V.11: ratios which are the same with the same ratio are also the
    same with one another.  Three possibly different kinds. *)
Theorem prop_V_11 {M N P} `{Magnitude M} `{Magnitude N} `{Magnitude P}
    (a b : M) (c d : N) (e f : P) :
  proportional a b c d -> proportional c d e f -> proportional a b e f.
Proof.
  intros P1 P2 m n Hm Hn. exact (alike_trans _ _ _ _ _ _ (P1 m n Hm Hn) (P2 m n Hm Hn)).
Qed.
