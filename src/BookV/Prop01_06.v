(** * BookV/Prop01_06.v: Euclid V.1–V.6 (arithmetic of equimultiples)

    These six propositions are about multiples only; no proportion, no
    Archimedes.  "Remainders" are carried explicitly (a = c + x), so
    V.5–V.6 need no difference axiom.

    Repair (V.5): Euclid's proof constructs CG with EB the same multiple
    of CG as AB is of CD, i.e. assumes an n-th part of any magnitude
    exists.  Joyce (J:V.5) notes this cannot be done for every kind
    (angles, arcs).  We use the alternative proof by V.1 and cancellation
    (Common Notion 3), which needs no n-th parts (trap T13). *)

Require Import Arith Lia List.
Require Export SystemE.BookV.Definitions.
Import ListNotations.

Local Open Scope mag_scope.

(** The sum of "any number" of magnitudes. *)
Fixpoint msum {M} `{Magnitude M} (l : list M) : M :=
  match l with
  | [] => 0m
  | x :: l' => x + msum l'
  end.

Section Props.
Context {M : Type} `{Magnitude M}.
Implicit Types a b c d e f x y : M.

(** V.1: if a_1, …, a_k are the same multiple m of b_1, …, b_k, each of
    each, then a_1 + … + a_k is that multiple m of b_1 + … + b_k. *)
Theorem prop_V_1 m (l : list (M * M)) :
  Forall (fun p => fst p = mmul m (snd p)) l ->
  msum (map fst l) = mmul m (msum (map snd l)).
Proof.
  induction l as [|[a b] l IH]; simpl; intro F.
  - now rewrite mmul_zero.
  - inversion F as [|? ? Fa Fl]; subst. simpl in Fa.
    rewrite IH by exact Fl. rewrite Fa. symmetry. apply mmul_madd.
Qed.

(** The two-term case, used throughout. *)
Corollary prop_V_1_two m x y : mmul m x + mmul m y = mmul m (x + y).
Proof. symmetry. apply mmul_madd. Qed.

(** V.2: if a is the same multiple m of b as c of d, and e the same
    multiple n of b as f of d, then a + e is the same multiple of b as
    c + f of d (namely m + n). *)
Theorem prop_V_2 m n a b c d e f :
  a = mmul m b -> c = mmul m d -> e = mmul n b -> f = mmul n d ->
  a + e = mmul (m + n) b /\ c + f = mmul (m + n) d.
Proof. intros -> -> -> ->. now rewrite !mmul_add_n. Qed.

(** V.3: if a is the same multiple of b as c of d, then equimultiples of
    a and c are equimultiples of b and d. *)
Theorem prop_V_3 m n a b c d :
  a = mmul m b -> c = mmul m d ->
  mmul n a = mmul (n * m) b /\ mmul n c = mmul (n * m) d.
Proof. intros -> ->. now rewrite !mmul_mul. Qed.

(** V.5: if a is the same multiple of b as the part c subtracted is of
    the part d subtracted, the remainder x is the same multiple of the
    remainder y. *)
Theorem prop_V_5 m a b c d x y :
  a = c + x -> b = d + y -> a = mmul m b -> c = mmul m d ->
  x = mmul m y.
Proof.
  intros Ea Eb Ma Mc.
  (* m·b = m·d + m·y (V.1) = c + m·y, and m·b = a = c + x. *)
  assert (E : c + x = c + mmul m y).
  { rewrite <- Ea, Ma, Eb, Mc. symmetry. apply prop_V_1_two. }
  exact (madd_cancel_l _ _ _ E).
Qed.

(** The remainder of a multiple m·e after taking n·e from it. *)
Lemma remainder_multiple m n e x :
  mmul m e = mmul n e + x -> x = mmul (m - n) e.
Proof.
  intro E. destruct (Nat.le_gt_cases n m) as [L|L].
  - replace m with (n + (m - n))%nat in E by lia. rewrite mmul_add_n in E.
    symmetry. exact (madd_cancel_l _ _ _ E).
  - replace (m - n)%nat with 0%nat by lia. simpl.
    pose proof (mmul_le_n m n e ltac:(lia)). mag_linear.
Qed.

(** V.6: if a, b are equimultiples (m) of e, f and the parts c, d
    subtracted are equimultiples (n) of e, f, the remainders x, y are
    either equal to e, f or equimultiples of them (namely m − n). *)
Theorem prop_V_6 m n a b c d e f x y :
  a = mmul m e -> b = mmul m f -> c = mmul n e -> d = mmul n f ->
  a = c + x -> b = d + y ->
  x = mmul (m - n) e /\ y = mmul (m - n) f.
Proof.
  intros -> -> -> -> Ea Eb. split; now apply remainder_multiple.
Qed.

End Props.

Section Prop4.
Context {M N : Type} `{Magnitude M} `{Magnitude N}.

(** V.4: if a : b :: c : d then m·a : n·b :: m·c : n·d for any
    equimultiples m of a, c and n of b, d.  Proof (Euclid): equimultiples
    p of m·a, m·c are equimultiples p·m of a, c (V.3); likewise for b, d. *)
Theorem prop_V_4 m n (a b : M) (c d : N) : m <> 0 -> n <> 0 ->
  proportional a b c d ->
  proportional (mmul m a) (mmul n b) (mmul m c) (mmul n d).
Proof.
  intros Hm Hn Pr p q Hp Hq.
  (* V.3, once for each pair *)
  rewrite (proj1 (prop_V_3 m p (mmul m a) a (mmul m a) a eq_refl eq_refl)).
  rewrite (proj1 (prop_V_3 n q (mmul n b) b (mmul n b) b eq_refl eq_refl)).
  rewrite (proj1 (prop_V_3 m p (mmul m c) c (mmul m c) c eq_refl eq_refl)).
  rewrite (proj1 (prop_V_3 n q (mmul n d) d (mmul n d) d eq_refl eq_refl)).
  apply Pr; lia.
Qed.

End Prop4.
