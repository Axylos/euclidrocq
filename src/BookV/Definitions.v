(** * BookV/Definitions.v: Book V's definitions, as relations

    Ratios are NOT objects here (HANDOFF §4.1a, trap T10): "a has to b the
    same ratio as c to d" is a relation between four magnitudes, the
    first two of one kind M and the last two of a kind N, possibly
    different (a ratio of segments may equal a ratio of areas, VI.1).

    Equimultiples are [mmul n] with n <> 0: Euclid's multiples are
    "multiplied" magnitudes, never the zero multiple. *)

Require Import Arith Lia.
Require Export SystemE.BookV.Foundations.

Local Open Scope mag_scope.

(** "Alike exceed, are alike equal, or alike fall short" (Def V.5),
    for two pairs that may be of different kinds. *)
Definition alike {M N} `{Magnitude M} `{Magnitude N} (x y : M) (u v : N) : Prop :=
  (x < y <-> u < v) /\ (x = y <-> u = v) /\ (y < x <-> v < u).

(** Definition V.4: magnitudes "have a ratio" when each, multiplied,
    can exceed the other. *)
Definition has_ratio {M} `{Magnitude M} (a b : M) : Prop :=
  (exists m, b < mmul m a) /\ (exists n, a < mmul n b).

(** Definitions V.5–6: a : b :: c : d ("proportional"). *)
Definition proportional {M N} `{Magnitude M} `{Magnitude N}
    (a b : M) (c d : N) : Prop :=
  forall m n, m <> 0 -> n <> 0 ->
    alike (mmul m a) (mmul n b) (mmul m c) (mmul n d).

(** Definition V.7: a : b > c : d when some equimultiples m·a, m·c and
    n·b, n·d have m·a exceeding n·b while m·c does not exceed n·d. *)
Definition greater_ratio {M N} `{Magnitude M} `{Magnitude N}
    (a b : M) (c d : N) : Prop :=
  exists m n, m <> 0 /\ n <> 0 /\ mmul n b < mmul m a /\ mmul m c <= mmul n d.

(** Definition V.8: three terms in (continued) proportion, a : b :: b : c. *)
Definition continued_proportion {M} `{Magnitude M} (a b c : M) : Prop :=
  proportional a b b c.

(** Definitions V.9–10: x : y is the duplicate (triplicate) of a : b.
    A relation, witnessed by the continued proportionals (trap T11). *)
Definition duplicate_ratio {M N} `{Magnitude M} `{Magnitude N}
    (x y : N) (a b : M) : Prop :=
  exists c, proportional a b b c /\ proportional x y a c.

Definition triplicate_ratio {M N} `{Magnitude M} `{Magnitude N}
    (x y : N) (a b : M) : Prop :=
  exists c d, proportional a b b c /\ proportional b c c d /\ proportional x y a d.

(** ** Basic facts about [alike] *)

Section Alike.
Context {M N P : Type} `{Magnitude M} `{Magnitude N} `{Magnitude P}.

Lemma alike_refl (x y : M) : alike x y x y.
Proof. repeat split; tauto. Qed.

Lemma alike_sym (x y : M) (u v : N) : alike x y u v -> alike u v x y.
Proof. unfold alike. tauto. Qed.

Lemma alike_trans (x y : M) (u v : N) (s t : P) :
  alike x y u v -> alike u v s t -> alike x y s t.
Proof. unfold alike. tauto. Qed.

(** Euclid only ever checks the three forward implications; the
    converses follow from trichotomy of the order on M. *)
Lemma alike_of_forward (x y : M) (u v : N) :
  (x < y -> u < v) -> (x = y -> u = v) -> (y < x -> v < u) -> alike x y u v.
Proof.
  intros F1 F2 F3. unfold alike.
  repeat split; auto; intro K;
    destruct (mlt_total x y) as [L|[E|L]]; auto.
  - apply F2 in E. subst. destruct (mlt_irrefl _ K).
  - apply F3 in L. destruct (mlt_asym _ _ K L).
  - apply F1 in L. subst. destruct (mlt_irrefl _ L).
  - apply F3 in L. subst. destruct (mlt_irrefl _ L).
  - apply F1 in L. destruct (mlt_asym _ _ K L).
  - apply F2 in E. subst. destruct (mlt_irrefl _ K).
Qed.

Lemma alike_le (x y : M) (u v : N) : alike x y u v -> (x <= y <-> u <= v).
Proof.
  intros (A1 & A2 & _). split; intros [L|E]; [left|right|left|right]; tauto.
Qed.

End Alike.

(** ** Basic facts about proportion and greater ratio *)

Section Basic.
Context {M N : Type} `{Magnitude M} `{Magnitude N}.
Implicit Types a b : M.
Implicit Types c d : N.

Lemma proportional_refl a b : proportional a b a b.
Proof. intros m n _ _. apply alike_refl. Qed.

Lemma proportional_sym a b c d : proportional a b c d -> proportional c d a b.
Proof. intros Pr m n Hm Hn. apply alike_sym, Pr; assumption. Qed.

(** Unit multiples (m = n = 1). *)
Lemma proportional_unit a b c d :
  proportional a b c d -> alike a b c d.
Proof.
  intro Pr. specialize (Pr 1 1 ltac:(lia) ltac:(lia)). now rewrite !mmul_1 in Pr.
Qed.

(** A proportion and a greater ratio exclude each other. *)
Lemma proportional_not_greater a b c d :
  proportional a b c d -> ~ greater_ratio a b c d.
Proof.
  intros Pr (m & n & Hm & Hn & L1 & L2).
  destruct (Pr m n Hm Hn) as (_ & _ & A3).
  apply A3 in L1. exact (mlt_not_le _ _ L1 L2).
Qed.

Lemma proportional_not_greater' a b c d :
  proportional a b c d -> ~ greater_ratio c d a b.
Proof.
  intros Pr (m & n & Hm & Hn & L1 & L2).
  destruct (Pr m n Hm Hn) as (_ & _ & A3).
  apply A3 in L1. exact (mlt_not_le _ _ L1 L2).
Qed.

(** a : b > c : d and c : d > a : b exclude each other (no Archimedes,
    no positivity needed). *)
Lemma greater_ratio_asym a b c d :
  greater_ratio a b c d -> ~ greater_ratio c d a b.
Proof.
  intros (m & n & Hm & Hn & L1 & L2) (p & q & Hp & Hq & L3 & L4).
  (* p·(m a) > p·(n b) and m·(p a) <= m·(q b):  p n < m q *)
  assert (K1 : (p * n < m * q)%nat).
  { apply (mmul_lt_n_inv _ _ b).
    eapply mlt_le_trans.
    - rewrite mmul_mul. apply (mmul_lt_mono p); [exact Hp|exact L1].
    - rewrite (Nat.mul_comm m q), !mmul_mul, (mmul_comm_mul q m).
      rewrite mmul_comm_mul. apply mmul_le_mono. exact L4. }
  assert (K2 : (m * q < p * n)%nat).
  { apply (mmul_lt_n_inv _ _ d).
    eapply mlt_le_trans.
    - rewrite mmul_mul. apply (mmul_lt_mono m); [exact Hm|exact L3].
    - rewrite (Nat.mul_comm p n), !mmul_mul, (mmul_comm_mul n p).
      rewrite mmul_comm_mul. apply mmul_le_mono. exact L2. }
  lia.
Qed.

(** Build a proportion from Euclid's three forward implications. *)
Lemma proportional_of_forward a b c d :
  (forall m n, m <> 0 -> n <> 0 ->
     (mmul m a < mmul n b -> mmul m c < mmul n d) /\
     (mmul m a = mmul n b -> mmul m c = mmul n d) /\
     (mmul n b < mmul m a -> mmul n d < mmul m c)) ->
  proportional a b c d.
Proof.
  intros F m n Hm Hn. destruct (F m n Hm Hn) as (F1 & F2 & F3).
  apply alike_of_forward; assumption.
Qed.

End Basic.

(** Positive magnitudes of one kind have a ratio (Def V.4). *)
Lemma has_ratio_pos {M} `{Magnitude M} `{!Archimedean M} (a b : M) :
  0m < a -> 0m < b -> has_ratio a b.
Proof. intros Pa Pb. split; apply archimedes; assumption. Qed.
