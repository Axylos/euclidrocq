(** * MagnitudeFacts.v: consequences of the magnitude axioms

    Everything here is derived from the fields of [Magnitude] alone
    (Euclid's Common Notions, in the form of Avigad, Dean & Mumma 2009,
    section 3.5).  No classical logic, no number systems: [mlt_total] is
    an axiom of the class, so case analysis on order is constructive.

    The decision tactic [mag_linear] lives in MagnitudeTactic.v, which
    re-exports this file. *)

Require Import Setoid Lia.
Require Export SystemE.Magnitude.

Section Facts.
Context {M : Type} `{Magnitude M}.
Local Open Scope mag_scope.
Implicit Types x y z w : M.

(** ** Sums *)

Lemma madd_0_r x : x + 0m = x.
Proof. rewrite madd_comm. apply madd_0_l. Qed.

Lemma madd_assoc_r x y z : (x + y) + z = x + (y + z).
Proof. symmetry. apply madd_assoc. Qed.

Lemma madd_comm_l x y z : x + (y + z) = y + (x + z).
Proof. rewrite !madd_assoc, (madd_comm x y). reflexivity. Qed.

Lemma madd_swap x y z w : (x + y) + (z + w) = (x + z) + (y + w).
Proof.
  rewrite <- !madd_assoc. f_equal. apply madd_comm_l.
Qed.

(** ** Strict order *)

Lemma mlt_asym x y : x < y -> ~ y < x.
Proof. intros H1 H2. exact (mlt_irrefl x (mlt_trans _ _ _ H1 H2)). Qed.

Lemma mlt_neq x y : x < y -> x <> y.
Proof. intros H1 ->. exact (mlt_irrefl _ H1). Qed.

Lemma madd_lt_mono_l x y z : x < y -> z + x < z + y.
Proof. intro. rewrite !(madd_comm z). now apply madd_lt_mono_r. Qed.

(** Common Notion 3 in the form of cancellation. *)
Lemma madd_cancel_r x y z : x + z = y + z -> x = y.
Proof.
  intro E. destruct (mlt_total x y) as [L|[Q|L]]; auto.
  - apply (madd_lt_mono_r _ _ z) in L. rewrite E in L.
    destruct (mlt_irrefl _ L).
  - apply (madd_lt_mono_r _ _ z) in L. rewrite E in L.
    destruct (mlt_irrefl _ L).
Qed.

Lemma madd_cancel_l x y z : z + x = z + y -> x = y.
Proof. rewrite !(madd_comm z). apply madd_cancel_r. Qed.

Lemma madd_lt_cancel_r x y z : x + z < y + z -> x < y.
Proof.
  intro L. destruct (mlt_total x y) as [L'|[Q|L']]; auto.
  - subst. destruct (mlt_irrefl _ L).
  - apply (madd_lt_mono_r _ _ z) in L'.
    destruct (mlt_irrefl _ (mlt_trans _ _ _ L L')).
Qed.

Lemma madd_lt_cancel_l x y z : z + x < z + y -> x < y.
Proof. rewrite !(madd_comm z). apply madd_lt_cancel_r. Qed.

Lemma madd_lt_mono x y z w : x < y -> z < w -> x + z < y + w.
Proof.
  intros L1 L2. apply (mlt_trans _ (y + z)).
  - now apply madd_lt_mono_r.
  - now apply madd_lt_mono_l.
Qed.

(** ** Non-strict order *)

Lemma mle_refl x : x <= x.
Proof. now right. Qed.

Lemma mle_lt_trans x y z : x <= y -> y < z -> x < z.
Proof. intros [L| -> ] L'; [exact (mlt_trans _ _ _ L L')|exact L']. Qed.

Lemma mlt_le_trans x y z : x < y -> y <= z -> x < z.
Proof. intros L [L'| <- ]; [exact (mlt_trans _ _ _ L L')|exact L]. Qed.

Lemma mle_trans x y z : x <= y -> y <= z -> x <= z.
Proof.
  intros [L| -> ] H2; [left; exact (mlt_le_trans _ _ _ L H2)|exact H2].
Qed.

Lemma mle_antisym x y : x <= y -> y <= x -> x = y.
Proof.
  intros [L|E] [L'|E']; auto.
  destruct (mlt_asym _ _ L L').
Qed.

Lemma mle_total x y : x <= y \/ y <= x.
Proof.
  destruct (mlt_total x y) as [L|[E|L]]; [left; left | left; right | right; left]; auto.
Qed.

Lemma mlt_mle x y : x < y -> x <= y.
Proof. now left. Qed.

Lemma mnot_lt_le x y : ~ x < y -> y <= x.
Proof.
  intro N. destruct (mlt_total x y) as [L|[E|L]].
  - destruct (N L).
  - now right.
  - now left.
Qed.

Lemma mnot_le_lt x y : ~ x <= y -> y < x.
Proof.
  intro N. destruct (mlt_total x y) as [L|[E|L]]; auto;
    destruct N; [now left | now right].
Qed.

Lemma mlt_not_le x y : x < y -> ~ y <= x.
Proof. intros L [L'|E]; [exact (mlt_asym _ _ L L')|subst; exact (mlt_irrefl _ L)]. Qed.

Lemma mle_not_lt x y : x <= y -> ~ y < x.
Proof. intros Le L. exact (mlt_not_le _ _ L Le). Qed.

(** Proof by contradiction is available constructively thanks to [mlt_total]. *)
Lemma mlt_by_contra x y : (y <= x -> False) -> x < y.
Proof.
  intro N. destruct (mlt_total x y) as [L|[E|L]]; auto;
    destruct N; [now right | now left].
Qed.

Lemma mle_by_contra x y : (y < x -> False) -> x <= y.
Proof.
  intro N. destruct (mlt_total x y) as [L|[E|L]]; [now left|now right|destruct (N L)].
Qed.

Lemma mneq_cases x y : x <> y -> x < y \/ y < x.
Proof.
  intro N. destruct (mlt_total x y) as [L|[E|L]]; auto. destruct (N E).
Qed.

Lemma mzero_le x : 0m <= x.
Proof. apply mle_by_contra, mzero_least. Qed.

Lemma mle_zero x : x <= 0m -> x = 0m.
Proof. intro. apply mle_antisym; auto using mzero_le. Qed.

Lemma madd_le_mono_r x y z : x <= y -> x + z <= y + z.
Proof. intros [L| -> ]; [left; now apply madd_lt_mono_r | now right]. Qed.

Lemma madd_le_mono_l x y z : x <= y -> z + x <= z + y.
Proof. intros [L| -> ]; [left; now apply madd_lt_mono_l | now right]. Qed.

Lemma madd_le_mono x y z w : x <= y -> z <= w -> x + z <= y + w.
Proof.
  intros L1 L2. apply (mle_trans _ (y + z)).
  - now apply madd_le_mono_r.
  - now apply madd_le_mono_l.
Qed.

Lemma madd_lt_le_mono x y z w : x < y -> z <= w -> x + z < y + w.
Proof.
  intros L1 L2. apply (mlt_le_trans _ (y + z)).
  - now apply madd_lt_mono_r.
  - now apply madd_le_mono_l.
Qed.

Lemma madd_le_lt_mono x y z w : x <= y -> z < w -> x + z < y + w.
Proof.
  intros L1 L2. rewrite (madd_comm x), (madd_comm y).
  now apply madd_lt_le_mono.
Qed.

Lemma madd_le_cancel_r x y z : x + z <= y + z -> x <= y.
Proof.
  intros [L|E]; [left; exact (madd_lt_cancel_r _ _ _ L)
               | right; exact (madd_cancel_r _ _ _ E)].
Qed.

Lemma madd_le_cancel_l x y z : z + x <= z + y -> x <= y.
Proof. rewrite !(madd_comm z). apply madd_le_cancel_r. Qed.

(** The whole is not less than the part (Common Notion 5). *)
Lemma mle_add_r x y : x <= x + y.
Proof.
  pose proof (madd_le_mono_l _ _ x (mzero_le y)) as L.
  now rewrite madd_0_r in L.
Qed.

Lemma mle_add_l x y : x <= y + x.
Proof. rewrite madd_comm. apply mle_add_r. Qed.

Lemma mlt_add_r x y : 0m < y -> x < x + y.
Proof.
  intro L. apply (madd_lt_mono_l _ _ x) in L. now rewrite madd_0_r in L.
Qed.

Lemma mlt_add_pos x y : x < x + y -> 0m < y.
Proof.
  intro L. apply (madd_lt_cancel_l _ _ x). now rewrite madd_0_r.
Qed.

Lemma madd_eq_0 x y : x + y = 0m -> x = 0m /\ y = 0m.
Proof.
  intro E. split; apply mle_zero; rewrite <- E;
    [apply mle_add_r | apply mle_add_l].
Qed.

Lemma mlt_add_weaken x y z : x + y < z -> x < z.
Proof. intro. eapply mle_lt_trans; [apply mle_add_r|eassumption]. Qed.

Lemma mle_add_weaken x y z : x + y <= z -> x <= z.
Proof. intro. eapply mle_trans; [apply mle_add_r|eassumption]. Qed.

(** ** Equimultiples *)

Lemma mmul_0 x : mmul 0 x = 0m.
Proof. reflexivity. Qed.

Lemma mmul_S n x : mmul (S n) x = x + mmul n x.
Proof. reflexivity. Qed.

Lemma mmul_1 x : mmul 1 x = x.
Proof. apply madd_0_r. Qed.

Lemma mmul_2 x : mmul 2 x = x + x.
Proof. simpl. now rewrite madd_0_r. Qed.

Lemma mmul_add_n m n x : mmul (m + n)%nat x = mmul m x + mmul n x.
Proof.
  induction m; simpl.
  - now rewrite madd_0_l.
  - now rewrite IHm, madd_assoc.
Qed.

Lemma mmul_zero n : mmul n (@mzero M _) = 0m.
Proof. induction n; simpl; [reflexivity|now rewrite IHn, madd_0_l]. Qed.

Lemma mmul_madd n x y : mmul n (x + y) = mmul n x + mmul n y.
Proof.
  induction n; simpl.
  - now rewrite madd_0_l.
  - rewrite IHn. apply madd_swap.
Qed.

Lemma mmul_mul m n x : mmul (m * n)%nat x = mmul m (mmul n x).
Proof.
  induction m; simpl; [reflexivity|]. now rewrite mmul_add_n, IHm.
Qed.

Lemma mmul_S_r n x : mmul (S n) x = mmul n x + x.
Proof. rewrite mmul_S. apply madd_comm. Qed.

Lemma mmul_le_mono n x y : x <= y -> mmul n x <= mmul n y.
Proof.
  intro L. induction n; simpl; [now right|]. now apply madd_le_mono.
Qed.

Lemma mmul_lt_mono n x y : n <> 0 -> x < y -> mmul n x < mmul n y.
Proof.
  intros N L. destruct n as [|n]; [congruence|]. simpl.
  apply madd_lt_le_mono; auto using mmul_le_mono, mlt_mle.
Qed.

Lemma mmul_eq_mono n x y : x = y -> mmul n x = mmul n y.
Proof. now intros ->. Qed.

Lemma mmul_le_n m n x : (m <= n)%nat -> mmul m x <= mmul n x.
Proof.
  intro L. replace n with (m + (n - m))%nat by lia.
  rewrite mmul_add_n. apply mle_add_r.
Qed.

Lemma mmul_lt_cancel n x y : mmul n x < mmul n y -> x < y.
Proof.
  intro L. apply mlt_by_contra. intro Le.
  exact (mle_not_lt _ _ (mmul_le_mono n _ _ Le) L).
Qed.

Lemma mmul_eq_cancel n x y : n <> 0 -> mmul n x = mmul n y -> x = y.
Proof.
  intros N E. destruct (mlt_total x y) as [L|[Q|L]]; auto;
    apply (mmul_lt_mono n) in L; auto; rewrite E in L; destruct (mlt_irrefl _ L).
Qed.

End Facts.
