(** * model/BookV.v: the analytic model satisfies Book V's two axioms

    HANDOFF §6: every new axiom needs the model extended.  Book V adds
    [MagnitudeDiff] (differences exist) and [Archimedean] (Def V.4),
    both in src/BookV/Foundations.v.  Here they are proved for the
    model's magnitude type NN (nonnegative reals, model/R2.v), which
    interprets Segment, Angle and Area alike.  So R2_SystemE together
    with these instances is a model of Books I–V's assumptions.

    Reals are allowed here only (model/ is never imported by src/). *)

From Coq Require Import Reals Lra Lia.
From SystemE Require Import BookV.Foundations.
From SystemEModel Require Import R2.
Open Scope R_scope.

Lemma NN_mmul_val n (x : NN) : val (mmul n x) = INR n * val x.
Proof.
  induction n as [|n IH].
  - simpl. unfold val, nn0, mkNN. simpl. ring.
  - change (mmul (S n) x) with (nnadd x (mmul n x)).
    unfold nnadd at 1. unfold val at 1. simpl proj1_sig. fold (val x) (val (mmul n x)).
    rewrite IH, S_INR. ring.
Qed.

#[export, refine] Instance NN_diff : MagnitudeDiff NN := {}.
Proof.
  intros x y L. change (val x < val y) in L.
  assert (H : 0 <= val y - val x) by lra.
  exists (mkNN (val y - val x) H). apply NN_eq.
  change (val x + (val y - val x) = val y). ring.
Qed.

#[export, refine] Instance NN_archimedean : Archimedean NN := {}.
Proof.
  intros x y L. change (0 < val x) in L.
  destruct (INR_unbounded (val y / val x)) as [n Hn].
  exists n. change (val y < val (mmul n x)). rewrite NN_mmul_val.
  apply (Rmult_lt_reg_r (/ val x)); [now apply Rinv_0_lt_compat|].
  rewrite Rmult_assoc, Rinv_r by lra. rewrite Rmult_1_r. exact Hn.
Qed.

(** Consistency of Books I–V's assumptions: the model is a SystemE
    (model/Consistency.v) whose magnitude type also satisfies the two
    Book V classes. *)
Definition BookV_model : MagnitudeDiff NN * Archimedean NN :=
  (NN_diff, NN_archimedean).

Print Assumptions NN_diff.
Print Assumptions NN_archimedean.
