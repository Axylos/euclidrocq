(** * MagnitudeItauto.v: [mag_linear] as the theory solver of itauto

    [itauto mag_linear] (Cdcl.Itauto) handles the propositional structure
    (case splits on \/, ->, /\) and calls [mag_linear] on conjunctions of
    magnitude literals.  The [DecP2] instances below tell itauto that < and
    = on a magnitude type are decidable (from [mlt_total], constructively),
    so it may reason by cases on them, as Euclid does. *)

Require Export SystemE.MagnitudeTactic.
Require Export Cdcl.Itauto.

(** Stated at the universe of the class itself: itauto's plugin cannot add
    universe constraints when it applies an instance, so the instance must
    already fit every magnitude type [M : Type] with [Magnitude M]. *)
Lemma mlt_dec (M : Type@{Magnitude.u0}) `{Magnitude M} (x y : M) : mlt x y \/ ~ mlt x y.
Proof.
  destruct (mlt_total x y) as [L|[E|L]]; [now left|right..].
  - subst. apply mlt_irrefl.
  - intro L'. exact (mlt_asym _ _ L L').
Qed.

Lemma meq_dec (M : Type@{Magnitude.u0}) `{Magnitude M} (x y : M) : x = y \/ x <> y.
Proof.
  destruct (mlt_total x y) as [L|[E|L]]; [right|now left|right].
  - now apply mlt_neq.
  - intros ->. exact (mlt_irrefl _ L).
Qed.

#[export]
Instance DecP2_mlt (M : Type@{Magnitude.u0}) `{Magnitude M} : DecP2 (@mlt M _) := mlt_dec M.
#[export]
Instance DecP2_meq (M : Type@{Magnitude.u0}) `{Magnitude M} : DecP2 (@eq M) := meq_dec M.

(** [mag_tauto]: propositional reasoning over linear magnitude facts. *)
Ltac mag_tauto := itauto mag_linear.
