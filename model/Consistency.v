(** * Consistency.v: System E has a model (the Cartesian plane R^2)

    Assembles the six instances of the analytic model (R2.v, Transfer.v,
    Superp.v) into one [SystemE] instance.  Hence the axioms of
    src/SystemE_Core.v are consistent relative to Coq + the axioms printed
    below (Coq's standard real-number axioms and excluded middle).

    Print Assumptions SystemE_consistent:
      ClassicalDedekindReals.sig_not_dec
      ClassicalDedekindReals.sig_forall_dec
      FunctionalExtensionality.functional_extensionality_dep
      Classical_Prop.classic
    (the first three are the axioms of the standard library's Reals). *)

From SystemE Require Import SystemE_Core.
From SystemEModel Require Import R2 Transfer Superp.

#[export] Instance R2_SystemE : SystemE := {
  e_signature := R2_sig;
  e_constructions := R2_constructions;
  e_diagrammatic := R2_diagrammatic;
  e_metric := R2_metric;
  e_transfer := R2_transfer;
  e_superposition := R2_superposition
}.

Theorem SystemE_model : exists (H : SystemE), True.
Proof. exists R2_SystemE; exact I. Qed.

(** The axioms do not refute themselves: no proof of False can be built
    uniformly from an arbitrary model of System E. *)
Theorem SystemE_consistent : ~ (forall H : SystemE, False).
Proof. intro F; exact (F R2_SystemE). Qed.

Print Assumptions SystemE_consistent.
