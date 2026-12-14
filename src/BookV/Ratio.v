(** * BookV/Ratio.v: ratios as a setoid (introduced only after V.11)

    HANDOFF §4.1a / trap T10: treating a ratio as an object, and
    rewriting with ratios, presupposes that "having the same ratio" is
    an equivalence, i.e. V.11 (transitivity) together with the trivial
    reflexivity and symmetry of Def V.5.  Having proved V.11
    ([prop_V_11]), we may now package a ratio as a pair of magnitudes of
    one kind, compared by [proportional].  No new axiom: a [Ratio] is
    just a pair, and equality of ratios is the setoid [ratio_eq].

    [same_ratio] compares ratios of two possibly different kinds, and is
    compatible with [ratio_eq] on each side; so is [ratio_gt]
    (Def V.7), by V.13 and its mirror form. *)

Require Import Setoid Morphisms.
Require Export SystemE.BookV.Prop12_16.

Local Open Scope mag_scope.

Record Ratio (M : Type) `{Magnitude M} := ratio_of {
  antecedent : M;   (* Def V.11 *)
  consequent : M
}.
Arguments ratio_of {M _} antecedent consequent.
Arguments antecedent {M _} r.
Arguments consequent {M _} r.

Definition same_ratio {M N} `{Magnitude M} `{Magnitude N}
    (r : Ratio M) (s : Ratio N) : Prop :=
  proportional (antecedent r) (consequent r) (antecedent s) (consequent s).

Definition ratio_eq {M} `{Magnitude M} (r s : Ratio M) : Prop := same_ratio r s.

Definition ratio_gt {M N} `{Magnitude M} `{Magnitude N}
    (r : Ratio M) (s : Ratio N) : Prop :=
  greater_ratio (antecedent r) (consequent r) (antecedent s) (consequent s).

(** Invertendo as an operation on ratios (V.7, Porism). *)
Definition ratio_inv {M} `{Magnitude M} (r : Ratio M) : Ratio M :=
  ratio_of (consequent r) (antecedent r).

Infix "==r" := ratio_eq (at level 70) : mag_scope.

Section Setoid.
Context {M N : Type} `{Magnitude M} `{Magnitude N}.

#[export] Instance ratio_eq_equiv : Equivalence (@ratio_eq M _).
Proof.
  split.
  - intros [a b]. apply proportional_refl.
  - intros [a b] [c d]. apply proportional_sym.
  - intros [a b] [c d] [e f]. apply prop_V_11.            (* V.11 *)
Qed.

#[export] Instance same_ratio_proper :
  Proper (@ratio_eq M _ ==> @ratio_eq N _ ==> iff) same_ratio.
Proof.
  intros [a b] [a' b'] E1 [c d] [c' d'] E2. unfold ratio_eq, same_ratio in *; simpl in *.
  split; intro Pr.
  - apply (prop_V_11 _ _ a b); [now apply proportional_sym|].
    now apply (prop_V_11 _ _ c d).
  - apply (prop_V_11 _ _ a' b'); [exact E1|].
    apply (prop_V_11 _ _ c' d'); [exact Pr|]. now apply proportional_sym.
Qed.

#[export] Instance ratio_gt_proper :
  Proper (@ratio_eq M _ ==> @ratio_eq N _ ==> iff) ratio_gt.
Proof.
  intros [a b] [a' b'] E1 [c d] [c' d'] E2. unfold ratio_eq, same_ratio, ratio_gt in *; simpl in *.
  split; intro G.
  - apply (prop_V_13 _ _ a b); [now apply proportional_sym|].   (* V.13 *)
    now apply (prop_V_13_r _ _ c d).
  - apply (prop_V_13 _ _ a' b'); [exact E1|].
    apply (prop_V_13_r _ _ c' d'); [exact G|]. now apply proportional_sym.
Qed.

#[export] Instance ratio_inv_proper : Proper (@ratio_eq M _ ==> @ratio_eq M _) ratio_inv.
Proof. intros [a b] [c d] E. apply prop_V_7_cor, E. Qed.

End Setoid.

(** A check that rewriting works: V.13 restated by [rewrite]. *)
Example ratio_rewrite_V_13 {M N} `{Magnitude M} `{Magnitude N}
    (r r' : Ratio M) (s : Ratio N) :
  r ==r r' -> ratio_gt r' s -> ratio_gt r s.
Proof. intros E G. rewrite E. exact G. Qed.

Example ratio_rewrite_V_11 {M N} `{Magnitude M} `{Magnitude N}
    (r r' : Ratio M) (s : Ratio N) :
  r ==r r' -> same_ratio r' s -> same_ratio r s.
Proof. intros E P. now rewrite E. Qed.
