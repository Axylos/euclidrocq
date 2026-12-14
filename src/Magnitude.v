(** * Magnitude.v: Euclid's magnitudes, with no number system

    Segments, angles and areas are each a type of magnitude. Following
    Avigad, Dean & Mumma, "A formal system for Euclid's Elements" (2009),
    section 3.5, a magnitude type is the nonnegative part of a linearly
    ordered abelian group: + is associative and commutative with identity 0,
    < is a linear order with least element 0, and adding preserves <.
    These are Euclid's Common Notions; there are no reals, no coordinates,
    no multiplication of magnitudes.

    This file is the shared interface. Facts and tactics about magnitudes
    live in MagnitudeFacts.v; don't change the fields of [Magnitude]
    without updating every file that builds on it. *)

Class Magnitude (M : Type) := {
  mzero : M;
  madd : M -> M -> M;
  mlt : M -> M -> Prop;

  madd_assoc : forall x y z, madd x (madd y z) = madd (madd x y) z;
  madd_comm : forall x y, madd x y = madd y x;
  madd_0_l : forall x, madd mzero x = x;

  mlt_irrefl : forall x, ~ mlt x x;
  mlt_trans : forall x y z, mlt x y -> mlt y z -> mlt x z;
  mlt_total : forall x y, mlt x y \/ x = y \/ mlt y x;
  mzero_least : forall x, ~ mlt x mzero;

  madd_lt_mono_r : forall x y z, mlt x y -> mlt (madd x z) (madd y z)
}.

Arguments mzero {M _}.

Declare Scope mag_scope.
Delimit Scope mag_scope with mag.

Notation "'0m'" := mzero : mag_scope.
Infix "+" := madd : mag_scope.
Infix "<" := mlt : mag_scope.
Notation "x <= y" := (mlt x y \/ x = y) : mag_scope.
Notation "x > y" := (mlt y x) (only parsing) : mag_scope.
Notation "x >= y" := (mlt y x \/ y = x) (only parsing) : mag_scope.

(** Euclid's equimultiples: [mmul n x] is x added to itself n times.
    Counting with nat, not multiplying magnitudes. *)
Fixpoint mmul {M} `{Magnitude M} (n : nat) (x : M) : M :=
  match n with
  | O => mzero
  | S k => madd x (mmul k x)
  end.
