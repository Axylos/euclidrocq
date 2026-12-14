(** * Euclid, Elements, Book I, Proposition 2

    "To place at a given point (as an extremity) a straight line equal to
    a given straight line."

    Port of LeanEuclid's Book/Prop02.lean.  Given a point a and a segment
    bc (b ≠ c), there is a point l with al = bc.  [proposition_2] assumes
    a ≠ b as Euclid tacitly does; [proposition_2'] drops that assumption
    (if a = b, take l = c).

    Euclid's construction:
      - join ab, and on it construct the equilateral triangle dab (I.1);
      - produce da, db to lines AE, BF (Post. 2);
      - with centre b and distance bc describe the circle CGH, meeting BF
        beyond b at g (Post. 3);
      - with centre d and distance dg describe the circle GKL, meeting AE
        beyond a at l (Post. 3);
      - then bc = bg and dl = dg (Def. 15), and since da = db, the
        remainder al equals the remainder bg (C.N. 3), so al = bc (C.N. 1). *)

From SystemE Require Import Tactics Book1_Prop1.

Section Prop2.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_2 : forall (a b c : Point) (BC : Line),
  distinct_points_on_line b c BC /\ a <> b ->
  exists l : Point, length a l = length b c.
Proof.
  euclid_intros.
  euclid_apply (line_from_points a b) as AB.
  euclid_apply (proposition_1 a b AB) as d.
  euclid_apply (line_from_points d a) as AE.
  euclid_apply (line_from_points d b) as BF.
  euclid_apply (circle_from_points b c) as CGH.
  euclid_apply (intersection_circle_line_extending_points CGH BF b d) as g.
  euclid_apply (circle_from_points d g) as GKL.
  euclid_apply (intersection_circle_line_extending_points GKL AE a d) as l.
  euclid_apply (point_on_circle_onlyif b c g CGH).
  euclid_apply (point_on_circle_onlyif d l g GKL).
  euclid_apply (between_if l a d).
  euclid_apply (between_if g b d).
  exists l.
  euclid_finish.
Qed.

(** The extension of [proposition_2] to the case where a and b may
    coincide.  LeanEuclid splits on [a = b] classically; here the split is
    [euclid_cases], which is constructive (point equality is decided by
    comparing the length ab with zero). *)
Theorem proposition_2' : forall (a b c : Point) (BC : Line),
  distinct_points_on_line b c BC ->
  exists l : Point, length a l = length b c.
Proof.
  euclid_intros.
  euclid_cases (a = b).
  - exists c. euclid_finish.
  - euclid_apply (proposition_2 a b c BC) as l.
    exists l. euclid_finish.
Qed.

End Prop2.

Print Assumptions proposition_2.
Print Assumptions proposition_2'.
