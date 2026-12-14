(** * Euclid, Elements, Book I, Proposition 1

    "On a given finite straight line to construct an equilateral triangle."

    Port of LeanEuclid's Book/Prop01.lean.  The statement is LeanEuclid's:
    given distinct points a, b on a line AB there is a point c with
    ca = ab and cb = ab ([length] is the magnitude of a segment).

    The proof follows Euclid step by step:
      - with centre a and distance ab describe the circle BCD (Post. 3);
      - with centre b and distance ba describe the circle ACE (Post. 3);
      - from the point c in which the circles cut one another ...
      - since a is the centre of BCD, ac = ab (Def. 15);
      - since b is the centre of ACE, bc = ba (Def. 15);
      - therefore ca = ab and cb = ab (C.N. 1).
    That the circles meet at all (which Euclid leaves to the diagram) is
    the side condition of [intersection_circles]; [euclid_apply] discharges
    it automatically.

    [proposition_1'] (also in LeanEuclid) additionally puts c on the side
    of AB opposite a given point x; later propositions use it. *)

From SystemE Require Import Tactics.

Section Prop1.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_1 : forall (a b : Point) (AB : Line),
  distinct_points_on_line a b AB ->
  exists c : Point, length c a = length a b /\ length c b = length a b.
Proof.
  euclid_intros.
  euclid_apply (circle_from_points a b) as BCD.
  euclid_apply (circle_from_points b a) as ACE.
  euclid_apply (intersection_circles BCD ACE) as c.
  euclid_apply (point_on_circle_onlyif a b c BCD).
  euclid_apply (point_on_circle_onlyif b a c ACE).
  exists c.
  euclid_finish.
Qed.

Theorem proposition_1' : forall (a b x : Point) (AB : Line),
  distinct_points_on_line a b AB /\ ~ on_line x AB ->
  exists c : Point, length c a = length a b /\ length c b = length a b /\
                    opposite_sides c x AB.
Proof.
  euclid_intros.
  euclid_apply (circle_from_points a b) as BCD.
  euclid_apply (circle_from_points b a) as ACE.
  euclid_apply (intersection_opposite_side BCD ACE x a b AB) as c.
  euclid_apply (point_on_circle_onlyif a b c BCD).
  euclid_apply (point_on_circle_onlyif b a c ACE).
  exists c.
  euclid_finish.
Qed.

End Prop1.

Print Assumptions proposition_1.
Print Assumptions proposition_1'.
