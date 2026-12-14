(** * Euclid, Elements, Book I, Proposition 5

    "In isosceles triangles the angles at the base are equal to one
    another, and, if the equal straight lines be produced further, the
    angles under the base will be equal to one another."

    Port of LeanEuclid's Book/Prop05.lean.

    LeanEuclid's first step uses its extra construction rule
    [point_between_points_shorter_than] (not in the paper, so not an
    axiom here).  For a bound given by a segment pq it is proved below
    from the paper's rules and I.3.  The remaining steps are LeanEuclid's,
    with the angle and betweenness facts that LeanEuclid's SMT-backed
    [euclid_finish] finds by itself added as explicit [euclid_apply]
    steps ([equal_angles]: the same angle named by other points on its
    rays; betweenness lemmas from Tactics.v). *)

From SystemE Require Import Tactics Book1_Prop3 Book1_Prop4.

Section Prop5.
Context `{SystemE}.
Open Scope mag_scope.

(** LeanEuclid's [point_between_points_shorter_than] axiom, with the
    bound a segment pq: a point a strictly between b and c with ba < pq.
    Take y between p and q; if py < bc, cut off ba = py from bc (I.3);
    otherwise any point between b and c will do. *)
Lemma point_between_points_shorter_than : forall (L : Line) (b c p q : Point),
  distinct_points_on_line b c L /\ p <> q ->
  exists a : Point, on_line a L /\ between b a c /\ length b a < length p q.
Proof.
  euclid_intros.
  euclid_apply (line_from_points p q) as PQ.
  euclid_apply (exists_point_between_points_not_on_line PQ p q nil nil nil) as y.
  euclid_apply (exists_point_between_points_not_on_line L b c nil nil nil) as x.
  euclid_cases (length p y < length b c).
  - euclid_apply (proposition_3 b c p y L PQ) as a.
    exists a.
    euclid_finish.
  - exists x.
    euclid_finish.
Qed.

Theorem proposition_5 : forall (a b c d e : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ length a b = length a c /\
  between a b d /\ between a c e ->
  angle a b c = angle a c b /\ angle c b d = angle b c e.
Proof.
  euclid_intros.
  euclid_apply (point_between_points_shorter_than AB b d c e) as f.
  euclid_apply (between_inner_l a b f d).
  euclid_apply (proposition_3 a e f a AC AB) as g.
  euclid_apply (between_of_lt a c g e).
  euclid_apply (line_from_points c f) as FC.
  euclid_apply (line_from_points b g) as GB.
  euclid_apply (equal_angles a f b c g AB AC).
  euclid_apply (proposition_4 a f c a g b AB FC AC AC GB AB).
  euclid_apply (equal_angles f b a c c AB FC).
  euclid_apply (equal_angles g c a b b AC GB).
  euclid_apply (proposition_4 f b c g c b AB BC FC AC BC GB).
  euclid_apply (sum_angles_onlyif b a g c AB GB).
  euclid_apply (sum_angles_onlyif c a f b AC FC).
  euclid_apply (equal_angles b c c d f BC AB).
  euclid_apply (equal_angles c b b e g BC AC).
  euclid_finish.
Qed.

(** A restriction of [proposition_5]: produce ab and ac to d and e,
    then apply it. *)
Theorem proposition_5' : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ length a b = length a c ->
  angle a b c = angle a c b.
Proof.
  euclid_intros.
  euclid_apply (extend_point AB a b) as d.
  euclid_apply (extend_point AC a c) as e.
  euclid_apply (proposition_5 a b c d e AB BC AC).
  euclid_finish.
Qed.

End Prop5.

Print Assumptions point_between_points_shorter_than.
Print Assumptions proposition_5.
Print Assumptions proposition_5'.
