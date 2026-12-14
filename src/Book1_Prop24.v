(** * Euclid, Elements, Book I, Proposition 24

    "If two triangles have the two sides equal to two sides respectively,
    but have the one of the angles contained by the equal straight lines
    greater than the other, they will also have the base greater than the
    base."

    Port of LeanEuclid's Book/Prop24.lean, step for step: on de at d
    construct the angle edg equal to bac, on f's side (I.23'), with
    dg = ac = df; then eg = bc (I.4) and the triangle dfg is isosceles
    (I.5); then, by cases:
      - d and g on the same side of ef (Euclid's case): the angle efg is
        greater than dfg = dgf, which is greater than egf, so eg > ef
        (I.19);
      - g on ef (omitted by Euclid): f is between e and g;
      - d and g on opposite sides of ef (omitted by Euclid; LeanEuclid's
        argument): produce gf to h; the angles about f (I.13 twice, and
        I.17 for the triangles dge and dfe) show that efg is greater than
        egf, so again eg > ef (I.19).
    Differences from LeanEuclid:
      - LeanEuclid finds g with its extra axiom [extend_point_longer]
        followed by I.3.  Here g is where the circle with centre d through
        f meets the line dg' beyond d from a point p (with d between g'
        and p), so dg = df directly, and g is on the ray dg'
        ([between_not_trans]).
      - The goal is refuted ([euclid_by_contra]) before the case split, so
        that LeanEuclid's classical [by_cases] on same-side facts is the
        constructive [euclid_cases] under a goal of [False].
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: the angle edg is edg' ([equal_angles]) and g is
        on f's side of de ([same_side_pigeon_hole]); g is not on df
        ([equal_angles]); e is on f's side of dg, and in the cases, e on
        d's side of fg, or d on f's side of eg ([triple_incidence_2]);
        the angle sums at f and g ([sum_angles_onlyif]); the angle efd is
        not zero ([angle_pos]); and the order of e, f, g on one line
        ([between_points]). *)

From SystemE Require Import Tactics Book1_Prop4 Book1_Prop5 Book1_Prop13 Book1_Prop17 Book1_Prop19 Book1_Prop23.

Section Prop24.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_24 : forall (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  form_triangle a b c AB BC AC /\ form_triangle d e f DE EF DF /\
  length a b = length d e /\ length a c = length d f /\
  angle e d f < angle b a c ->
  length e f < length b c.
Proof.
  euclid_intros.
  euclid_apply (proposition_23' d e a b c f DE AB AC) as g'.
  euclid_apply (line_from_points d g') as DG.
  euclid_apply (extend_point DG g' d) as p.
  euclid_apply (circle_from_points d f) as γ.
  euclid_apply (intersection_circle_line_extending_points γ DG d p) as g.
  euclid_apply (between_not_trans p d g' g).
  euclid_apply (equal_angles d e e g' g DE DG).
  euclid_apply (same_side_pigeon_hole p g g' DE).
  euclid_assert (same_side g f DE).
  euclid_have (~ on_line g DF).
  { intro. euclid_apply (equal_angles d e e f g DE DF). euclid_finish. }
  euclid_apply (line_from_points e g) as EG.
  euclid_apply (line_from_points f g) as FG.
  euclid_apply (proposition_4 a b c d e g AB BC AC DE EG DG).
  euclid_apply (proposition_5' d g f DG FG DF).
  euclid_have (~ same_side g e DF).
  { intro. euclid_apply (sum_angles_onlyif d e f g DE DF). euclid_finish. }
  euclid_apply (triple_incidence_2 DE DF DG d e f g).
  euclid_by_contra.
  euclid_cases (same_side d g EF).
  - euclid_apply (triple_incidence_2 EF DF FG f e d g).
    euclid_apply (sum_angles_onlyif g d f e DG FG).
    euclid_apply (sum_angles_onlyif f e g d EF FG).
    euclid_apply (angle_pos f e d EF).
    euclid_apply (proposition_19 e f g EF FG EG).
    euclid_finish.
  - euclid_cases (on_line g EF).
    + euclid_apply (between_points e f g EF).
      euclid_finish.
    + euclid_apply (extend_point FG g f) as h.
      euclid_apply (proposition_13 d f g h DF FG).
      euclid_apply (proposition_13 e f g h EF FG).
      euclid_apply (same_side_pigeon_hole g d h EF).
      euclid_assert (same_side d h EF).
      euclid_apply (same_side_pigeon_hole g e h DF).
      euclid_assert (same_side e h DF).
      euclid_apply (sum_angles_onlyif f e d h EF DF).
      euclid_apply (triple_incidence_2 DE EF EG e d f g).
      euclid_apply (sum_angles_onlyif g d e f DG EG).
      euclid_apply (proposition_17 d g e DG EG DE).
      euclid_apply (proposition_17 d f e DF EF DE).
      euclid_apply (proposition_19 e f g EF FG EG).
      euclid_finish.
Qed.

End Prop24.

Print Assumptions proposition_24.
