(** * Euclid, Elements, Book I, Proposition 22

    "Out of three straight lines, which are equal to three given straight
    lines, to construct a triangle: thus it is necessary that two of the
    straight lines taken together in any manner should be greater than
    the remaining one."

    Port of LeanEuclid's Book/Prop22.lean (proposition_22 and the
    variants 22' and 22'' used by I.23).  Euclid's construction: on a
    straight line set out df = A, fg = B, gh = C in order; the circle with
    centre f through d and the circle with centre g through h meet at k;
    then fk = A, fg = B, kg = C.
    Differences from LeanEuclid:
      - LeanEuclid lays off the three lengths with its extra axiom
        [extend_point_longer] followed by I.3.  Here each length is
        carried to its starting point by I.2 ([proposition_2']) and laid
        off along the line by a circle ([intersection_circle_line_extending_points]),
        which is Euclid's own Post. 2/3 construction.  In
        [proposition_22] the straight line set out is the given line A
        itself, with f = a and d = a' (so A is already in place).
      - That the two circles meet, which LeanEuclid's SMT-backed
        [euclid_apply] finds by itself, is the lemma [p22_circles]: take
        i, the second point of the circle about g on the line (beyond g
        from h, as LeanEuclid's i); i is inside the circle about f (fi is
        B - C, C - B or 0, each less than A: [between_points],
        [between_not_trans]) and h is outside it (fh = B + C > A), so the
        circles intersect ([intersection_circle_circle_1]).
      - In 22' and 22'', g lies on the ray fe because both g and e are on
        the far side of f from a point e' with f between e and e'
        ([between_not_trans]). *)

From SystemE Require Import Tactics Book1_Prop2.

Section Prop22.
Context `{SystemE}.
Open Scope mag_scope.

Lemma p22_circles : forall (d f g h : Point) (L : Line) (α β : Circle),
  on_line f L /\ on_line g L /\ between d f g /\ between f g h /\
  is_centre f α /\ on_circle d α /\ is_centre g β /\ on_circle h β /\
  length f g < length f d + length g h /\
  length f d < length f g + length g h /\
  length g h < length f d + length f g ->
  circles_intersect β α.
Proof.
  euclid_intros.
  euclid_apply (intersection_circle_line_extending_points β L g h) as i.
  euclid_have (length f i < length f d).
  { euclid_cases (i = f).
    - euclid_finish.
    - euclid_apply (between_not_trans h g f i).
      euclid_apply (between_points f i g L).
      euclid_by_contra.
      euclid_finish. }
  euclid_apply (point_in_circle_if f d i α).
  euclid_have (~ inside_circle h α).
  { intro. euclid_apply (point_in_circle_onlyif f d h α). euclid_finish. }
  euclid_have (~ on_circle h α).
  { intro. euclid_apply (point_on_circle_onlyif f d h α). euclid_finish. }
  euclid_apply (intersection_circle_circle_1 i h β α).
  euclid_finish.
Qed.

Theorem proposition_22 : forall (a a' b b' c c' : Point) (A B C : Line),
  distinct_points_on_line a a' A /\ distinct_points_on_line b b' B /\
  distinct_points_on_line c c' C /\
  length c c' < length a a' + length b b' /\
  length b b' < length a a' + length c c' /\
  length a a' < length b b' + length c c' ->
  exists k f g : Point, length f k = length a a' /\ length f g = length b b' /\
                        length k g = length c c'.
Proof.
  euclid_intros.
  euclid_apply (proposition_2' a b b' B) as l1.
  euclid_apply (circle_from_points a l1) as γ.
  euclid_apply (intersection_circle_line_extending_points γ A a a') as g.
  euclid_apply (proposition_2' g c c' C) as l3.
  euclid_apply (circle_from_points g l3) as β.
  euclid_apply (intersection_circle_line_extending_points β A g a) as h.
  euclid_apply (circle_from_points a a') as α.
  euclid_apply (p22_circles a' a g h A α β).
  euclid_apply (intersection_circles β α) as k.
  exists k, a, g.
  euclid_finish.
Qed.

Theorem proposition_22' : forall (a a' b b' c c' f e : Point) (A B C FE : Line),
  distinct_points_on_line a a' A /\ distinct_points_on_line b b' B /\
  distinct_points_on_line c c' C /\ distinct_points_on_line f e FE /\
  length c c' < length a a' + length b b' /\
  length b b' < length a a' + length c c' /\
  length a a' < length b b' + length c c' ->
  exists k g : Point, on_line g FE /\ ~ between g f e /\
    length f k = length a a' /\ length f g = length b b' /\
    length k g = length c c'.
Proof.
  euclid_intros.
  euclid_apply (extend_point FE e f) as e'.
  euclid_apply (proposition_2' f b b' B) as l1.
  euclid_apply (circle_from_points f l1) as γ.
  euclid_apply (intersection_circle_line_extending_points γ FE f e') as g.
  euclid_apply (between_not_trans e' f g e).
  euclid_apply (proposition_2' f a a' A) as l2.
  euclid_apply (circle_from_points f l2) as α.
  euclid_apply (intersection_circle_line_extending_points α FE f g) as d.
  euclid_apply (proposition_2' g c c' C) as l3.
  euclid_apply (circle_from_points g l3) as β.
  euclid_apply (intersection_circle_line_extending_points β FE g f) as h.
  euclid_apply (p22_circles d f g h FE α β).
  euclid_apply (intersection_circles β α) as k.
  exists k, g.
  euclid_finish.
Qed.

Theorem proposition_22'' : forall (a a' b b' c c' f e x : Point) (A B C FE : Line),
  distinct_points_on_line a a' A /\ distinct_points_on_line b b' B /\
  distinct_points_on_line c c' C /\ distinct_points_on_line f e FE /\
  ~ on_line x FE /\
  length c c' < length a a' + length b b' /\
  length b b' < length a a' + length c c' /\
  length a a' < length b b' + length c c' ->
  exists k g : Point, on_line g FE /\ ~ between g f e /\ same_side k x FE /\
    length f k = length a a' /\ length f g = length b b' /\
    length k g = length c c'.
Proof.
  euclid_intros.
  euclid_apply (extend_point FE e f) as e'.
  euclid_apply (proposition_2' f b b' B) as l1.
  euclid_apply (circle_from_points f l1) as γ.
  euclid_apply (intersection_circle_line_extending_points γ FE f e') as g.
  euclid_apply (between_not_trans e' f g e).
  euclid_apply (proposition_2' f a a' A) as l2.
  euclid_apply (circle_from_points f l2) as α.
  euclid_apply (intersection_circle_line_extending_points α FE f g) as d.
  euclid_apply (proposition_2' g c c' C) as l3.
  euclid_apply (circle_from_points g l3) as β.
  euclid_apply (intersection_circle_line_extending_points β FE g f) as h.
  euclid_apply (p22_circles d f g h FE α β).
  euclid_apply (intersection_same_side β α x g f FE) as k.
  exists k, g.
  euclid_finish.
Qed.
End Prop22.

Print Assumptions p22_circles.
Print Assumptions proposition_22.
Print Assumptions proposition_22'.
Print Assumptions proposition_22''.
