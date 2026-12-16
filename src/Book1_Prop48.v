(** * Euclid, Elements, Book I, Proposition 48

    "If in a triangle the square on one of the sides be equal to the
    squares on the remaining two sides of the triangle, the angle
    contained by the remaining two sides of the triangle is right."

    Port of LeanEuclid's Book/Prop48.lean, step for step: draw ad at
    right angles to ac (I.11), equal to ab (I.3), and join dc; the
    triangle dac is right-angled at a, so the square on dc is the squares
    on da and ac (I.47); da equals ba, so the square on dc equals the
    square on bc, and dc equals bc; so the triangles bac and dac have
    their three sides equal, and the angle bac is the right angle dac
    (I.8).

    The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
    finds by itself: d is off ac (ad is not ac), so dac is a triangle;
    the angle dac is the right angle d′ac ([equal_angles]); and the
    passage between lines and their squares, which LeanEuclid does with
    real arithmetic and Euclid takes for granted:
      - "equal lines have equal squares" ([sq_on_eq], Squares.v): the
        square on da is the square on ba;
      - "lines with equal squares are equal" ([sq_on_inj], Squares.v):
        dc equals bc.

    Deviations from LeanEuclid:
      - Statement: LeanEuclid's hypothesis |bc|·|bc| = |ba|·|ba| +
        |ac|·|ac| uses real multiplication, which E does not have
        (HANDOFF §4.1).  Here it reads as Euclid states it, with the
        squares on the three sides (Squares.v's [sq_on]).
      - LeanEuclid's [extend_point_longer] + I.3 (and a first extension
        of ad′ beyond a) is replaced by Euclid's circle construction
        [lay_off_on_ray] (Book1_Extend.v), which cuts off ad = ab on the
        ray ad′ itself; the right angle at a is then d′ac directly.
      - The squares on dc and da are described (Squares.v's
        [sq_on_exists], from I.46) before I.47 is applied to them. *)

From SystemE Require Import Tactics Squares Book1_Extend Book1_Prop8
  Book1_Prop11 Book1_Prop47.

Section Prop48.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_48 : forall (a b c : Point) (AB BC AC : Line)
    (A1 A2 A3 : Area),
  form_triangle a b c AB BC AC /\
  sq_on b c A1 /\ sq_on b a A2 /\ sq_on a c A3 /\ A1 = A2 + A3 ->
  angle b a c = right_angle.
Proof.
  euclid_intros.
  euclid_apply (proposition_11'' a c AC) as d'.
  euclid_apply (line_from_points a d') as AD.
  euclid_apply (lay_off_on_ray a d' a b AD) as d.
  euclid_apply (equal_angles a c c d' d AC AD).
  euclid_apply (line_from_points d c) as DC.
  euclid_apply (sq_on_exists d c) as X1.
  euclid_apply (sq_on_exists d a) as X2.
  euclid_apply (proposition_47 a d c AD DC AC X1 X2 A3).
  euclid_apply (sq_on_eq d a b a X2 A2).
  euclid_apply (sq_on_inj d c b c X1 A1).
  euclid_apply (proposition_8 a b c a d c AB BC AC AD DC AC).
  euclid_finish.
Qed.

End Prop48.

Print Assumptions proposition_48.
