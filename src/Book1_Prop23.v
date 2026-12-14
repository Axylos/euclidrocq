(** * Euclid, Elements, Book I, Proposition 23

    "On a given straight line and at a point on it to construct a
    rectilinear angle equal to a given rectilinear angle."

    Port of LeanEuclid's Book/Prop23.lean, step for step: join de; the
    three sides cd, ce, de satisfy the triangle inequalities (I.20, which
    Euclid does not cite explicitly); construct the triangle afg with
    af = cd, ag = ce, fg = de and g on the ray ab (I.22'); the angles fag
    and dce are equal (I.8).  [proposition_23'] puts f on the side of ab
    where x is (I.22'').
    Differences from LeanEuclid:
      - The given angle must be a genuine angle: CD <> CE (as in I.9).
        LeanEuclid also treats the degenerate case d on CE (omitted by
        Euclid): a zero angle (f = b) or a straight angle, for which it
        uses its extra axioms [flat_angle_if]/[flat_angle_onlyif].  E's
        rules do not fix the size of a straight angle (every rule that
        mentions an angle either excludes collinear points or relates
        angles at the same vertex), so that case is not provable here.
        For the same reason the conclusion of [proposition_23'] is
        "f is on x's side of ab", not LeanEuclid's "f is on ab or on x's
        side".
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: g <> a; in I.23 f is not on ab (otherwise the
        three sides would not satisfy the triangle inequalities:
        [between_points]); and the angle fag is the angle fab, g being on
        the ray ab ([equal_angles]). *)

From SystemE Require Import Tactics Book1_Prop8 Book1_Prop20 Book1_Prop22.

Section Prop23.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_23 : forall (a b c d e : Point) (AB CD CE : Line),
  distinct_points_on_line a b AB /\ form_rectilinear_angle d c e CD CE /\
  CD <> CE ->
  exists f : Point, f <> a /\ angle f a b = angle d c e.
Proof.
  euclid_intros.
  euclid_apply (line_from_points d e) as DE.
  euclid_apply (proposition_20 c d e CD DE CE).
  euclid_apply (proposition_20 d e c DE CE CD).
  euclid_apply (proposition_20 e c d CE CD DE).
  euclid_apply (proposition_22' c d c e e d a b CD CE DE AB) as f g.
  euclid_apply (line_from_points a f) as FA.
  euclid_apply (line_from_points f g) as FG.
  euclid_assert (g <> a).
  euclid_have (~ on_line f AB).
  { intro. euclid_apply (between_points a f g AB). euclid_finish. }
  euclid_apply (proposition_8 c d e a f g CD DE CE FA FG AB).
  euclid_apply (equal_angles a f f g b FA AB).
  exists f.
  euclid_finish.
Qed.

Theorem proposition_23' : forall (a b c d e x : Point) (AB CD CE : Line),
  distinct_points_on_line a b AB /\ form_rectilinear_angle d c e CD CE /\
  CD <> CE /\ ~ on_line x AB ->
  exists f : Point, f <> a /\ same_side f x AB /\ angle f a b = angle d c e.
Proof.
  euclid_intros.
  euclid_apply (line_from_points d e) as DE.
  euclid_apply (proposition_20 c d e CD DE CE).
  euclid_apply (proposition_20 d e c DE CE CD).
  euclid_apply (proposition_20 e c d CE CD DE).
  euclid_apply (proposition_22'' c d c e e d a b x CD CE DE AB) as f g.
  euclid_apply (line_from_points a f) as AF.
  euclid_apply (line_from_points f g) as FG.
  euclid_assert (g <> a).
  euclid_apply (proposition_8 c d e a f g CD DE CE AF FG AB).
  euclid_apply (equal_angles a f f g b AF AB).
  exists f.
  euclid_finish.
Qed.
End Prop23.

Print Assumptions proposition_23.
Print Assumptions proposition_23'.
