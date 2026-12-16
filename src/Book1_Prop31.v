(** * Euclid, Elements, Book I, Proposition 31

    "Through a given point to draw a straight line parallel to a given
    straight line."

    Port of LeanEuclid's Book/Prop31.lean, step for step: take d on bc
    and join ad; on da at a construct the angle dae equal to adc, on b's
    side of ad (I.23'); then ea is parallel to bc (I.27).
    LeanEuclid's last construction step (extending ea beyond a to f, as
    in Euclid's figure) is not used by the proof and is left out.
    No extra steps were needed: our I.23' already puts e on b's side of
    ad (LeanEuclid's allows "on ad or on b's side"; see Book1_Prop23.v). *)

From SystemE Require Import Tactics Book1_Prop23 Book1_Prop27.

Section Prop31.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_31 : forall (a b c : Point) (BC : Line),
  distinct_points_on_line b c BC /\ ~ on_line a BC ->
  exists EF : Line, on_line a EF /\ ~ intersects_line EF BC.
Proof.
  euclid_intros.
  euclid_apply (exists_point_between_points_on_line BC b c) as d.
  euclid_apply (line_from_points a d) as AD.
  euclid_apply (proposition_23' a d d a c b AD AD BC) as e.
  euclid_apply (line_from_points e a) as EF.
  exists EF.
  split.
  - euclid_finish.
  - euclid_apply (proposition_27 e c a d EF BC AD).
    euclid_finish.
Qed.

End Prop31.

Print Assumptions proposition_31.
