(** * Euclid, Elements, Book I, Proposition 44

    "To a given straight line to apply, in a given rectilineal angle, a
    parallelogram equal to a given triangle."

    Port of LeanEuclid's Book/Prop44.lean, step for step: make the
    parallelogram befg equal to the triangle, in the given angle, with be
    on ab produced (I.42); through a draw ah parallel to bg (I.31),
    meeting fg produced at h; join hb; hb and fe produced meet at k
    (Post. 5, since the angles bhf, hfe are less than two right angles,
    the angles ahf, hfe being two right angles, I.29); through k draw kl
    parallel to ea (I.31), meeting ha at l and gb at m; the complements
    lb and bf are equal (I.43), and the angle abm is the angle gbe
    (I.15).

    The extra steps are what LeanEuclid's SMT-backed [euclid_apply] and
    [euclid_finish] find by themselves:
      - that ah meets fg, that kl meets ah, and that kl meets bg:
        LeanEuclid's SMT theory has Playfair ([parallel_line_unique]);
        here [parallel_transversal_meets] (Book1_Prop30.v);
      - the parallels turned round with [not_intersects_sym] (not
        LeanEuclid's extra axiom [intersection_symm]), and the points
        of one parallel off the other ([parallel_off]);
      - that hb and fe meet: Post. 5 ([lines_intersect]), once b is
        inside the angle ahf ([sum_angles_onlyif], [angle_pos]);
      - the order of the points: b between h and k ([between_points]:
        k is on b's side of fg, by Post. 5, and h on b's side of ef);
        a between h and l, and b between g and m ([pasch_4]), the sides
        of the parallels coming from [same_side_of_parallel];
      - the parallelograms hlfk, hagb, bmek and bmal ([fp_intro],
        Book1_Prop34.v; LeanEuclid uses [parallelogram_same_side]).

    Deviations from LeanEuclid:
      - The angle hypothesis "0 < ∠d₁d₂d₃ < 2 right angles" is replaced
        by [D12 <> D23], as in our I.23 and I.42 (Euclid's Def. I.8; see
        Book1_Prop23.v).
      - 44 is derived from 44′ (a point off ab is taken with
        [exists_point_off_line]), as our 42″ from 42‴; LeanEuclid proves
        both by the same script. *)

From SystemE Require Import Tactics Polygon Book1_Prop15 Book1_Prop29
  Book1_Prop30 Book1_Prop31 Book1_Prop34 Book1_Prop42 Book1_Prop43.

Section Prop44.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_44' : forall (a b c1 c2 c3 d1 d2 d3 x : Point)
    (AB C12 C23 C31 D12 D23 : Line),
  form_triangle c1 c2 c3 C12 C23 C31 /\
  form_rectilinear_angle d1 d2 d3 D12 D23 /\
  distinct_points_on_line a b AB /\ ~ on_line x AB /\ D12 <> D23 ->
  exists (m l : Point) (BM AL ML : Line), opposite_sides m x AB /\
    form_parallelogram b m a l BM AL AB ML /\
    angle a b m = angle d1 d2 d3 /\
    area a b m + area a l m = area c1 c2 c3.
Proof.
  euclid_intros.
  euclid_apply (proposition_42''' c1 c2 c3 d1 d2 d3 a b x C12 C23 C31 D12 D23
    AB) as g f e FG BG EF.
  euclid_apply (fp_facts g f b e FG AB BG EF).
  (* ah parallel to bg, meeting fg at h *)
  euclid_assert (~ on_line a BG /\ ~ on_line a EF).
  euclid_apply (proposition_31 a b g BG) as AH.
  euclid_apply (not_intersects_sym AH BG).
  euclid_apply (proposition_30 AH EF BG).
  euclid_apply (not_intersects_sym AH EF).
  euclid_apply (parallel_off AH BG b).
  euclid_apply (parallel_off FG AB a).
  euclid_apply (parallel_off FG AB b).
  euclid_apply (parallel_off FG AB e).
  euclid_apply (parallel_transversal_meets a AB FG AH).
  euclid_apply (intersection_lines AH FG) as h.
  euclid_apply (parallel_off EF AH h).
  euclid_apply (parallel_off AH EF f).
  euclid_apply (parallel_off AB FG h).
  euclid_apply (line_from_points h b) as HB.
  (* hb and fe meet at k (Post. 5) *)
  euclid_apply (same_side_of_parallel FG AB e a).
  euclid_apply (proposition_29''''' e a f h EF AH FG).
  euclid_apply (pasch_2 a b e AH).
  euclid_apply (same_side_of_parallel AH EF e f).
  euclid_assert (same_side b f AH).
  euclid_apply (same_side_of_parallel FG AB a b).
  euclid_apply (sum_angles_onlyif h a f b AH FG).
  euclid_apply (angle_pos h a b AH).
  euclid_assert (angle b h f + angle h f e < right_angle + right_angle).
  euclid_apply (lines_intersect b h f e HB FG EF).
  euclid_apply (intersection_lines HB EF) as k.
  euclid_assert (same_side k b FG).
  (* b is between h and k *)
  euclid_apply (same_side_of_parallel EF AH h a).
  euclid_apply (pasch_2 e b a EF).
  euclid_assert (same_side h b EF).
  euclid_have (between h b k).
  { euclid_apply (between_points h b k HB).
    euclid_cases (between h b k \/ between b h k \/ between h k b).
    - euclid_finish.
    - euclid_cases (between b h k \/ between h k b).
      + euclid_finish.
      + euclid_finish. }
  (* kl parallel to ab, meeting ah at l and bg at m *)
  euclid_assert (~ on_line k AB /\ ~ on_line k FG).
  euclid_apply (proposition_31 k e a AB) as KL.
  euclid_apply (not_intersects_sym KL AB).
  euclid_apply (proposition_30 KL FG AB).
  euclid_apply (not_intersects_sym KL FG).
  euclid_apply (parallel_off KL AB a).
  euclid_apply (parallel_off KL AB b).
  euclid_apply (parallel_transversal_meets a AB KL AH).
  euclid_apply (intersection_lines AH KL) as l.
  euclid_apply (parallel_transversal_meets b AB KL BG).
  euclid_apply (intersection_lines BG KL) as m.
  euclid_apply (parallel_off AB KL l).
  euclid_apply (parallel_off AB KL m).
  euclid_apply (same_side_of_parallel AB KL l k).
  euclid_apply (same_side_of_parallel AB KL m k).
  euclid_apply (same_side_of_parallel AB FG h g).
  (* a is between h and l, b between g and m *)
  euclid_assert (~ same_side h l AB).
  euclid_apply (pasch_4 h a l AB AH).
  euclid_assert (~ same_side g m AB).
  euclid_apply (pasch_4 g b m AB BG).
  (* the parallelograms about the diameter hk, and the complements *)
  euclid_apply (fp_intro h l f k AH EF FG KL).
  euclid_apply (fp_intro h a g b AH BG FG AB).
  euclid_apply (fp_intro b m e k BG EF AB KL).
  euclid_apply (proposition_43 h f k l g m e a b AH EF FG KL HB BG AB).
  euclid_apply (proposition_15 e a m g b AB BG).
  euclid_apply (fp_intro b m a l BG AH AB KL).
  euclid_assert (~ same_side m x AB).
  exists m, l, BG, AH, KL.
  euclid_finish.
Qed.

Theorem proposition_44 : forall (a b c1 c2 c3 d1 d2 d3 : Point)
    (AB C12 C23 C31 D12 D23 : Line),
  form_triangle c1 c2 c3 C12 C23 C31 /\
  form_rectilinear_angle d1 d2 d3 D12 D23 /\
  distinct_points_on_line a b AB /\ D12 <> D23 ->
  exists (m l : Point) (BM AL ML : Line),
    form_parallelogram b m a l BM AL AB ML /\
    angle a b m = angle d1 d2 d3 /\
    area a b m + area a l m = area c1 c2 c3.
Proof.
  euclid_intros.
  euclid_apply (exists_point_off_line AB) as x.
  euclid_apply (proposition_44' a b c1 c2 c3 d1 d2 d3 x AB C12 C23 C31 D12
    D23) as m l BM AL ML.
  exists m, l, BM, AL, ML.
  euclid_finish.
Qed.

End Prop44.

Print Assumptions proposition_44'.
Print Assumptions proposition_44.
