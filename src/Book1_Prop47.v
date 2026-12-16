(** * Euclid, Elements, Book I, Proposition 47

    "In right-angled triangles the square on the side subtending the
    right angle is equal to the squares on the sides containing the
    right angle."

    Port of LeanEuclid's Book/Prop47.lean, step for step: describe the
    squares bdec on bc, bagf on ba and cahk on ca, outwards (I.46);
    through a draw al parallel to bd (I.31), meeting bc at l′ and de at
    l; ca, ag are in a straight line, and so are ba, ah (I.14); the
    triangles abd and fbc are equal (I.4), and so are ace and kcb; the
    parallelogram bl′ld is double the triangle abd, and the square bagf
    is double the triangle fbc (I.41), so they are equal; likewise
    cl′le and the square cahk; and the square on bc is bl′ld with
    cl′le.

    The extra steps are what LeanEuclid's SMT-backed [euclid_apply] and
    [euclid_finish] find by themselves:
      - the "missed by Euclid" facts (the angles at b and c are acute,
        I.17; d is on c's side of ab and off ab, e on b's side of ac):
        here one lemma, [right_obtuse_split], used four times: when the
        angle abf is right, the angle abc acute, and c, f on opposite
        sides of ab, then a is inside the angle fbc (and the angle fbc
        is the angle fba with abc).  Its proof uses I.13, the transfer
        rule [equal_angles], [triple_incidence_2] and
        [sum_angles_onlyif];
      - that al meets de and bc: LeanEuclid's SMT theory has Playfair
        ([parallel_line_unique]); here [parallel_transversal_meets]
        (Book1_Prop30.v), and al is parallel to ce by I.30;
      - l′ is between b and c, and l between d and e (lemma
        [p47_between]: al lies between the parallels bd and ce,
        [same_side_of_parallel], so [between_points] leaves one case);
      - the parallelograms ([fp_intro], Book1_Prop34.v; LeanEuclid uses
        [parallelogram_same_side]), and the triangles' sides
        ([fp_facts]);
      - the angle dba is the angle fbc (each is a right angle with abc).
    The two halves of the figure are one lemma, [p47_half], applied to
    the figure and to its mirror image (b and c exchanged).

    Deviations from LeanEuclid:
      - Statement.  LeanEuclid's conclusion |bc|·|bc| = |ba|·|ba| +
        |ac|·|ac| uses real multiplication and its extra axiom
        [rectangle_area]; neither exists in E, whose magnitudes are
        abstract (HANDOFF §4.1).  Here [proposition_47_tri] concludes
        Euclid's own statement about the squares described in the proof
        (LeanEuclid's last [euclid_assert], read through [square]), and
        [proposition_47] says it for any squares on the three sides
        (Squares.v's [sq_on]; the passage from these squares to any
        squares is [sq_on_eq], which Euclid takes for granted).
      - The square on ac is described from c (I.46′ c a b) instead of
        from a (I.46′ a c b): the same square, labelled so that the
        figure is the mirror image of the one on ab and [p47_half]
        applies to both.
      - LeanEuclid's [rectangle_area], [sum_parallelograms_area] and
        [parallelogram_area] are extra axioms; the last two are theorems
        here (Polygon.v), and the first is not needed. *)

From SystemE Require Import Tactics Polygon Squares Book1_Prop4
  Book1_Prop13 Book1_Prop14 Book1_Prop17 Book1_Prop30 Book1_Prop31
  Book1_Prop34 Book1_Prop41 Book1_Prop46.

Section Prop47.
Context `{SystemE}.
Open Scope mag_scope.

(** The angle abf is right and abc acute, with c and f on opposite sides
    of ab: then a is inside the angle fbc. *)
Lemma right_obtuse_split : forall (a b c f : Point) (AB BC BF : Line),
  distinct_points_on_line a b AB /\ distinct_points_on_line b c BC /\
  distinct_points_on_line b f BF /\
  ~ on_line c AB /\ ~ on_line f AB /\ ~ same_side c f AB /\
  angle a b f = right_angle /\ angle a b c < right_angle ->
  same_side f a BC /\ same_side c a BF /\
  angle f b c = angle f b a + angle a b c.
Proof.
  euclid_intros.
  euclid_apply (extend_point BF f b) as f'.
  euclid_have (same_side c f' AB).
  { euclid_apply (same_side_pigeon_hole f c f' AB).
    euclid_cases (same_side f f' AB \/ same_side c f' AB).
    - euclid_finish.
    - euclid_finish. }
  euclid_apply (proposition_13 a b f f' AB BF).
  euclid_have (~ on_line c BF).
  { euclid_by_contra.
    euclid_apply (equal_angles b a a c f' AB BF).
    euclid_finish. }
  euclid_assert (~ on_line f' BC).
  euclid_apply (extend_point AB a b) as a'.
  euclid_have (same_side c a BF).
  { euclid_apply (same_side_pigeon_hole a a' c BF).
    euclid_cases (same_side a c BF \/ same_side a' c BF).
    - euclid_finish.
    - euclid_apply (triple_incidence_2 AB BF BC b a f' c).
      euclid_apply (sum_angles_onlyif b a c f' AB BC).
      euclid_finish. }
  euclid_apply (triple_incidence_2 BF AB BC b f a c).
  euclid_apply (sum_angles_onlyif b f c a BF BC).
  euclid_finish.
Qed.

(** One half of the figure: the square bagf on ab equals the
    parallelogram bl′ld cut off from the square bdec by al. *)
Lemma p47_half : forall (a b c d e f g l' l : Point)
    (AB BC AC FG BF AG DE BD CE AL : Line),
  form_triangle a b c AB BC AC /\ angle b a c = right_angle /\
  opposite_sides f c AB /\ form_parallelogram f g b a FG AB BF AG /\
  length b f = length b a /\ angle a b f = right_angle /\
  angle b a g = right_angle /\
  opposite_sides d a BC /\ form_parallelogram d e b c DE BC BD CE /\
  length b d = length b c /\ angle c b d = right_angle /\
  on_line a AL /\ ~ intersects_line AL BD /\ on_line l' AL /\
  on_line l' BC /\ on_line l AL /\ on_line l DE ->
  area g f b + area g b a = area l' b d + area l' d l.
Proof.
  euclid_intros.
  euclid_apply (proposition_17 c a b AC AB BC).
  euclid_apply (fp_facts f g b a FG AB BF AG).
  euclid_apply (fp_facts d e b c DE BC BD CE).
  euclid_apply (right_obtuse_split c b a d BC AB BD).
  euclid_apply (right_obtuse_split a b c f AB BC BF).
  euclid_apply (proposition_14 b a c g AB AC AG).
  euclid_apply (line_from_points a d) as AD.
  euclid_apply (line_from_points f c) as FC.
  euclid_assert (angle d b a = angle f b c).
  euclid_apply (proposition_4 b d a b c f BD AD AB BC FC BF).
  euclid_apply (area_congruence b d a b c f).
  euclid_apply (fp_intro l' l b d AL BD BC DE).
  euclid_apply (proposition_41 l' b d l a AL BD BC DE AB AD).
  euclid_apply (fp_intro g a f b AG BF FG AB).
  euclid_apply (proposition_41 g f b a c AG BF FG AB FC BC).
  euclid_finish.
Qed.

(** A line crossing three parallels bd, al, ce meets al between the
    other two, when al lies between them (a on c's side of bd and on b's
    side of ce). *)
Lemma p47_between : forall (x y z a : Point) (M BD CE AL : Line),
  on_line x M /\ on_line y M /\ on_line z M /\ on_line x BD /\
  on_line y CE /\ on_line z AL /\ on_line a AL /\
  ~ intersects_line BD AL /\ ~ intersects_line CE AL /\ BD <> AL /\
  CE <> AL /\ same_side a y BD /\ same_side a x CE ->
  between x z y.
Proof.
  euclid_intros.
  euclid_apply (parallel_off BD AL z).
  euclid_apply (parallel_off CE AL z).
  euclid_apply (same_side_of_parallel BD AL z a).
  euclid_apply (same_side_of_parallel CE AL z a).
  euclid_assert (same_side z y BD /\ same_side z x CE).
  euclid_apply (between_points x z y M).
  euclid_cases (between x z y \/ between z x y \/ between x y z).
  - euclid_finish.
  - euclid_cases (between z x y \/ between x y z).
    + euclid_finish.
    + euclid_finish.
Qed.

Theorem proposition_47_tri : forall (a b c : Point) (AB BC AC : Line),
  form_triangle a b c AB BC AC /\ angle b a c = right_angle ->
  exists (d e f g h k : Point),
    square b c e d /\ square b a g f /\ square c a h k /\
    area b c e + area e d b =
      (area b a g + area g f b) + (area c a h + area h k c).
Proof.
  euclid_intros.
  euclid_apply (proposition_46' b a c AB) as f g FG BF AG.
  euclid_apply (proposition_46' c a b AC) as k h KH CK AH.
  euclid_apply (proposition_46' b c a BC) as d e DE BD CE.
  euclid_apply (fp_facts d e b c DE BC BD CE).
  (* Missed by Euclid: the angles at b and c are acute, so a is on c's
     side of bd and on b's side of ce. *)
  euclid_apply (proposition_17 c a b AC AB BC).
  euclid_apply (proposition_17 b a c AB AC BC).
  euclid_apply (right_obtuse_split c b a d BC AB BD).
  euclid_apply (right_obtuse_split b c a e BC AC CE).
  (* al parallel to bd, meeting de at l and bc at l' *)
  euclid_apply (proposition_31 a b d BD) as AL.
  euclid_apply (not_intersects_sym AL BD).
  euclid_apply (proposition_30 AL CE BD).
  euclid_apply (not_intersects_sym AL CE).
  euclid_apply (parallel_off AL BD d).
  euclid_apply (parallel_off AL BD b).
  euclid_apply (parallel_transversal_meets d BD AL DE).
  euclid_apply (intersection_lines DE AL) as l.
  euclid_apply (parallel_transversal_meets b BD AL BC).
  euclid_apply (intersection_lines BC AL) as l'.
  (* The two halves *)
  euclid_apply (p47_half a b c d e f g l' l AB BC AC FG BF AG DE BD CE AL).
  euclid_apply (fp_intro e d c b DE BC CE BD).
  euclid_apply (p47_half a c b e d k h l' l AC BC AB KH CK AH DE CE BD AL).
  (* l' between b and c, l between d and e *)
  euclid_apply (p47_between b c l' a BC BD CE AL).
  euclid_assert (same_side a e BD /\ same_side a d CE).
  euclid_apply (p47_between d e l a DE BD CE AL).
  (* The square on bc is the two parallelograms *)
  euclid_apply (fp_intro b c d e BC DE BD CE).
  euclid_apply (sum_parallelograms_area b c d e l' l BC DE BD CE).
  euclid_apply (fp_intro b l' d l BC DE BD AL).
  euclid_apply (parallelogram_area b l' d l BC DE BD AL).
  euclid_assert (area b d e + area b e c =
    (area g f b + area g b a) + (area h k c + area h c a)).
  euclid_apply (p46_square b a f g FG AB BF AG).
  euclid_apply (p46_square c a k h KH AC CK AH).
  euclid_apply (p46_square b c d e DE BC BD CE).
  exists d, e, f, g, h, k.
  euclid_finish.
Qed.

Theorem proposition_47 : forall (a b c : Point) (AB BC AC : Line)
    (A1 A2 A3 : Area),
  form_triangle a b c AB BC AC /\ angle b a c = right_angle /\
  sq_on b c A1 /\ sq_on b a A2 /\ sq_on a c A3 ->
  A1 = A2 + A3.
Proof.
  euclid_intros.
  euclid_apply (proposition_47_tri a b c AB BC AC) as d e f g h k.
  euclid_apply (sq_on_intro b c e d).
  euclid_apply (sq_on_intro b a g f).
  euclid_apply (sq_on_intro c a h k).
  euclid_apply (sq_on_eq b c b c A1 (area b c e + area e d b)).
  euclid_apply (sq_on_eq b a b a A2 (area b a g + area g f b)).
  euclid_apply (sq_on_eq a c c a A3 (area c a h + area h k c)).
  euclid_finish.
Qed.

End Prop47.

Print Assumptions right_obtuse_split.
Print Assumptions p47_half.
Print Assumptions p47_between.
Print Assumptions proposition_47_tri.
Print Assumptions proposition_47.
