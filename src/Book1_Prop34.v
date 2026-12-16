(** * Euclid, Elements, Book I, Proposition 34

    "In parallelogrammic areas the opposite sides and angles equal one
    another, and the diameter bisects the areas."

    Port of LeanEuclid's Book/Prop34.lean, step for step: with the
    diameter bc, the alternate angles abc, bcd and acb, cbd are equal
    (I.29, twice), so the triangles abc and dcb are equal in all respects
    (I.26); adding the angles at b and at c, the angles abd and acd are
    equal; and the triangles are equal in area (§3.5 metric 9,
    [area_congruence]).  34' draws the diameter itself.
    The extra steps are what LeanEuclid's SMT-backed [euclid_finish] finds
    by itself, collected in the bridge lemmas below (LeanEuclid's SMT
    theory gets them from its extra axiom [parallelogram_same_side], not
    used here; they are proved from Polygon.v, i.e. from E's rules):
      - [fp_facts]: the convexity clauses of a parallelogram (c, d on one
        side of ab, etc.), the distinctness of its vertices and lines;
      - [fp_diag_bc]: a and d are on opposite sides of the diameter bc
        (needed for I.29);
      - the angle sums at b and c ([sum_angles_onlyif]) and the area
        transfer [area_congruence].
    Also the Euclid-reading corollary [pgram_bisect]: the area of a
    parallelogram (Polygon.v's [pgram_area_is], the sum of the triangles
    cut off by a diameter) is twice the triangle.  This is the shortcut
    that HANDOFF §4.1a allows only after I.34. *)

From SystemE Require Import Tactics Polygon Book1_Prop26 Book1_Prop29.

Section Prop34.
Context `{SystemE}.
Open Scope mag_scope.

(** ** Bridge lemmas for LeanEuclid's [form_parallelogram]

    [form_parallelogram a b c d AB CD AC BD] goes round a, b, d, c:
    a, b on AB; c, d on CD; a, c on AC; b, d on BD. *)

Lemma fp_facts : forall (a b c d : Point) (AB CD AC BD : Line),
  form_parallelogram a b c d AB CD AC BD ->
  same_side c d AB /\ same_side a c BD /\ same_side a b CD /\
  same_side b d AC /\
  a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d /\
  AB <> CD /\ AC <> BD /\ AB <> AC /\ AB <> BD /\ CD <> AC /\ CD <> BD /\
  ~ intersects_line CD AB /\ ~ intersects_line BD AC.
Proof.
  euclid_intros.
  euclid_apply (form_parallelogram_pgram a b c d AB CD AC BD).
  euclid_apply (not_intersects_sym AB CD).
  euclid_apply (not_intersects_sym AC BD).
  euclid_finish.
Qed.

(** The diameter bc separates a and d. *)
Lemma fp_diag_bc : forall (a b c d : Point) (AB CD AC BD BC : Line),
  form_parallelogram a b c d AB CD AC BD -> on_line b BC -> on_line c BC ->
  opposite_sides a d BC.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a b c d AB CD AC BD).
  euclid_apply (cquad_diag_opposite b d c a BD CD AC AB BC).
  euclid_finish.
Qed.

(** The diameter ad separates b and c. *)
Lemma fp_diag_ad : forall (a b c d : Point) (AB CD AC BD AD : Line),
  form_parallelogram a b c d AB CD AC BD -> on_line a AD -> on_line d AD ->
  opposite_sides b c AD.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a b c d AB CD AC BD).
  euclid_apply (cquad_diag_opposite a b d c AB BD CD AC AD).
  euclid_finish.
Qed.

(** The diameters cross. *)
Lemma fp_diag_cross : forall (a b c d : Point) (AB CD AC BD : Line),
  form_parallelogram a b c d AB CD AC BD ->
  exists e : Point, between a e d /\ between b e c.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a b c d AB CD AC BD).
  euclid_apply (cquad_diagonals_cross a b d c AB BD CD AC) as e.
  exists e.
  euclid_finish.
Qed.

(** A genuine triangle has positive area (diagram-area 1, ⇐). *)
Lemma area_pos : forall (a b c : Point) (L : Line),
  on_line a L -> on_line b L -> a <> b -> ~ on_line c L ->
  0m < area a b c.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (degenerated_area_if a b c L).
  euclid_finish.
Qed.

(** Building a parallelogram from its sides: two pairs of distinct lines
    that do not meet ([same_side_of_parallel] gives the same-side
    clause). *)
Lemma fp_intro : forall (a b c d : Point) (AB CD AC BD : Line),
  on_line a AB /\ on_line b AB /\ on_line c CD /\ on_line d CD /\
  on_line a AC /\ on_line c AC /\ on_line b BD /\ on_line d BD /\
  AB <> CD /\ AC <> BD /\
  ~ intersects_line AB CD /\ ~ intersects_line AC BD ->
  form_parallelogram a b c d AB CD AC BD.
Proof.
  euclid_intros.
  euclid_apply (not_intersects_sym AC BD).
  euclid_apply (not_intersects_sym AB CD).
  euclid_apply (parallel_off BD AC a).
  euclid_apply (parallel_off BD AC c).
  euclid_apply (parallel_off CD AB b).
  euclid_apply (same_side_of_parallel BD AC a c).
  euclid_finish.
Qed.

Theorem proposition_34 : forall (a b c d : Point) (AB CD AC BD BC : Line),
  form_parallelogram a b c d AB CD AC BD /\ distinct_points_on_line b c BC ->
  length a b = length c d /\ length a c = length b d /\
  angle a b d = angle a c d /\ angle b a c = angle c d b /\
  area a b c = area d c b.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a b c d AB CD AC BD).
  euclid_apply (fp_diag_bc a b c d AB CD AC BD BC).
  euclid_apply (proposition_29''' a d b c AB CD BC).
  euclid_apply (proposition_29''' a d c b AC BD BC).
  euclid_apply (proposition_26 a b c d c b AB BC AC CD BC BD).
  euclid_apply (sum_angles_onlyif b a d c AB BD).
  euclid_apply (sum_angles_onlyif c a d b AC CD).
  euclid_apply (area_congruence a b c d c b).
  euclid_finish.
Qed.

Theorem proposition_34' : forall (a b c d : Point) (AB CD AC BD : Line),
  form_parallelogram a b c d AB CD AC BD ->
  length a b = length c d /\ length a c = length b d /\
  angle a b d = angle a c d /\ angle b a c = angle c d b.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a b c d AB CD AC BD).
  euclid_apply (line_from_points b c) as BC.
  euclid_apply (proposition_34 a b c d AB CD AC BD BC).
  euclid_finish.
Qed.

(** Euclid's reading: the diameter bisects the parallelogram, so its
    area (Polygon.v: the two triangles cut off by the diameter ac of
    abcd, in cyclic order) is twice the triangle abc. *)
Corollary pgram_bisect : forall (a b c d : Point) (AB BC CD DA : Line),
  pgram a b c d AB BC CD DA -> quad_area_ac a b c d = area a b c + area a b c.
Proof.
  euclid_intros.
  euclid_apply (line_from_points a c) as AC.
  euclid_apply (proposition_34 b a c d AB CD BC DA AC).
  euclid_finish.
Qed.

Corollary pgram_area_is_twice : forall (a b c d : Point) (A : Area),
  pgram_area_is a b c d A -> A = area a b c + area a b c.
Proof.
  (* [pgram_area_is] hides the four lines in an existential; they are
     named here so that [pgram_bisect] can be applied to them. *)
  intros a b c d A [[AB [BC [CD [DA Hp]]]] HA].
  euclid_apply (pgram_bisect a b c d AB BC CD DA).
  euclid_finish.
Qed.

End Prop34.

Print Assumptions fp_facts.
Print Assumptions fp_diag_bc.
Print Assumptions fp_diag_ad.
Print Assumptions fp_diag_cross.
Print Assumptions fp_intro.
Print Assumptions area_pos.
Print Assumptions proposition_34.
Print Assumptions proposition_34'.
Print Assumptions pgram_bisect.
Print Assumptions pgram_area_is_twice.
