(** * Squares (Euclid, Def. I.22; for I.47, I.48 and Book II)

    Euclid, Def. I.22: "Of quadrilateral figures, a square is that which
    is both equilateral and right-angled."  A square here is a
    parallelogram (Polygon.v's [pgram], vertices in cyclic order) with
    four equal sides and four right angles.  "The square on ab" is a
    relation [sq_on a b A], A being the area of some square on ab (the
    two triangles cut off by a diameter, as Polygon.v's
    [pgram_area_is]).  It is not a function: HANDOFF §4.1a allows the
    shortcut only once the square is shown to exist (I.46, [sq_on_exists])
    and to be unique ([sq_on_unique]).

    LeanEuclid states I.47 and I.48 with real multiplication
    (|bc|·|bc| = |ba|·|ba| + |ac|·|ac|) and the extra axiom
    [rectangle_area]; neither is available in E, where magnitudes are
    abstract (HANDOFF §4.1).  The facts proved here are what Euclid uses
    without proof when he passes between lines and their squares:
      - S0 [sq_on_exists]: every line has a square on it (I.46);
      - S1 [sq_on_unique], [sq_on_sym]: the square on ab is one area,
        whichever side and whichever end;
      - S2 [sq_on_eq]: equal lines have equal squares;
      - S3 [sq_on_inj]: lines with equal squares are equal (used
        silently in I.48).
    Each is proved from I.4 (the half-squares are right isosceles
    triangles, so congruent when the sides are equal), I.34 (a diameter
    bisects the square), I.3 and the transfer rule [sum_areas_if] (a
    greater side gives a greater square, [sq_lt]).  No axioms.

    This is a supporting file (like Polygon.v): it unfolds its
    definitions and splits on [mlt_total] with plain tactics. *)

From SystemE Require Import Tactics Polygon Book1_Prop3 Book1_Prop4
  Book1_Prop34 Book1_Prop46.

Section Squares.
Context `{SystemE}.
Open Scope mag_scope.

(** Def. I.22.  Vertices in cyclic order a, b, c, d. *)
Definition square (a b c d : Point) : Prop :=
  parallelogram a b c d /\
  length a b = length b c /\ length b c = length c d /\
  length c d = length d a /\
  angle d a b = right_angle /\ angle a b c = right_angle /\
  angle b c d = right_angle /\ angle c d a = right_angle.

(** "A is the square on ab." *)
Definition sq_on (a b : Point) (A : Area) : Prop :=
  exists c d, square a b c d /\ A = area a b c + area c d a.

Lemma sq_on_intro : forall a b c d,
  square a b c d -> sq_on a b (area a b c + area c d a).
Proof. intros a b c d Hs. exists c, d. split; [exact Hs | reflexivity]. Qed.

(** I.46's conclusion is a square. *)
Lemma p46_square : forall (a b d e : Point) (DE AB AD BE : Line),
  form_parallelogram d e a b DE AB AD BE /\
  length d e = length a b /\ length a d = length a b /\
  length b e = length a b /\
  angle b a d = right_angle /\ angle a d e = right_angle /\
  angle a b e = right_angle /\ angle b e d = right_angle ->
  square a b e d.
Proof.
  euclid_intros.
  euclid_apply (fp_facts d e a b DE AB AD BE).
  assert (Hp : pgram a b e d AB BE DE AD).
  { apply pgram_intro; euclid_finish. }
  unfold square. split.
  - exists AB, BE, DE, AD. exact Hp.
  - euclid_finish.
Qed.

(** S0: every line has a square on it, on either side. *)
Lemma sq_exists_side : forall (a b x : Point) (AB : Line),
  ~ on_line x AB /\ distinct_points_on_line a b AB ->
  exists c d, square a b c d /\ opposite_sides c x AB /\
    opposite_sides d x AB.
Proof.
  euclid_intros.
  euclid_apply (proposition_46' a b x AB) as d e DE AD BE.
  euclid_apply (fp_facts d e a b DE AB AD BE).
  pose proof (p46_square a b d e DE AB AD BE) as Hs.
  exists e, d. split; [apply Hs; euclid_finish | euclid_finish].
Qed.

Lemma sq_on_exists : forall a b : Point, a <> b -> exists A, sq_on a b A.
Proof.
  intros a b Hab.
  destruct (line_from_points a b Hab) as [AB [HaAB HbAB]].
  destruct (exists_point_off_line AB) as [x Hx].
  destruct (sq_exists_side a b x AB) as [c [d [Hs _]]];
    [repeat split; assumption |].
  exists (area a b c + area c d a). exact (sq_on_intro a b c d Hs).
Qed.

(** The lines of a square. *)
Lemma square_pgram : forall a b c d, square a b c d ->
  exists AB BC CD DA, pgram a b c d AB BC CD DA.
Proof. intros a b c d [Hp _]. exact Hp. Qed.

(** A diameter bisects the square (I.34). *)
Lemma sq_half : forall a b c d,
  square a b c d -> area c d a = area a b c.
Proof.
  intros a b c d Hs.
  destruct (square_pgram a b c d Hs) as [AB [BC [CD [DA Hp]]]].
  pose proof (pgram_bisect a b c d AB BC CD DA Hp) as E.
  unfold quad_area_ac in E.
  euclid_finish.
Qed.

(** The half-squares on equal sides are equal (I.4). *)
Lemma sq_tri_eq : forall a b c d p q r s,
  square a b c d -> square p q r s -> length a b = length p q ->
  area a b c = area p q r.
Proof.
  intros a b c d p q r s Hs Ht E.
  destruct (square_pgram a b c d Hs) as [AB [BC [CD [DA Hp]]]].
  destruct (square_pgram p q r s Ht) as [PQ [QR [RS [SP Hq]]]].
  destruct Hs as [_ Hs]. destruct Ht as [_ Ht].
  destruct Hp as [Hc _]. destruct Hq as [Hd _].
  pose proof (cquad_distinct _ _ _ _ _ _ _ _ Hc).
  pose proof (cquad_distinct _ _ _ _ _ _ _ _ Hd).
  unfold cquad in Hc, Hd.
  euclid_intros.
  euclid_apply (line_from_points a c) as AC.
  euclid_apply (line_from_points p r) as PR.
  euclid_apply (proposition_4 b a c q p r AB AC BC PQ PR QR).
  euclid_apply (area_congruence a b c p q r).
  euclid_finish.
Qed.

(** S2: equal lines have equal squares. *)
Lemma sq_on_eq : forall a b c d A B,
  length a b = length c d -> sq_on a b A -> sq_on c d B -> A = B.
Proof.
  intros a b c d A B E [p [q [Hs HA]]] [r [s [Ht HB]]].
  pose proof (sq_half a b p q Hs). pose proof (sq_half c d r s Ht).
  pose proof (sq_tri_eq a b p q c d r s Hs Ht E).
  euclid_finish.
Qed.

(** S1: the square on ab is one area. *)
Lemma sq_on_unique : forall a b A B, sq_on a b A -> sq_on a b B -> A = B.
Proof. intros a b A B. apply sq_on_eq. reflexivity. Qed.

(** The square abcd read from b: bad c. *)
Lemma square_flip : forall a b c d, square a b c d -> square b a d c.
Proof.
  intros a b c d Hs.
  destruct (square_pgram a b c d Hs) as [AB [BC [CD [DA Hp]]]].
  pose proof Hp as [Hc [Hn1 Hn2]].
  pose proof (cquad_distinct _ _ _ _ _ _ _ _ Hc).
  destruct Hs as [_ Hs].
  unfold cquad in Hc.
  euclid_intros.
  assert (Hq : pgram b a d c AB DA CD BC).
  { apply pgram_intro; try euclid_finish.
    apply not_intersects_sym; euclid_finish. }
  unfold square. split.
  - exists AB, DA, CD, BC. exact Hq.
  - euclid_finish.
Qed.

Lemma sq_on_sym : forall a b A, sq_on a b A -> sq_on b a A.
Proof.
  intros a b A HA.
  destruct HA as [c [d [Hs HA]]].
  pose proof (square_flip a b c d Hs) as Ht.
  pose proof (sq_on_intro b a d c Ht) as Hb.
  assert (E : A = area b a d + area d c b).
  { apply (sq_on_eq a b b a); [apply segment_symmetric | | exact Hb].
    exists c, d. split; assumption. }
  rewrite E. exact Hb.
Qed.

(** The greater side has the greater square: cut off the smaller
    right isosceles triangle at the corner d of the greater (I.3, I.4),
    and compare by [sum_areas_if]. *)
Lemma sq_lt : forall a b p q c d r s,
  square a b p q -> square c d r s -> length a b < length c d ->
  area a b p < area c d r.
Proof.
  intros a b p q c d r s Hs Ht Hlt.
  destruct (square_pgram a b p q Hs) as [AB [BP [PQ [QA Hp]]]].
  destruct (square_pgram c d r s Ht) as [CD [DR [RS [SC Hq]]]].
  destruct Hs as [_ Hs]. destruct Ht as [_ Ht].
  destruct Hp as [Hc _]. destruct Hq as [Hd _].
  pose proof (cquad_distinct _ _ _ _ _ _ _ _ Hc).
  pose proof (cquad_distinct _ _ _ _ _ _ _ _ Hd).
  unfold cquad in Hc, Hd.
  euclid_intros.
  euclid_apply (proposition_3 d c a b CD AB) as x.
  euclid_apply (proposition_3 d r a b DR AB) as y.
  euclid_apply (equal_angles d c x r y CD DR).
  euclid_apply (line_from_points x y) as XY.
  euclid_apply (line_from_points a p) as AP.
  euclid_apply (proposition_4 d x y b a p CD XY DR AB AP BP).
  euclid_apply (area_congruence x d y a b p).
  euclid_apply (sum_areas_if d c x r CD).
  euclid_apply (sum_areas_if d r y x DR).
  euclid_apply (area_pos x c r CD).
  euclid_finish.
Qed.

(** S3: lines whose squares are equal are equal. *)
Lemma sq_on_inj : forall a b c d A B,
  sq_on a b A -> sq_on c d B -> A = B -> length a b = length c d.
Proof.
  intros a b c d A B [p [q [Hs HA]]] [r [s [Ht HB]]] E.
  pose proof (sq_half a b p q Hs). pose proof (sq_half c d r s Ht).
  destruct (mlt_total (length a b) (length c d)) as [L|[Q|L]].
  - pose proof (sq_lt a b p q c d r s Hs Ht L). exfalso. euclid_finish.
  - exact Q.
  - pose proof (sq_lt c d r s a b p q Ht Hs L). exfalso. euclid_finish.
Qed.

End Squares.

Print Assumptions sq_on_exists.
Print Assumptions sq_exists_side.
Print Assumptions sq_on_unique.
Print Assumptions sq_on_sym.
Print Assumptions sq_on_eq.
Print Assumptions sq_on_inj.
Print Assumptions sq_on_intro.
Print Assumptions p46_square.
Print Assumptions square_pgram.
Print Assumptions sq_half.
Print Assumptions sq_tri_eq.
Print Assumptions square_flip.
Print Assumptions sq_lt.
