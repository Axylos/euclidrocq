(** * SystemE_Core.v: Avigad–Dean–Mumma's formal system E, in Coq

    Source: J. Avigad, E. Dean, J. Mumma, "A formal system for Euclid's
    Elements", Review of Symbolic Logic 2 (2009), arXiv:0810.4315, §3,
    plus Avigad's published errata (euclid_notes.htm).  Cross-referenced
    with LeanEuclid (SystemE/Theory/...); field names are LeanEuclid's.

    Purely synthetic: no reals, no coordinates, no arithmetic on
    magnitudes.  Segments, angles and areas are three separate types, each
    a [Magnitude] (Magnitude.v).

    No global axioms.  The whole system is the typeclass [SystemE]; use it
    with
        From SystemE Require Import SystemE_Core.
        Section S.  Context `{SystemE}.  ...
    A model of [SystemE] (e.g. built from a Euclidean plane) would prove
    the rules consistent.

    Layout (one file, because the build lists only this file):
      1. ESignature      — sorts, relations, functions (§3.1)
      2. EConstructions  — construction rules (§3.3)
      3. EDiagrammatic   — diagrammatic inferences (§3.4)
      4. EMetric         — metric inferences (§3.5)
      5. ETransfer       — transfer inferences (§3.6)
      6. ESuperposition  — superposition (§3.7)
      7. SystemE         — the bundle
      8. Sanity checks *)


From Coq Require List.
From SystemE Require Export Magnitude.

Local Open Scope mag_scope.

(** * Signature: the language of E (§3.1)

    Six sorts: points, lines, circles, and the magnitude sorts segment,
    angle, area.  LeanEuclid uses ℝ for length/degree/area; here they land
    in three abstract magnitude types instead. *)

Class ESignature := {
  (** diagram sorts (opaque) *)
  Point : Type;
  Line : Type;
  Circle : Type;

  (** magnitude sorts: three distinct types *)
  Segment : Type;
  Angle : Type;
  Area : Type;
  segment_magnitude :: Magnitude Segment;
  angle_magnitude :: Magnitude Angle;
  area_magnitude :: Magnitude Area;

  (** basic relations, §3.1.  LeanEuclid: Point.onLine, Point.sameSide,
      between, Point.onCircle, Point.insideCircle, Point.isCentre,
      Line.intersectsLine, Line.intersectsCircle, Circle.intersectsCircle *)
  on_line : Point -> Line -> Prop;
  same_side : Point -> Point -> Line -> Prop;
  (** [between a b c]: a, b, c distinct, collinear, b strictly between a and c *)
  between : Point -> Point -> Point -> Prop;
  on_circle : Point -> Circle -> Prop;
  inside_circle : Point -> Circle -> Prop;
  is_centre : Point -> Circle -> Prop;
  (** "intersects" means intersects transversally (§3.1) *)
  intersects_line : Line -> Line -> Prop;
  intersects_circle : Line -> Circle -> Prop;
  circles_intersect : Circle -> Circle -> Prop;

  (** magnitude-valued functions, §3.1: ab, ∠abc, △abc *)
  length : Point -> Point -> Segment;
  angle : Point -> Point -> Point -> Angle;
  area : Point -> Point -> Point -> Area;

  (** the constant "right-angle" of the angle sort (LeanEuclid: Angle.Right, ∟) *)
  right_angle : Angle
}.

Section Defs.
Context `{ESignature}.

(** diff-side(a, b, L), §3.1.  LeanEuclid: Point.opposingSides *)
Definition opposite_sides (a b : Point) (L : Line) : Prop :=
  ~ on_line a L /\ ~ on_line b L /\ ~ same_side a b L.

(** outside(a, α), §3.1.  LeanEuclid: Point.outsideCircle *)
Definition outside_circle (a : Point) (C : Circle) : Prop :=
  ~ inside_circle a C /\ ~ on_circle a C.

(** The optional "[distinct from ...]" clause of the point-construction
    rules (§3.3): the new point differs from every point in [ps] and lies on
    no line of [Ls] and no circle of [Cs].  (LeanEuclid has only one-point
    variants such as [exists_distincts_points_on_line].) *)
Definition avoids (a : Point) (ps : list Point) (Ls : list Line)
    (Cs : list Circle) : Prop :=
  (forall p, List.In p ps -> a <> p) /\
  (forall L, List.In L Ls -> ~ on_line a L) /\
  (forall C, List.In C Cs -> ~ on_circle a C).

(** "[L is distinct from lines ...]" *)
Definition line_not_in (L : Line) (Ls : list Line) : Prop :=
  forall M, List.In M Ls -> L <> M.

(** "[α is distinct from other circles]" *)
Definition circle_not_in (C : Circle) (Cs : list Circle) : Prop :=
  forall D, List.In D Cs -> C <> D.

End Defs.

(* ================================================================== *)
(** * construction rules of System E (§3.3)

    Each rule Π ⇒ ∃x. Θ is a field  [forall ..., Π -> exists x, Θ].
    The optional "[distinct from ...]" clauses are made explicit with lists
    of points/lines/circles to avoid (see [avoids] above); pass
    [nil] for none. *)


Class EConstructions `{ESignature} := {

  (** ** Points *)

  (** §3.3 Points 1: let a be a point [distinct from ...].
      LeanEuclid: arbitrary_point / distinct_points (one point only). *)
  distinct_points :
    forall ps Ls Cs, exists a, avoids a ps Ls Cs;

  (** §3.3 Points 2: let a be a point on L [distinct from ...].
      Prerequisite: [L distinct from the lines avoided].
      LeanEuclid: line_nonempty / exists_distincts_points_on_line. *)
  exists_distincts_points_on_line :
    forall L ps Ls Cs, line_not_in L Ls ->
      exists a, on_line a L /\ avoids a ps Ls Cs;

  (** §3.3 Points 3: let a be a point on L between b and c [distinct from ...].
      LeanEuclid: exists_point_between_points_on_line /
      exists_point_between_points_not_on_line. *)
  exists_point_between_points_not_on_line :
    forall L b c ps Ls Cs,
      on_line b L -> on_line c L -> b <> c -> line_not_in L Ls ->
      exists a, on_line a L /\ between b a c /\ avoids a ps Ls Cs;

  (** §3.3 Points 4: let a be a point on L extending the segment from b to c
      [distinct from ...].  LeanEuclid: extend_point / extend_point_not_on_line. *)
  extend_point_not_on_line :
    forall L b c ps Ls Cs,
      on_line b L -> on_line c L -> b <> c -> line_not_in L Ls ->
      exists a, on_line a L /\ between b c a /\ avoids a ps Ls Cs;

  (** §3.3 Points 5: let a be a point on the same side of L as b
      [distinct from ...].  LeanEuclid: point_same_side / distinct_point_same_side. *)
  distinct_point_same_side :
    forall L b ps Ls Cs, ~ on_line b L ->
      exists a, same_side a b L /\ avoids a ps Ls Cs;

  (** §3.3 Points 6: let a be a point on the side of L opposite b
      [distinct from ...].  The paper's printed conclusion reads "a is not on
      L, a is on the same side of L as b", an evident typo (it would just
      repeat rule 5 and contradict the rule's name "opposite b"); we use
      "a and b are not on the same side of L", as
      LeanEuclid does (exists_point_opposite /
      exists_distinct_point_opposite_side, via opposingSides). *)
  exists_distinct_point_opposite_side :
    forall L b ps Ls Cs, ~ on_line b L ->
      exists a, ~ on_line a L /\ ~ same_side a b L /\ avoids a ps Ls Cs;

  (** §3.3 Points 7: let a be a point on α [distinct from ...].
      Prerequisite: [α distinct from the circles avoided].
      LeanEuclid: exists_point_on_circle / exists_distinct_point_on_circle. *)
  exists_distinct_point_on_circle :
    forall α ps Ls Cs, circle_not_in α Cs ->
      exists a, on_circle a α /\ avoids a ps Ls Cs;

  (** §3.3 Points 8: let a be a point inside α [distinct from ...].
      LeanEuclid: exists_point_inside_circle / exists_distinct_point_inside_circle. *)
  exists_distinct_point_inside_circle :
    forall α ps Ls Cs,
      exists a, inside_circle a α /\ avoids a ps Ls Cs;

  (** §3.3 Points 9: let a be a point outside α [distinct from ...].
      LeanEuclid: exists_point_outside_circle / exists_distinct_point_outside_circle. *)
  exists_distinct_point_outside_circle :
    forall α ps Ls Cs,
      exists a, outside_circle a α /\ avoids a ps Ls Cs;

  (** ** Lines and circles *)

  (** §3.3 Lines and circles 1: let L be the line through a and b.
      LeanEuclid: line_from_points. *)
  line_from_points :
    forall a b, a <> b -> exists L, on_line a L /\ on_line b L;

  (** §3.3 Lines and circles 2: let α be the circle with centre a through b.
      LeanEuclid: circle_from_points. *)
  circle_from_points :
    forall a b, a <> b -> exists α, is_centre a α /\ on_circle b α;

  (** ** Intersections *)

  (** §3.3 Intersections 1.  LeanEuclid: intersection_lines. *)
  intersection_lines :
    forall L M, intersects_line L M -> exists a, on_line a L /\ on_line a M;

  (** §3.3 Intersections 2: a point of intersection of α and L.
      (No separate LeanEuclid rule; it follows from its
      intersections_circle_line.) *)
  intersection_circle_line :
    forall α L, intersects_circle L α -> exists a, on_circle a α /\ on_line a L;

  (** §3.3 Intersections 3: the two points of intersection of α and L.
      LeanEuclid: intersections_circle_line. *)
  intersections_circle_line :
    forall α L, intersects_circle L α ->
      exists a b, on_circle a α /\ on_line a L /\
                  on_circle b α /\ on_line b L /\ a <> b;

  (** §3.3 Intersections 4: the intersection of L and α between b and c.
      LeanEuclid: intersection_circle_line_between_points. *)
  intersection_circle_line_between_points :
    forall α L b c,
      inside_circle b α -> on_line b L ->
      ~ inside_circle c α -> ~ on_circle c α -> on_line c L ->
      exists a, on_circle a α /\ on_line a L /\ between b a c;

  (** §3.3 Intersections 5: the intersection of L and α extending the
      segment from c to b.  LeanEuclid: intersection_circle_line_extending_points. *)
  intersection_circle_line_extending_points :
    forall α L b c,
      inside_circle b α -> on_line b L -> c <> b -> on_line c L ->
      exists a, on_circle a α /\ on_line a L /\ between a b c;

  (** §3.3 Intersections 6.  LeanEuclid: intersection_circles. *)
  intersection_circles :
    forall α β, circles_intersect α β -> exists a, on_circle a α /\ on_circle a β;

  (** §3.3 Intersections 7: the two points of intersection of α and β.
      (Not in LeanEuclid.) *)
  intersections_circles :
    forall α β, circles_intersect α β ->
      exists a b, on_circle a α /\ on_circle a β /\
                  on_circle b α /\ on_circle b β /\ a <> b;

  (** §3.3 Intersections 8: the intersection of α and β on the same side
      of L (the line through their centres c, d) as b.
      LeanEuclid: intersection_same_side. *)
  intersection_same_side :
    forall α β b c d L,
      circles_intersect α β -> is_centre c α -> is_centre d β ->
      on_line c L -> on_line d L -> ~ on_line b L ->
      exists a, on_circle a α /\ on_circle a β /\ same_side a b L;

  (** §3.3 Intersections 9: the intersection of α and β on the side of L
      opposite b.  LeanEuclid: intersection_opposite_side (same content,
      phrased with opposingSides). *)
  intersection_opposite_side :
    forall α β b c d L,
      circles_intersect α β -> is_centre c α -> is_centre d β ->
      on_line c L -> on_line d L -> ~ on_line b L ->
      exists a, on_circle a α /\ on_circle a β /\
                ~ same_side a b L /\ ~ on_line a L
}.

(* ================================================================== *)
(** * diagrammatic inferences of System E (§3.4)

    The equality axioms of §3.4 are Coq's own equality and are not repeated.
    Hypotheses are curried (LeanEuclid bundles them with ∧). *)


Class EDiagrammatic `{ESignature} := {

  (** ** Generalities *)

  (** §3.4 generalities 1.  LeanEuclid: two_points_determine_line. *)
  two_points_determine_line :
    forall a b L M, a <> b -> on_line a L -> on_line b L ->
      on_line a M -> on_line b M -> L = M;

  (** §3.4 generalities 2.  LeanEuclid: centre_unique. *)
  centre_unique :
    forall a b α, is_centre a α -> is_centre b α -> a = b;

  (** §3.4 generalities 3.  LeanEuclid: center_inside_circle. *)
  center_inside_circle :
    forall a α, is_centre a α -> inside_circle a α;

  (** §3.4 generalities 4.  LeanEuclid: inside_not_on_circle. *)
  inside_not_on_circle :
    forall a α, inside_circle a α -> ~ on_circle a α;

  (** ** Betweenness *)

  (** §3.4 betweenness 1.  LeanEuclid: between_symm. *)
  between_symm :
    forall a b c, between a b c ->
      between c b a /\ a <> b /\ a <> c /\ ~ between b a c;

  (** §3.4 betweenness 2.  LeanEuclid: between_same_line_out. *)
  between_same_line_out :
    forall a b c L, between a b c -> on_line a L -> on_line b L -> on_line c L;

  (** §3.4 betweenness 3.  LeanEuclid: between_same_line_in. *)
  between_same_line_in :
    forall a b c L, between a b c -> on_line a L -> on_line c L -> on_line b L;

  (** §3.4 betweenness 4.  LeanEuclid: between_trans_in. *)
  between_trans_in :
    forall a b c d, between a b c -> between a d b -> between a d c;

  (** §3.4 betweenness 5.  LeanEuclid: between_trans_out. *)
  between_trans_out :
    forall a b c d, between a b c -> between b c d -> between a b d;

  (** §3.4 betweenness 6.  LeanEuclid: between_points. *)
  between_points :
    forall a b c L, a <> b -> b <> c -> c <> a ->
      on_line a L -> on_line b L -> on_line c L ->
      between a b c \/ between b a c \/ between a c b;

  (* §3.4 betweenness 7 is not an axiom here: it is proved from the
     other rules as the lemma [between_not_trans] after this class. *)

  (** ** Same side *)

  (** §3.4 same-side 1.  LeanEuclid: same_side_rfl. *)
  same_side_rfl :
    forall a L, ~ on_line a L -> same_side a a L;

  (** §3.4 same-side 2.  LeanEuclid: same_side_symm. *)
  same_side_symm :
    forall a b L, same_side a b L -> same_side b a L;

  (** §3.4 same-side 3.  LeanEuclid: same_side_not_on_line. *)
  same_side_not_on_line :
    forall a b L, same_side a b L -> ~ on_line a L;

  (** §3.4 same-side 4.  LeanEuclid: same_side_trans. *)
  same_side_trans :
    forall a b c L, same_side a b L -> same_side a c L -> same_side b c L;

  (** §3.4 same-side 5.  LeanEuclid: same_side_pigeon_hole, which drops the
      hypothesis ~same_side a b L and adds same_side a b L as a disjunct
      instead (classically equivalent).  We follow the paper. *)
  same_side_pigeon_hole :
    forall a b c L, ~ on_line a L -> ~ on_line b L -> ~ on_line c L ->
      ~ same_side a b L -> same_side a c L \/ same_side b c L;

  (** ** Pasch *)

  (** §3.4 Pasch 1.  LeanEuclid: pasch_1. *)
  pasch_1 :
    forall a b c L, between a b c -> same_side a c L -> same_side a b L;

  (** §3.4 Pasch 2.  LeanEuclid: pasch_2. *)
  pasch_2 :
    forall a b c L, between a b c -> on_line a L -> ~ on_line b L ->
      same_side b c L;

  (* §3.4 Pasch 3 is not an axiom here: it is proved from Pasch 1 as the
     lemma [pasch_3] after this class. *)

  (** §3.4 Pasch 4.  LeanEuclid: pasch_4. *)
  pasch_4 :
    forall a b c L M, L <> M -> on_line b L -> on_line b M ->
      on_line a M -> on_line c M -> a <> c -> a <> b -> c <> b ->
      ~ same_side a c L -> between a b c;

  (** ** Triple incidence *)

  (** §3.4 triple incidence 1.  LeanEuclid: triple_incidence_1. *)
  triple_incidence_1 :
    forall L M N a b c d,
      on_line a L -> on_line a M -> on_line a N ->
      on_line b L -> on_line c M -> on_line d N ->
      same_side c d L -> same_side b c N -> ~ same_side b d M;

  (** §3.4 triple incidence 2.  LeanEuclid: triple_incidence_2. *)
  triple_incidence_2 :
    forall L M N a b c d,
      on_line a L -> on_line a M -> on_line a N ->
      on_line b L -> on_line c M -> on_line d N ->
      same_side c d L -> ~ same_side b d M -> ~ on_line d M -> b <> a ->
      same_side b c N;

  (** §3.4 triple incidence 3.  LeanEuclid: triple_incidence_3. *)
  triple_incidence_3 :
    forall L M N a b c d e,
      on_line a L -> on_line a M -> on_line a N ->
      on_line b L -> on_line c M -> on_line d N ->
      same_side c d L -> same_side b c N ->
      same_side d e M -> same_side c e N -> same_side c e L;

  (** ** Circles *)

  (** §3.4 circle 1.  LeanEuclid: circle_line_intersections. *)
  circle_line_intersections :
    forall a b c L α,
      on_line a L -> on_line b L -> on_line c L ->
      inside_circle a α -> on_circle b α -> on_circle c α -> b <> c ->
      between b a c;

  (** §3.4 circle 2 ("inside α or on α" written as ~outside).
      LeanEuclid: circle_points_between. *)
  circle_points_between :
    forall a b c α,
      ~ outside_circle a α -> ~ outside_circle b α -> between a c b ->
      inside_circle c α;

  (** §3.4 circle 3.  LeanEuclid: circle_points_extend. *)
  circle_points_extend :
    forall a b c α,
      ~ outside_circle a α -> ~ inside_circle c α -> between a c b ->
      outside_circle b α;

  (** §3.4 circle 4.  LeanEuclid: circles_intersections_diff_side. *)
  circles_intersections_diff_side :
    forall a b c d α β L,
      α <> β -> on_circle c α -> on_circle c β ->
      on_circle d α -> on_circle d β -> c <> d ->
      is_centre a α -> is_centre b β -> on_line a L -> on_line b L ->
      ~ same_side c d L;

  (** ** Intersection *)

  (** §3.4 intersection 1.  LeanEuclid: intersection_lines_opposing. *)
  intersection_lines_opposing :
    forall a b L M, opposite_sides a b L -> on_line a M -> on_line b M ->
      intersects_line L M;

  (** §3.4 intersection 2.  LeanEuclid: intersection_circle_line_1. *)
  intersection_circle_line_1 :
    forall a b α L,
      ~ outside_circle a α -> ~ outside_circle b α -> opposite_sides a b L ->
      intersects_circle L α;

  (** §3.4 intersection 3.  LeanEuclid: intersection_circle_line_2. *)
  intersection_circle_line_2 :
    forall a α L, inside_circle a α -> on_line a L -> intersects_circle L α;

  (** §3.4 intersection 4.  DEVIATION FROM THE PAPER.  The paper prints
      "If a is on or inside α, b is on or inside α, a is inside β, and b is
      outside β, then α and β intersect", which is UNSOUND: take β a small
      circle concentric with a large α, a their common centre, and b inside
      α but outside β.  We follow LeanEuclid (intersection_circle_circle_1)
      and require a to be ON α; that version is sound. *)
  intersection_circle_circle_1 :
    forall a b α β,
      on_circle a α -> ~ outside_circle b α ->
      inside_circle a β -> outside_circle b β ->
      circles_intersect α β;

  (** §3.4 intersection 5.  LeanEuclid: intersection_circle_circle_2. *)
  intersection_circle_circle_2 :
    forall a b α β,
      on_circle a α -> inside_circle b α -> inside_circle a β -> on_circle b β ->
      circles_intersect α β
}.

(* Not included (LeanEuclid extras, "Not in [Avigad et al., 2009]"):
   intersection_lines_common_point, parallel_line_unique (Playfair),
   intersection_symm, parallelogram_same_side. *)


(* ================================================================== *)
(** * metric inferences of System E (§3.5)

    The general laws of magnitudes ("+ is associative and commutative with
    identity 0; < is a linear order with least element 0; x < y implies
    x + z < y + z") are exactly the fields of [Magnitude] (Magnitude.v),
    which each of Segment, Angle, Area carries.  This class holds the
    paper's nine specific axioms.  Items 2, 7 and the lower half of 5
    (magnitudes are >= 0) already follow from [Magnitude] and are proved
    below as lemmas rather than assumed. *)



Class EMetric `{ESignature} := {

  (** §3.5 metric 1 (⇒).  LeanEuclid: zero_segment_if. *)
  zero_segment_if :
    forall a b, length a b = 0m -> a = b;

  (** §3.5 metric 1 (⇐).  LeanEuclid: zero_segment_onlyif. *)
  zero_segment_onlyif :
    forall a b, a = b -> length a b = 0m;

  (** §3.5 metric 3.  LeanEuclid: segment_symmetric. *)
  segment_symmetric :
    forall a b, length a b = length b a;

  (** §3.5 metric 4: "a ≠ b and a ≠ c imply ∠abc = ∠cba", as printed in
      the paper.  LeanEuclid (angle_symm) instead assumes a ≠ b and b ≠ c
      (the natural reading, since ∠abc is meaningless when the vertex b
      equals a or c).  Neither hypothesis set implies the other, but the
      paper's version implies LeanEuclid's (if a = c the conclusion is
      trivial), so we follow the paper.  It is still sound: a model may set
      every degenerate angle (vertex equal to an endpoint) to 0. *)
  angle_symm :
    forall a b c, a <> b -> a <> c -> angle a b c = angle c b a;

  (** §3.5 metric 5, upper half: ∠abc ≤ right-angle + right-angle.
      LeanEuclid: angle_range (both halves; the lower half 0 ≤ ∠abc is
      [angle_nonneg] below). *)
  angle_range :
    forall a b c, angle a b c <= right_angle + right_angle;

  (** §3.5 metric 6.  LeanEuclid: degenerated_area. *)
  degenerated_area :
    forall a b, area a a b = 0m;

  (** §3.5 metric 8, first part.  LeanEuclid: area_symm_1. *)
  area_symm_1 :
    forall a b c, area a b c = area c a b;

  (** §3.5 metric 8, second part.  LeanEuclid: area_symm_2. *)
  area_symm_2 :
    forall a b c, area a b c = area a c b;

  (** §3.5 metric 9.  LeanEuclid: area_congruence. *)
  area_congruence :
    forall a b c a' b' c',
      length a b = length a' b' -> length b c = length b' c' ->
      length c a = length c' a' ->
      angle a b c = angle a' b' c' -> angle b c a = angle b' c' a' ->
      angle c a b = angle c' a' b' ->
      area a b c = area a' b' c'
}.

(** ** Metric items that follow from [Magnitude] *)

Local Lemma mag_nonneg {M} `{Magnitude M} : forall x : M, 0m <= x.
Proof.
  intro x. destruct (mlt_total mzero x) as [Hlt | [Heq | Hgt]].
  - left; exact Hlt.
  - right; exact Heq.
  - exfalso; exact (mzero_least x Hgt).
Qed.

Section Derived.
Context `{ESignature}.

(** §3.5 metric 2: ab ≥ 0.  LeanEuclid: segment_gte_zero (an axiom there). *)
Lemma segment_gte_zero : forall a b, 0m <= length a b.
Proof. intros; apply mag_nonneg. Qed.

(** §3.5 metric 5, lower half: 0 ≤ ∠abc.  (Part of LeanEuclid's angle_range.) *)
Lemma angle_nonneg : forall a b c, 0m <= angle a b c.
Proof. intros; apply mag_nonneg. Qed.

(** §3.5 metric 7: △abc ≥ 0.  LeanEuclid: area_gte_zero (an axiom there). *)
Lemma area_gte_zero : forall a b c, 0m <= area a b c.
Proof. intros; apply mag_nonneg. Qed.

End Derived.

(* ================================================================== *)
(** * transfer inferences of System E (§3.6)

    Biconditionals of the paper are split into _if / _onlyif fields,
    following LeanEuclid's naming. *)



Class ETransfer `{ESignature} := {

  (** ** Diagram-segment transfer *)

  (** §3.6 diagram-segment 1.  LeanEuclid: between_if. *)
  between_if :
    forall a b c, between a b c -> length a b + length b c = length a c;

  (** §3.6 diagram-segment 2.  LeanEuclid: equal_circles. *)
  equal_circles :
    forall a b c α β,
      is_centre a α -> is_centre a β -> on_circle b α -> on_circle c β ->
      length a b = length a c -> α = β;

  (** §3.6 diagram-segment 3 (⇒).  LeanEuclid: point_on_circle_if. *)
  point_on_circle_if :
    forall a b c α,
      is_centre a α -> on_circle b α -> length a c = length a b -> on_circle c α;

  (** §3.6 diagram-segment 3 (⇐).  LeanEuclid: point_on_circle_onlyif. *)
  point_on_circle_onlyif :
    forall a b c α,
      is_centre a α -> on_circle b α -> on_circle c α -> length a c = length a b;

  (** §3.6 diagram-segment 4 (⇒).  LeanEuclid: point_in_circle_if. *)
  point_in_circle_if :
    forall a b c α,
      is_centre a α -> on_circle b α -> length a c < length a b ->
      inside_circle c α;

  (** §3.6 diagram-segment 4 (⇐).  LeanEuclid: point_in_circle_onlyif. *)
  point_in_circle_onlyif :
    forall a b c α,
      is_centre a α -> on_circle b α -> inside_circle c α ->
      length a c < length a b;

  (** ** Diagram-angle transfer *)

  (** §3.6 diagram-angle 1 (⇒).  LeanEuclid: degenerated_angle_if. *)
  degenerated_angle_if :
    forall a b c L,
      a <> b -> a <> c -> on_line a L -> on_line b L ->
      on_line c L -> ~ between b a c -> angle b a c = 0m;

  (** §3.6 diagram-angle 1 (⇐).  LeanEuclid: degenerated_angle_onlyif. *)
  degenerated_angle_onlyif :
    forall a b c L,
      a <> b -> a <> c -> on_line a L -> on_line b L ->
      angle b a c = 0m -> on_line c L /\ ~ between b a c;

  (** §3.6 diagram-angle 2 (⇒).  The paper's hypothesis "a ≠ q" is a typo
      for a ≠ b (LeanEuclid reads it the same way).
      LeanEuclid: sum_angles_if. *)
  sum_angles_if :
    forall a b c d L M,
      on_line a L -> on_line a M -> on_line b L -> on_line c M ->
      a <> b -> a <> c -> ~ on_line d L -> ~ on_line d M -> L <> M ->
      angle b a c = angle b a d + angle d a c ->
      same_side b d M /\ same_side c d L;

  (** §3.6 diagram-angle 2 (⇐).  LeanEuclid: sum_angles_onlyif. *)
  sum_angles_onlyif :
    forall a b c d L M,
      on_line a L -> on_line a M -> on_line b L -> on_line c M ->
      a <> b -> a <> c -> ~ on_line d L -> ~ on_line d M -> L <> M ->
      same_side b d M -> same_side c d L ->
      angle b a c = angle b a d + angle d a c;

  (** §3.6 diagram-angle 3 (⇒).  LeanEuclid: perpendicular_if. *)
  perpendicular_if :
    forall a b c d L,
      on_line a L -> on_line b L -> between a c b -> ~ on_line d L ->
      angle a c d = angle d c b -> angle a c d = right_angle;

  (** §3.6 diagram-angle 3 (⇐).  LeanEuclid: perpendicular_onlyif. *)
  perpendicular_onlyif :
    forall a b c d L,
      on_line a L -> on_line b L -> between a c b -> ~ on_line d L ->
      angle a c d = right_angle -> angle a c d = angle d c b;

  (** §3.6 diagram-angle 4.  LeanEuclid: equal_angles. *)
  equal_angles :
    forall a b b' c c' L M,
      on_line a L -> on_line b L -> on_line b' L ->
      on_line a M -> on_line c M -> on_line c' M ->
      b <> a -> b' <> a -> c <> a -> c' <> a ->
      ~ between b a b' -> ~ between c a c' ->
      angle b a c = angle b' a c';

  (** §3.6 diagram-angle 5 (Euclid's parallel postulate).  The paper prints
      "a and d are on the same side of N", but d is on N, so as printed the
      rule could never fire; we use M, as the paper's Figure 6 and
      LeanEuclid do (see docs/AUDIT.md).  Otherwise as in the paper:
      L and N intersect, and every common point e of L and N is on the same
      side of M as a.  LeanEuclid (lines_intersect) states the weaker-looking
      but interderivable "∃ e on L and N with e same side of M as a". *)
  lines_intersect :
    forall a b c d L M N,
      on_line a L -> on_line b L -> on_line b M -> on_line c M ->
      on_line c N -> on_line d N -> b <> c -> same_side a d M ->
      angle a b c + angle b c d < right_angle + right_angle ->
      intersects_line L N /\
      (forall e, on_line e L -> on_line e N -> same_side e a M);

  (** ** Diagram-area transfer *)

  (** §3.6 diagram-area 1 (⇒).  LeanEuclid: degenerated_area_if. *)
  degenerated_area_if :
    forall a b c L,
      on_line a L -> on_line b L -> a <> b -> area a b c = 0m -> on_line c L;

  (** §3.6 diagram-area 1 (⇐).  LeanEuclid: degenerated_area_onlyif. *)
  degenerated_area_onlyif :
    forall a b c L,
      on_line a L -> on_line b L -> a <> b -> on_line c L -> area a b c = 0m;

  (** §3.6 diagram-area 2 (⇒).  LeanEuclid: sum_areas_if. *)
  sum_areas_if :
    forall a b c d L,
      on_line a L -> on_line b L -> on_line c L ->
      a <> b -> a <> c -> b <> c -> ~ on_line d L ->
      between a c b -> area a c d + area d c b = area a d b;

  (** §3.6 diagram-area 2 (⇐).  LeanEuclid: sum_areas_onlyif. *)
  sum_areas_onlyif :
    forall a b c d L,
      on_line a L -> on_line b L -> on_line c L ->
      a <> b -> a <> c -> b <> c -> ~ on_line d L ->
      area a c d + area d c b = area a d b -> between a c b
}.

(* Not included (LeanEuclid extras, "Not in [Avigad et al., 2009]"):
   flat_angle_if, flat_angle_onlyif, parallelogram_area,
   sum_parallelograms_area, rectangle_area (the last multiplies two
   segment lengths, which has no meaning in a purely synthetic setting). *)

(* ================================================================== *)
(** * superposition (§3.7)

    The paper states two rules, with
      Π1 = {a' = d, ∠a'b'c' = ∠abc, on(b',L), ¬between(b',d,g), same-side(c',h,L)}   (SAS)
      Π2 = {a' = d, ab = a'b', bc = b'c', ca = c'a', on(b',L), ¬between(b',d,g),
            same-side(c',h,L)}                                                      (SSS)
    and the rule: from  Γ, Δ, Πi ⇒ Δ'  infer  Γ ⇒ Δ'  (an elimination rule,
    a', b', c' fresh), under hypotheses saying that a, b, c are distinct and
    noncollinear, d and g are on L, and h is not on L.

    Avigad's published errata (euclid_notes.htm, after Cramer & Schüller)
    note that Π1 as printed is too weak to prove I.4, and replace the two
    rules by ONE rule with
      Π = {a' = d, ∠a'b'c' = ∠abc, ab = a'b', bc = b'c', ca = c'a',
           on(b',L), ¬between(b',d,g), same-side(c',h,L)}.
    We take that corrected rule as the single field [superposition];
    Π1 and Π2 are then trivial consequences (lemmas below).

    Encoding: in Coq an elimination rule "for all P, (∀ b' c', Π → P) → P"
    is the same as an existential, so we state it with [exists] (and
    substitute a' := d).  The paper's eigenvariable restriction (the copies
    may only be used to prove facts about the objects already present) is
    therefore NOT enforced: in Coq one can prove the bare existence of the
    copied triangle from this rule.  That is still true in every Euclidean
    plane (it is I.22/I.23 territory), so soundness w.r.t. the intended
    models is unaffected; only the "Euclid must construct it first"
    discipline is lost.

    LeanEuclid's [superposition] combines both rules differently: it
    requires d ≠ g, packages noncollinearity as formTriangle (three
    pairwise distinct lines), and its conclusion copies all three angles
    and all three sides plus lines through the new points.  That is
    stronger than the errata version (the two extra angles are only
    obtainable in E via SSS = I.8). *)


Class ESuperposition `{ESignature} := {

  (** §3.7 superposition (single rule as corrected in Avigad's errata).
      LeanEuclid: superposition (stronger; see above). *)
  superposition :
    forall a b c d g h L,
      a <> b -> b <> c -> c <> a ->
      (forall M, on_line a M -> on_line b M -> ~ on_line c M) ->
      on_line d L -> on_line g L -> ~ on_line h L ->
      exists b' c',
        angle d b' c' = angle a b c /\
        length a b = length d b' /\ length b c = length b' c' /\
        length c a = length c' d /\
        on_line b' L /\ ~ between b' d g /\ same_side c' h L
}.

Section Derived.
Context `{ESignature} `{ESuperposition}.

(** §3.7 SAS superposition, with Π1 exactly as printed in the paper. *)
Lemma superposition_sas :
  forall a b c d g h L,
    a <> b -> b <> c -> c <> a ->
    (forall M, on_line a M -> on_line b M -> ~ on_line c M) ->
    on_line d L -> on_line g L -> ~ on_line h L ->
    exists b' c',
      angle d b' c' = angle a b c /\
      on_line b' L /\ ~ between b' d g /\ same_side c' h L.
Proof.
  intros a b c d g h L Hab Hbc Hca Hnc Hd Hg Hh.
  destruct (superposition a b c d g h L Hab Hbc Hca Hnc Hd Hg Hh)
    as [b' [c' [Ha [_ [_ [_ [Hb [Hbet Hc]]]]]]]].
  exists b', c'. repeat split; assumption.
Qed.

(** §3.7 SSS superposition, with Π2 as in the paper. *)
Lemma superposition_sss :
  forall a b c d g h L,
    a <> b -> b <> c -> c <> a ->
    (forall M, on_line a M -> on_line b M -> ~ on_line c M) ->
    on_line d L -> on_line g L -> ~ on_line h L ->
    exists b' c',
      length a b = length d b' /\ length b c = length b' c' /\
      length c a = length c' d /\
      on_line b' L /\ ~ between b' d g /\ same_side c' h L.
Proof.
  intros a b c d g h L Hab Hbc Hca Hnc Hd Hg Hh.
  destruct (superposition a b c d g h L Hab Hbc Hca Hnc Hd Hg Hh)
    as [b' [c' [_ [Hs1 [Hs2 [Hs3 [Hb [Hbet Hc]]]]]]]].
  exists b', c'. repeat split; assumption.
Qed.

End Derived.

(* ================================================================== *)
(** * The system E

    [SystemE] bundles the signature and all rule groups.  Every component
    is registered as an instance ([::]), so under [Context `{SystemE}]
    the sorts, relations, magnitude operations ([0m], [+], [<] in
    [mag_scope]) and every rule are available directly. *)

Class SystemE := {
  e_signature :: ESignature;
  e_constructions :: @EConstructions e_signature;
  e_diagrammatic :: @EDiagrammatic e_signature;
  e_metric :: @EMetric e_signature;
  e_transfer :: @ETransfer e_signature;
  e_superposition :: @ESuperposition e_signature
}.

(* ================================================================== *)
(** * Sanity checks: the class is usable *)

(** ** Two of the paper's diagrammatic rules, proved rather than assumed *)

Section DerivedDiagrammatic.
Context `{SystemE}.

(** §3.4 Pasch 3.  Avigad's errata page reports (after B. Northrop) that it
    follows from the other rules; it follows from Pasch 1 alone: if a and c
    were on the same side of L, so would b be, but b is on L.
    LeanEuclid: pasch_3 (an axiom there). *)
Lemma pasch_3 :
  forall a b c L, between a b c -> on_line b L -> ~ same_side a c L.
Proof.
  intros a b c L Habc HbL Hac.
  apply (same_side_not_on_line b a L).
  - apply same_side_symm, (pasch_1 a b c L Habc Hac).
  - exact HbL.
Qed.

(** §3.4 betweenness 7, which the paper notes is a first-order consequence
    of the other rules.  If b were between c and d as well, draw a line L
    through b off the line abcd: by Pasch 3 each of the pairs (a, c),
    (a, d), (c, d) straddles L, but three points off L can't pairwise
    straddle it (same-side 5).  Uses [pasch_3] above, which doesn't use
    this lemma, so there's no circularity.
    LeanEuclid: between_not_trans (an axiom there). *)
Lemma between_not_trans :
  forall a b c d, between a b c -> between a b d -> ~ between c b d.
Proof.
  intros a b c d Habc Habd Hcbd.
  destruct (between_symm _ _ _ Habc) as [_ [Hab _]].
  destruct (between_symm _ _ _ Hcbd) as [Hdbc [Hcb _]].
  destruct (between_symm _ _ _ Hdbc) as [_ [Hdb _]].
  (* N: the line through a and b; c and d are on it too. *)
  destruct (line_from_points a b Hab) as [N [HaN HbN]].
  pose proof (between_same_line_out a b c N Habc HaN HbN) as HcN.
  pose proof (between_same_line_out a b d N Habd HaN HbN) as HdN.
  (* e: a point off N.  L: the line through b and e. *)
  destruct (distinct_points nil (N :: nil) nil) as [e [_ [HeN' _]]].
  assert (HeN : ~ on_line e N) by (apply HeN'; left; reflexivity).
  assert (Hbe : b <> e) by (intros ->; contradiction).
  destruct (line_from_points b e Hbe) as [L [HbL HeL]].
  (* Every point of N other than b is off L, or L would be N. *)
  assert (Hoff : forall x, on_line x N -> x <> b -> ~ on_line x L).
  { intros x HxN Hxb HxL.
    assert (L = N) as -> by
      (apply (two_points_determine_line x b L N); assumption).
    contradiction. }
  assert (HaL : ~ on_line a L) by (apply Hoff; auto).
  assert (HcL : ~ on_line c L) by (apply Hoff; auto).
  assert (HdL : ~ on_line d L) by (apply Hoff; auto).
  pose proof (pasch_3 a b c L Habc HbL) as Hac.
  pose proof (pasch_3 a b d L Habd HbL) as Had.
  pose proof (pasch_3 c b d L Hcbd HbL) as Hcd.
  destruct (same_side_pigeon_hole a c d L HaL HcL HdL Hac); contradiction.
Qed.

End DerivedDiagrammatic.

Module Sanity.
Section Sanity.
Context `{SystemE}.

(** From §3.4 betweenness 1. *)
Lemma between_comm : forall a b c, between a b c -> between c b a.
Proof. intros a b c Hb. apply (between_symm a b c Hb). Qed.

(** From §3.4 betweenness 1, 3: the middle point is on the line through
    the endpoints, and differs from them. *)
Lemma between_on_line_distinct :
  forall a b c L, between a b c -> on_line a L -> on_line c L ->
    on_line b L /\ a <> b.
Proof.
  intros a b c L Hb Ha Hc. split.
  - eapply between_same_line_in; eauto.
  - apply (between_symm a b c Hb).
Qed.

(** §3.6 diagram-segment 1 with §3.5 metric 3: ab + bc = ca. *)
Lemma between_length_sum :
  forall a b c, between a b c -> length a b + length b c = length c a.
Proof.
  intros a b c Hb. rewrite (segment_symmetric c a). apply between_if. exact Hb.
Qed.

(** Uses a construction rule, a diagrammatic rule and the magnitude
    order: a point strictly between b and c gives a segment shorter than
    bc. *)
Lemma exists_shorter_segment :
  forall b c L, on_line b L -> on_line c L -> b <> c ->
    exists a, between b a c /\ length b a < length b c.
Proof.
  intros b c L Hb Hc Hbc.
  destruct (exists_point_between_points_not_on_line L b c nil nil nil
              Hb Hc Hbc) as [a [_ [Hbac _]]].
  - intros M HM; destruct HM.
  - exists a. split; [exact Hbac|].
    rewrite <- (between_if b a c Hbac).
    (* b <> a, so ac > 0, so ba < ba + ac *)
    assert (Hac : a <> c).
    { destruct (between_symm b a c Hbac) as [Hcab _].
      destruct (between_symm c a b Hcab) as [_ [Hca _]].
      intro E. apply Hca. symmetry. exact E. }
    destruct (mlt_total 0m (length a c)) as [Hlt | [Heq | Hgt]].
    + pose proof (madd_lt_mono_r _ _ (length b a) Hlt) as Hm.
      rewrite madd_0_l in Hm.
      rewrite (madd_comm (length a c)) in Hm. exact Hm.
    + exfalso. apply Hac. apply zero_segment_if. symmetry. exact Heq.
    + exfalso. exact (mzero_least _ Hgt).
Qed.

End Sanity.
End Sanity.
