(** * Arcs.v: arcs ("circumferences") of circles as a fourth magnitude

    Design: docs/ARCS.md, option (a1) (§6.1).  This file supersedes the
    draft drafts/arcs_sketch.v.

    Euclid's περιφέρεια, "circumference", is the whole circle line or any
    part of it.  In III.24–30, IV.11–16, VI.33, XII and XIII he compares,
    adds, subtracts, bisects and multiplies circumferences, so they are
    magnitudes; System E (Avigad–Dean–Mumma) has no such sort.  Here:

    - [Arc] is a fourth magnitude type, never compared with segments,
      angles or areas (so [mag_linear] works on it unchanged);
    - [arc α b c p] is the circumference of α cut off by the chord bc,
      on the side of the line bc where p lies.  Euclid's "circumference
      BKC" is [arc α b c k] with k on α; his "circumference AB" (the
      obvious, usually minor, one) is [arc α a b p] for any p on the side
      of ab away from the centre.  p need not lie on α;
    - [circumference α] is the whole circumference of α.

    SEPARATE FROM [SystemE].  Books I–II assume nothing about arcs.  A
    Book III–IV file that needs arcs adds the bundle [SystemEArcs] to its
    context:
        From SystemE Require Import SystemE_Core Arcs.
        Section S.  Context `{SystemE} `{!SystemEArcs}.  ...
    and [Print Assumptions] then shows the arc axioms as part of the
    context, as for every other rule.

    Six axioms (ARCS.md §6.1): A1 symmetry, A2 only the side matters,
    A3 complement, A4 positivity, A5 splitting at a point, A6
    superposition of segments of circles.  Consistency: model/Arcs.v
    proves all six in the analytic R² model, arcs measured by central
    angle (ARCS.md §7).

    Not axioms (ARCS.md §5): no semicircle primitive, no converse of A5
    (false as a naive statement when bc is a diameter), no "equal circles
    have equal circumferences" (to be proved, ARCS.md §6.4).

    Unconstrained terms: [arc α b c p] for degenerate arguments (b = c,
    b or c off α, p on the line bc) is constrained only by A1, as E's
    [angle] is on degenerate triples. *)

From SystemE Require Export SystemE_Core.

Local Open Scope mag_scope.

(** ** Signature *)

Class EArcSig `{ESignature} := {
  Arc : Type;
  arc_magnitude :: Magnitude Arc;
  (** [arc α b c p]: the circumference of α cut off by bc, on p's side *)
  arc : Circle -> Point -> Point -> Point -> Arc;
  (** the whole circumference of α *)
  circumference : Circle -> Arc
}.

(** A chord bc of α, with L the line bc: the standing hypothesis of the
    rules.  b <> c excludes the degenerate chord; L is then the line bc
    (two_points_determine_line). *)
Definition chord `{ESignature} (α : Circle) (b c : Point) (L : Line) : Prop :=
  on_circle b α /\ on_circle c α /\ b <> c /\ on_line b L /\ on_line c L.

(** ** The six rules *)

Class EArcs `{EArcSig} := {

  (** A1.  The circumference bc is the circumference cb (cf. §3.5 metric
      3, ab = ba).  Unconditional: naming the ends in the other order
      changes nothing, even for degenerate arguments. *)
  arc_symm : forall α b c p, arc α b c p = arc α c b p;

  (** A2 (transfer).  Only the side of the chord matters: points p, q on
      the same side of bc mark the same circumference (cf. diagram-angle
      4).  Euclid names an arc by any point on it, or by its side; this is
      what makes the naming well defined.  same_side puts p, q off L. *)
  arc_same_side : forall α b c p q L,
    chord α b c L -> same_side p q L -> arc α b c p = arc α b c q;

  (** A3 (metric).  The two circumferences cut off by a chord make up the
      whole circle: Euclid's "the whole circle is equal to the whole
      circle, therefore the remaining circumference ..." in III.26 and
      III.28 subtracts one of them from the circumference.  Also for a
      diameter (two semicircles).  opposite_sides puts p, q off L. *)
  arc_complement : forall α b c p q L,
    chord α b c L -> opposite_sides p q L ->
    arc α b c p + arc α b c q = circumference α;

  (** A4 (metric).  A circumference cut off by a (non-degenerate) chord
      is a magnitude, not nothing (cf. metric 1: ab = 0 iff a = b).
      p must be off L: [arc α b c p] with p on L is unconstrained. *)
  arc_pos : forall α b c p L,
    chord α b c L -> ~ on_line p L -> 0m < arc α b c p;

  (** A5 (transfer).  A point e of α on p's side of the chord bc divides
      the circumference bc (through e) into be and ec: bc = be + ec,
      where be is the part away from c (q is on the side of line be
      opposite c) and ec the part away from b (r is on the side of line
      ec opposite b).  Cf. diagram-segment 1 and diagram-angle 2: the
      diagram's "part" becomes a [+].  Euclid uses it in IV.11 and IV.15
      ("let BCD be added to each"), IV.16 and VI.33.
      Side conditions: the three chords are non-degenerate, so e <> b,
      e <> c; same_side e p L puts e (and p) off L.  The rule is sound
      when bc, be or ec is a diameter: e, not the centre, picks the
      sides.  Only this direction is an axiom: the naive converse is
      false for a diameter (ARCS.md §5, §9 question 1). *)
  arc_sum : forall α b c e p q r L M N,
    chord α b c L -> chord α b e M -> chord α e c N ->
    same_side e p L -> opposite_sides q c M -> opposite_sides r b N ->
    arc α b c p = arc α b e q + arc α e c r;

  (** A6 (superposition, C.N. 4 as Euclid uses it in III.24).  If the
      triangles abe and a'b'e', inscribed in α and β, have their three
      sides equal, then the segment of α on ab through e, applied to the
      segment of β on a'b' through e', coincides with it, so the
      circumferences are equal.  No "equal circles" hypothesis is needed:
      congruent inscribed triangles force equal radii.  This is not
      III.24 (whose hypothesis is equal angles in the segments, not
      congruent triangles); III.24 is to be proved from it by Euclid's
      III.23/III.10 argument (ARCS.md §6.2).  The distinctness
      hypotheses are on the first triangle; those of the second follow
      from the equal lengths (metric 1). *)
  arc_superposition : forall α β a b e a' b' e',
    on_circle a α -> on_circle b α -> on_circle e α ->
    on_circle a' β -> on_circle b' β -> on_circle e' β ->
    a <> b -> b <> e -> e <> a ->
    length a b = length a' b' -> length b e = length b' e' ->
    length e a = length e' a' ->
    arc α a b e = arc β a' b' e'
}.

(** ** The bundle used by Book III–IV files

    [Context `{SystemE} `{!SystemEArcs}] gives the arc sort, functions and
    the six rules over the same signature as [SystemE]. *)
Class SystemEArcs `{SystemE} := {
  ea_sig :: @EArcSig e_signature;
  ea_rules :: @EArcs e_signature ea_sig
}.

(** ** Definitions (no new axioms)

    Only the circle language of E is needed for these; they live here
    because they belong to Book III. *)

Section ArcDefs.
Context `{ESignature}.

(** Def. III.1: "equal circles are those the diameters of which are
    equal, or the radii of which are equal".

    TRAP (HANDOFF §7): this is NOT the field [equal_circles] of
    [ETransfer], which is E's diagram-segment rule 2 ("same centre and
    equal radius give the same circle").  E has no axiom that every circle
    has a centre (III.1 proves it), so the centres are existential here.
    Radii are well defined by [point_on_circle_onlyif] and
    [centre_unique]. *)
Definition eq_circles (α β : Circle) : Prop :=
  exists o b o' b', is_centre o α /\ on_circle b α /\
    is_centre o' β /\ on_circle b' β /\ length o b = length o' b'.

(** Def. III.9: the angle b a c "stands on" the circumference bc cut off
    by its sides: the circumference of α on the side of the chord bc away
    from the vertex a (a on α, or a the centre; the definition only needs
    a off the line bc).  [p] marks that circumference, so the arc is
    [arc α b c p]. *)
Definition stands_on (a b c : Point) (α : Circle) (p : Point) : Prop :=
  exists L, chord α b c L /\ opposite_sides a p L.

(** Def. III.11: "similar segments of circles are those which admit
    equal angles": the segment of α on ab, through e, and the segment of
    β on cd, through f, contain equal angles a e b and c f d.
    The angle is taken at the given points e, f: that the angle in a
    segment does not depend on the point (III.21) is a theorem, so it is
    not built into the definition (HANDOFF §4.1a). *)
Definition similar_segments (α : Circle) (a b e : Point)
    (β : Circle) (c d f : Point) : Prop :=
  on_circle a α /\ on_circle b α /\ on_circle e α /\
  a <> b /\ e <> a /\ e <> b /\
  on_circle c β /\ on_circle d β /\ on_circle f β /\
  c <> d /\ f <> c /\ f <> d /\
  angle a e b = angle c f d.

End ArcDefs.

Section ArcDefs2.
Context `{ESignature} `{!EArcSig}.

(** Semicircle (Def. I.18, with the diameter of Def. I.17): [s] is a
    semicircle of α if it is the circumference cut off by a diameter,
    i.e. by a chord through the centre.  A relation, not a function: that all semicircles
    of α are equal (circumference = 2 · semicircle) is to be proved, not
    assumed (ARCS.md §6.4 lemma 1). *)
Definition semicircle (α : Circle) (s : Arc) : Prop :=
  exists o b c p L, is_centre o α /\ chord α b c L /\ on_line o L /\
    ~ on_line p L /\ s = arc α b c p.

End ArcDefs2.
