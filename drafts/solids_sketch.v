(** * solids_sketch.v: draft of the space layer for Books XI-XIII

    DRAFT, not part of the build (not in _CoqProject).  See docs/SOLIDS.md.
    Compile with:  coqc -Q src SystemE drafts/solids_sketch.v

    Design (SOLIDS.md §4, "option C: one space signature, planes as
    derived SystemE instances"):
    - Space has its own sorts [SPoint], [SLine], [Plane], [SCircle] and the
      magnitude types [Seg], [Ang], [Ar], plus a new kind [Vol].
    - E's relations (between, same side of a line, on/inside a circle, ...)
      and E's functions (length, angle, area) are declared ONCE, on space
      points.  Each relation is plane-independent: "c is between a and b",
      "a and b are on the same side of L" mean the same in every plane that
      contains the points.
    - For every plane P, [plane_sig P : ESignature] is a *definition*: its
      points/lines/circles are the space ones lying in P, and its Segment,
      Angle, Area types are literally [Seg], [Ang], [Ar].  So every Book
      I-VI theorem, proved once under [Context `{SystemE}], applies inside
      every plane, and magnitudes from different planes have the same type
      by conversion (no casts).
    - Axioms: E's construction/diagrammatic/metric/transfer rules hold in
      every plane (4 fields), plus a short list of space rules.  E's
      superposition is NOT assumed per plane: it is proved below from the
      space superposition rule (copy a triangle into any plane), which is
      also what Euclid needs for I.4/I.8/I.23 across planes (XI.4, XI.20). *)

From Coq Require Import List Classical_Prop.
From SystemE Require Import SystemE_Core MagnitudeTactic.
Local Open Scope mag_scope.

(* ================================================================== *)
(** * 1. Space signature *)

Class SSig := {
  SPoint : Type;  SLine : Type;  Plane : Type;  SCircle : Type;

  Seg : Type;  Ang : Type;  Ar : Type;  Vol : Type;
  seg_mag :: Magnitude Seg;  ang_mag :: Magnitude Ang;
  ar_mag :: Magnitude Ar;    vol_mag :: Magnitude Vol;

  (** incidence *)
  s_on_line : SPoint -> SLine -> Prop;
  on_plane : SPoint -> Plane -> Prop;
  (** every circle lies in one plane (its plane is part of the data) *)
  cplane : SCircle -> Plane;

  (** E's relations, on space points *)
  s_between : SPoint -> SPoint -> SPoint -> Prop;
  (** same side of a line, within the plane they span (false if a, b, L
      are not coplanar: rule [s_same_side_coplanar]) *)
  s_same_side : SPoint -> SPoint -> SLine -> Prop;
  s_on_circle : SPoint -> SCircle -> Prop;
  s_inside_circle : SPoint -> SCircle -> Prop;
  s_is_centre : SPoint -> SCircle -> Prop;
  s_intersects_line : SLine -> SLine -> Prop;
  s_intersects_circle : SLine -> SCircle -> Prop;
  s_circles_intersect : SCircle -> SCircle -> Prop;

  (** magnitudes, global *)
  s_length : SPoint -> SPoint -> Seg;
  s_angle : SPoint -> SPoint -> SPoint -> Ang;
  s_area : SPoint -> SPoint -> SPoint -> Ar;
  s_right : Ang;
  (** new: volume of the tetrahedron (pyramid) abcd; cf. E's area abc *)
  vol : SPoint -> SPoint -> SPoint -> SPoint -> Vol
}.

Section SDefs.
Context `{SSig}.

(** Hilbert I.5 shape: L lies in P. *)
Definition line_in (L : SLine) (P : Plane) : Prop :=
  forall x, s_on_line x L -> on_plane x P.

Definition collinear (a b c : SPoint) : Prop :=
  exists L, s_on_line a L /\ s_on_line b L /\ s_on_line c L.

Definition coplanar (a b c d : SPoint) : Prop :=
  exists P, on_plane a P /\ on_plane b P /\ on_plane c P /\ on_plane d P.

(** Def I.23 read in space (trap T23): parallel = coplanar and not meeting. *)
Definition s_parallel (L M : SLine) : Prop :=
  L <> M /\ (exists P, line_in L P /\ line_in M P) /\
  ~ (exists x, s_on_line x L /\ s_on_line x M).

(** Def XI.3: L is at right angles to P at a. *)
Definition perp_plane (L : SLine) (P : Plane) (a : SPoint) : Prop :=
  s_on_line a L /\ on_plane a P /\ ~ line_in L P /\
  forall b c, s_on_line b L -> b <> a -> on_plane c P -> c <> a ->
    s_angle b a c = s_right.

(** Def XI.8: parallel planes do not meet. *)
Definition par_planes (P Q : Plane) : Prop :=
  P <> Q /\ ~ (exists x, on_plane x P /\ on_plane x Q).

(** Sides of a plane (Hilbert's Theorem 7), as a definition. *)
Definition plane_opp (a b : SPoint) (P : Plane) : Prop :=
  ~ on_plane a P /\ ~ on_plane b P /\
  exists x, on_plane x P /\ s_between a x b.
Definition plane_same (a b : SPoint) (P : Plane) : Prop :=
  ~ on_plane a P /\ ~ on_plane b P /\ ~ plane_opp a b P.

(** Sphere as a locus (trap T21): no new sort, no rotation. *)
Definition on_sphere (x c r : SPoint) : Prop := s_length c x = s_length c r.
Definition inside_sphere (x c r : SPoint) : Prop := s_length c x < s_length c r.

(* ------------------------------------------------------------------ *)
(** ** The plane signature of P (a definition, not an axiom) *)

Definition PPoint (P : Plane) := { x : SPoint | on_plane x P }.
Definition PLine (P : Plane) := { L : SLine | line_in L P }.
Definition PCircle (P : Plane) := { C : SCircle | cplane C = P }.

Definition plane_sig (P : Plane) : ESignature := {|
  Point := PPoint P;  Line := PLine P;  Circle := PCircle P;
  Segment := Seg;  Angle := Ang;  Area := Ar;
  segment_magnitude := seg_mag;  angle_magnitude := ang_mag;
  area_magnitude := ar_mag;
  on_line := fun a L => s_on_line (proj1_sig a) (proj1_sig L);
  same_side := fun a b L =>
    s_same_side (proj1_sig a) (proj1_sig b) (proj1_sig L);
  between := fun a b c =>
    s_between (proj1_sig a) (proj1_sig b) (proj1_sig c);
  on_circle := fun a C => s_on_circle (proj1_sig a) (proj1_sig C);
  inside_circle := fun a C => s_inside_circle (proj1_sig a) (proj1_sig C);
  is_centre := fun a C => s_is_centre (proj1_sig a) (proj1_sig C);
  intersects_line := fun L M =>
    s_intersects_line (proj1_sig L) (proj1_sig M);
  intersects_circle := fun L C =>
    s_intersects_circle (proj1_sig L) (proj1_sig C);
  circles_intersect := fun C D =>
    s_circles_intersect (proj1_sig C) (proj1_sig D);
  length := fun a b => s_length (proj1_sig a) (proj1_sig b);
  angle := fun a b c => s_angle (proj1_sig a) (proj1_sig b) (proj1_sig c);
  area := fun a b c => s_area (proj1_sig a) (proj1_sig b) (proj1_sig c);
  right_angle := s_right
|}.

End SDefs.

(* ================================================================== *)
(** * 2. Space axioms *)

Class Space `{SSig} := {

  (** ** P. E's rules (minus superposition) hold in every plane *)
  pl_constructions : forall P, @EConstructions (plane_sig P);
  pl_diagrammatic : forall P, @EDiagrammatic (plane_sig P);
  pl_metric : forall P, @EMetric (plane_sig P);
  pl_transfer : forall P, @ETransfer (plane_sig P);

  (** ** S. Space incidence (Hilbert I.3-I.7; Euclid XI.1-3) *)

  (** S1 (construction; Hilbert I.3, Euclid's XI.2 content):
      any three points lie in a plane (collinear or not: this is also what
      makes a first plane exist, and lets E's rules reach any triangle). *)
  plane_from_points : forall a b c,
    exists P, on_plane a P /\ on_plane b P /\ on_plane c P;

  (** S2 (diagrammatic; Hilbert I.4): ... and in only one. *)
  plane_unique : forall a b c P Q, ~ collinear a b c ->
    on_plane a P -> on_plane b P -> on_plane c P ->
    on_plane a Q -> on_plane b Q -> on_plane c Q -> P = Q;

  (** S3 (diagrammatic; Hilbert I.5, Euclid XI.1 as Joyce reads it):
      a line with two points in a plane lies in it. *)
  line_in_plane : forall a b L P, a <> b ->
    s_on_line a L -> s_on_line b L -> on_plane a P -> on_plane b P ->
    line_in L P;

  (** S4 (construction; lower dimension, Hilbert I.7 / Joyce XI.2 guide):
      every plane misses some point, which may avoid finitely many others. *)
  point_off_plane : forall P (ps : list SPoint),
    exists a, ~ on_plane a P /\ forall p, In p ps -> a <> p;

  (** S5 (construction; upper dimension, Hilbert I.6, Euclid XI.3):
      two planes with a common point have a common line through it. *)
  planes_meet_in_line : forall a P Q, P <> Q ->
    on_plane a P -> on_plane a Q ->
    exists L, s_on_line a L /\ line_in L P /\ line_in L Q;

  (** S6 (diagrammatic): every line lies in some plane; every circle in its
      own plane; same-side and circle relations are planar. *)
  line_in_some_plane : forall L, exists P, line_in L P;
  s_on_circle_plane : forall a C, s_on_circle a C -> on_plane a (cplane C);
  s_inside_circle_plane : forall a C,
    s_inside_circle a C -> on_plane a (cplane C);
  s_centre_plane : forall a C, s_is_centre a C -> on_plane a (cplane C);
  s_same_side_coplanar : forall a b L, s_same_side a b L ->
    exists P, on_plane a P /\ on_plane b P /\ line_in L P;
  (** a circle exists in any plane with any centre through any point:
      E's [circle_from_points] gives one in plane P already, since
      [Circle (plane_sig P)] is the circles with [cplane C = P]. *)

  (** S7 (construction; space Pasch, the "plane divides space" axiom
      Joyce suggests for XI.3): a segment joining opposite sides of a plane
      meets it.  (Hilbert proves this as Theorem 7; kept as an axiom here
      pending a proof from the per-plane rules: SOLIDS.md §6.) *)
  plane_separation : forall a b c P,
    ~ on_plane a P -> ~ on_plane b P -> ~ on_plane c P ->
    plane_opp a b P -> plane_opp a c P \/ plane_opp b c P;

  (** ** M. Metric rules across planes *)

  (** M1 (superposition in space; Hilbert IV.4 + IV.6 are cross-plane):
      a triangle abc anywhere can be copied into any plane Q, with a at d,
      b on the ray dg, and c on h's side of the line dg.  E's planar rule
      is the case Q = the plane of abc (proved below). *)
  s_superposition : forall a b c d g h L Q,
    a <> b -> b <> c -> c <> a -> ~ collinear a b c ->
    line_in L Q -> s_on_line d L -> s_on_line g L -> on_plane h Q ->
    ~ s_on_line h L ->
    exists b' c',
      on_plane b' Q /\ on_plane c' Q /\
      s_angle d b' c' = s_angle a b c /\
      s_length a b = s_length d b' /\ s_length b c = s_length b' c' /\
      s_length c a = s_length c' d /\
      s_on_line b' L /\ ~ s_between b' d g /\ s_same_side c' h L;

  (** M2 (metric 9 across planes): equal triangles have equal areas even
      when they lie in different planes. *)
  s_area_congruence : forall a b c a' b' c',
    s_length a b = s_length a' b' -> s_length b c = s_length b' c' ->
    s_length c a = s_length c' a' ->
    s_area a b c = s_area a' b' c';

  (** ** V. Volume of pyramids (cf. E's metric 6-9 and area transfer) *)

  (** V1 (metric) symmetry: generators of the permutations of abcd *)
  vol_symm_1 : forall a b c d, vol a b c d = vol b a c d;
  vol_symm_2 : forall a b c d, vol a b c d = vol b c d a;

  (** V2 (transfer) a flat pyramid has no volume, and conversely *)
  vol_degenerate_if : forall a b c d, coplanar a b c d -> vol a b c d = 0m;
  vol_degenerate_onlyif : forall a b c d, vol a b c d = 0m -> coplanar a b c d;

  (** V3 (transfer) cutting a pyramid through an edge point
      (cf. E's sum_areas): with a, b, c on L and d, e not coplanar with L,
      c is between a and b iff acde + cbde = abde. *)
  vol_sum_if : forall a b c d e L,
    s_on_line a L -> s_on_line b L -> s_on_line c L ->
    a <> b -> b <> c -> c <> a -> ~ coplanar a b d e ->
    s_between a c b -> vol a c d e + vol c b d e = vol a b d e;
  vol_sum_onlyif : forall a b c d e L,
    s_on_line a L -> s_on_line b L -> s_on_line c L ->
    a <> b -> b <> c -> c <> a -> ~ coplanar a b d e ->
    vol a c d e + vol c b d e = vol a b d e -> s_between a c b;

  (** V4 (metric; Def XI.10 for pyramids, mirror images included):
      pyramids with their six edges equal are equal. *)
  vol_congruence : forall a b c d a' b' c' d',
    s_length a b = s_length a' b' -> s_length a c = s_length a' c' ->
    s_length a d = s_length a' d' -> s_length b c = s_length b' c' ->
    s_length b d = s_length b' d' -> s_length c d = s_length c' d' ->
    vol a b c d = vol a' b' c' d'
}.

(* ================================================================== *)
(** * 3. Every plane is a model of System E *)

Section Planes.
Context `{Space}.

(** E's superposition in plane P, from the space rule. *)
Lemma plane_superposition (P : Plane) : @ESuperposition (plane_sig P).
Proof.
  constructor. cbn.
  intros [a Ha] [b Hb] [c Hc] [d Hd] [g Hg] [h Hh] [L HL]; cbn.
  intros Hab Hbc Hca Hncol HdL HgL HhL.
  assert (Hncol' : ~ collinear a b c).
  { intros [M [HaM [HbM HcM]]].
    assert (HMP : line_in M P).
    { apply (line_in_plane a b); auto.
      intro E; apply Hab; subst; f_equal; apply proof_irrelevance. }
    apply (Hncol (exist _ M HMP)); cbn; auto. }
  destruct (s_superposition a b c d g h L P) as
      [b' [c' [Hb' [Hc' [Hang [H1 [H2 [H3 [Hb'L [Hnb Hss]]]]]]]]]];
    try (intro E; subst; congruence); auto.
  - intro E; subst. apply Hab. f_equal. apply proof_irrelevance.
  - intro E; subst. apply Hbc. f_equal. apply proof_irrelevance.
  - intro E; subst. apply Hca. f_equal. apply proof_irrelevance.
  - exists (exist _ b' Hb'), (exist _ c' Hc'); cbn. repeat split; auto.
Qed.

#[local] Instance plane_E (P : Plane) : SystemE := {|
  e_signature := plane_sig P;
  e_constructions := pl_constructions P;
  e_diagrammatic := pl_diagrammatic P;
  e_metric := pl_metric P;
  e_transfer := pl_transfer P;
  e_superposition := plane_superposition P
|}.

(** Sanity 1: a theorem proved once for every model of E (here E's own
    derived lemma [between_length_sum] stand-in: metric 3) is available in
    every plane, and its magnitudes live in the shared type [Seg]. *)
Lemma seg_symm_any_plane (P : Plane) (a b : SPoint)
    (Ha : on_plane a P) (Hb : on_plane b P) :
  s_length a b = s_length b a.
Proof.
  exact (@segment_symmetric (plane_sig P) (pl_metric P)
           (exist _ a Ha) (exist _ b Hb)).
Qed.

(** Sanity 2: magnitudes from two different planes combine with no casts,
    and [mag_linear] handles them after [cbn] exposes [s_length]. *)
Lemma cross_plane_linear (P Q : Plane)
    (a b : PPoint P) (c d : PPoint Q) :
  @length (plane_sig P) a b < @length (plane_sig Q) c d ->
  @length (plane_sig Q) c d = @length (plane_sig P) b a ->
  False.
Proof.
  intros H1 H2. cbn in *.
  rewrite (seg_symm_any_plane P (proj1_sig b) (proj1_sig a)
             (proj2_sig b) (proj2_sig a)) in H2.
  mag_linear.
Qed.

(** Sanity 3 (Euclid XI.7, trivial under the coplanar reading of
    "parallel", as Joyce's guide observes it would be). *)
Lemma XI_7 (L M N : SLine) (e f : SPoint) :
  s_parallel L M -> s_on_line e L -> s_on_line f M -> e <> f ->
  s_on_line e N -> s_on_line f N ->
  exists P, line_in L P /\ line_in M P /\ line_in N P.
Proof.
  intros [_ [[P [HL HM]] _]] He Hf Hef HeN HfN.
  exists P; repeat split; auto.
  apply (line_in_plane e f); auto.
Qed.

(** Sanity 4: a central plane section of a sphere is a circle of that
    plane (XII.17's tacit step), from E's circle rules alone. *)
Lemma central_section (P : Plane) (c r x : SPoint) (C : SCircle)
    (Hc : on_plane c P) (Hx : on_plane x P) (HC : cplane C = P) :
  s_is_centre c C -> (exists y, on_plane y P /\ s_on_circle y C /\
                       s_length c y = s_length c r) ->
  (on_sphere x c r <-> s_on_circle x C).
Proof.
  intros Hcen [y [Hy [HyC Hyr]]]. unfold on_sphere.
  pose (T := pl_transfer P).
  pose (C' := exist (fun C => cplane C = P) C HC : PCircle P).
  split; intro Hx'.
  - pose proof (@point_on_circle_if (plane_sig P) T
        (exist _ c Hc) (exist _ y Hy) (exist _ x Hx) C') as K; cbn in K.
    apply K; auto. congruence.
  - pose proof (@point_on_circle_onlyif (plane_sig P) T
        (exist _ c Hc) (exist _ y Hy) (exist _ x Hx) C') as K; cbn in K.
    rewrite K; auto.
Qed.

End Planes.

(** Assumption audit for the sketch: only the class context and [classic]
    (via Classical_Prop.proof_irrelevance, used for equality of subtype
    points; SOLIDS.md §4.6 discusses boolean incidence to avoid it). *)
Print Assumptions plane_superposition.
Print Assumptions central_section.
