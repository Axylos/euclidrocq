(** * R2.v: the analytic (Cartesian) model of System E, stage 1

    THE ONE PLACE WHERE REALS ARE ALLOWED.  This directory is never
    imported by src/ or by the Book files; it exists only to exhibit a
    model of the axioms of src/SystemE_Core.v, i.e. to show they are
    consistent relative to Coq + the axioms listed below.

    Model:
    - Point  := R * R.
    - Line   := NonVert m k (y = m x + k) | Vert k (x = k): a canonical
                representation, so Coq's [=] on lines is geometric equality.
    - Circle := centre (x, y) and log-radius l (radius exp l > 0):
                canonical again, no sig types.
    - Segment = Angle = Area := nonnegative reals {x | nnb x = true}
                (boolean side condition, so equality needs no proof
                irrelevance: UIP on bool is provable).
    - between a b c: a <> c and b = (1-s) a + s c with 0 < s < 1.
    - same_side a b L: f(a) f(b) > 0 for L's affine form f.
    - on/inside circle: squared distance to centre = / < radius^2.
    - intersects_line L M: L <> M and they share a point.
    - intersects_circle L C: some point of L is inside C (iff L crosses
      C transversally).
    - circles_intersect C D: (r - s)^2 < |cen C - cen D|^2 < (r + s)^2
      (iff they cross transversally, at two points).
    - length = Euclidean distance; area a b c = |det(b - a, c - a)| / 2;
      angle a b c = acos (<a-b, c-b> / (|a-b| |c-b|)), and 0 when the
      vertex b equals a or c; right_angle = PI / 2.

    Stage 1 instances; ETransfer is in Transfer.v, ESuperposition in
    Superp.v, the full SystemE instance in Consistency.v.
    Status of every field: model/README.md.

    Assumptions (Print Assumptions R2_constructions / R2_diagrammatic /
    R2_metric, see the end of this file): Coq's standard real-number
    axioms (ClassicalDedekindReals.sig_forall_dec, sig_not_dec,
    FunctionalExtensionality.functional_extensionality_dep) plus
    Classical_Prop.classic (excluded middle). *)

From Coq Require Import List Classical Reals Lra Lia Psatz.
From Coq Require Import Eqdep_dec.
From SystemE Require Import SystemE_Core.
From SystemEModel Require Import Geom Diag Constr.
Open Scope R_scope.

(** ** Nonnegative reals as a magnitude type *)

Definition nnb (x : R) : bool := if Rle_dec 0 x then true else false.

Lemma nnb_ok : forall x, 0 <= x -> nnb x = true.
Proof. intros x H; unfold nnb; destruct (Rle_dec 0 x); auto; contradiction. Qed.

Lemma nnb_le : forall x, nnb x = true -> 0 <= x.
Proof. intros x H; unfold nnb in H; destruct (Rle_dec 0 x); auto; discriminate. Qed.

Definition NN := { x : R | nnb x = true }.
Definition val (x : NN) : R := proj1_sig x.
Definition mkNN (x : R) (H : 0 <= x) : NN := exist _ x (nnb_ok x H).

Lemma val_nonneg : forall x, 0 <= val x.
Proof. intros [x H]; apply nnb_le; exact H. Qed.

Lemma NN_eq : forall x y : NN, val x = val y -> x = y.
Proof.
  intros [x Hx] [y Hy]; unfold val; simpl; intro E; subst y.
  f_equal; apply UIP_dec, Bool.bool_dec.
Qed.

Definition nn0 : NN := mkNN 0 (Rle_refl 0).
Definition nnadd (x y : NN) : NN :=
  mkNN (val x + val y) (Rplus_le_le_0_compat _ _ (val_nonneg x) (val_nonneg y)).
Definition nnlt (x y : NN) : Prop := val x < val y.

#[export, refine] Instance NN_magnitude : Magnitude NN := {
  mzero := nn0; madd := nnadd; mlt := nnlt }.
Proof.
  - intros; apply NN_eq; unfold nnadd, val; simpl; ring.
  - intros; apply NN_eq; unfold nnadd, val; simpl; ring.
  - intros; apply NN_eq; unfold nnadd, nn0, val; simpl; ring.
  - intros x; unfold nnlt; lra.
  - intros x y z; unfold nnlt; lra.
  - intros x y; unfold nnlt. destruct (Rtotal_order (val x) (val y)) as [|[E|]]; auto.
    right; left; apply NN_eq; auto.
  - intros x; unfold nnlt, nn0, val; simpl. pose proof (val_nonneg x); unfold val in *; lra.
  - intros x y z; unfold nnlt, nnadd, val; simpl; lra.
Defined.

(** ** Magnitude functions *)

Definition pt_dec (p q : Pt) : {p = q} + {p <> q}.
Proof.
  destruct (Req_EM_T (px p) (px q)); destruct (Req_EM_T (py p) (py q)).
  - left; apply pt_eq; auto.
  - right; intro E; subst; auto.
  - right; intro E; subst; auto.
  - right; intro E; subst; auto.
Defined.

Definition dot3 (a b c : Pt) : R :=
  (px a - px b) * (px c - px b) + (py a - py b) * (py c - py b).

Definition angle_r (a b c : Pt) : R :=
  if pt_dec a b then 0 else if pt_dec c b then 0
  else acos (dot3 a b c / (dist b a * dist b c)).

Lemma angle_r_nonneg : forall a b c, 0 <= angle_r a b c.
Proof.
  intros; unfold angle_r. destruct (pt_dec a b); [lra|]. destruct (pt_dec c b); [lra|].
  apply acos_bound.
Qed.

Lemma angle_r_le_pi : forall a b c, angle_r a b c <= PI.
Proof.
  intros; unfold angle_r. pose proof PI_RGT_0.
  destruct (pt_dec a b); [lra|]. destruct (pt_dec c b); [lra|]. apply acos_bound.
Qed.

Definition area_r (a b c : Pt) : R := Rabs (cr a b c) / 2.

Lemma area_r_nonneg : forall a b c, 0 <= area_r a b c.
Proof. intros; unfold area_r; pose proof (Rabs_pos (cr a b c)); lra. Qed.

Lemma half_pi_nonneg : 0 <= PI / 2.
Proof. pose proof PI_RGT_0; lra. Qed.

(** ** The signature *)

#[export] Instance R2_sig : ESignature := {
  Point := Pt;
  Line := Ln;
  Circle := Cir;
  Segment := NN;
  Angle := NN;
  Area := NN;
  segment_magnitude := NN_magnitude;
  angle_magnitude := NN_magnitude;
  area_magnitude := NN_magnitude;
  on_line := onl;
  same_side := ssd;
  between := betw;
  on_circle := onc;
  inside_circle := insc;
  is_centre := fun p C => p = cen C;
  intersects_line := lmeet;
  intersects_circle := lcmeet;
  circles_intersect := ccmeet;
  length := fun a b => mkNN (dist a b) (dist_nonneg a b);
  angle := fun a b c => mkNN (angle_r a b c) (angle_r_nonneg a b c);
  area := fun a b c => mkNN (area_r a b c) (area_r_nonneg a b c);
  right_angle := mkNN (PI / 2) half_pi_nonneg
}.

(** ** Construction rules: all 20 proved *)

#[export] Instance R2_constructions : @EConstructions R2_sig := {
  distinct_points := c_distinct_points;
  exists_distincts_points_on_line := c_exists_distincts_points_on_line;
  exists_point_between_points_not_on_line := c_exists_point_between_points_not_on_line;
  extend_point_not_on_line := c_extend_point_not_on_line;
  distinct_point_same_side := c_distinct_point_same_side;
  exists_distinct_point_opposite_side := c_exists_distinct_point_opposite_side;
  exists_distinct_point_on_circle := c_exists_distinct_point_on_circle;
  exists_distinct_point_inside_circle := c_exists_distinct_point_inside_circle;
  exists_distinct_point_outside_circle := c_exists_distinct_point_outside_circle;
  line_from_points := c_line_from_points;
  circle_from_points := c_circle_from_points;
  intersection_lines := c_intersection_lines;
  intersection_circle_line := c_intersection_circle_line;
  intersections_circle_line := c_intersections_circle_line;
  intersection_circle_line_between_points := c_intersection_circle_line_between_points;
  intersection_circle_line_extending_points := c_intersection_circle_line_extending_points;
  intersection_circles := c_intersection_circles;
  intersections_circles := c_intersections_circles;
  intersection_same_side := c_intersection_same_side;
  intersection_opposite_side := c_intersection_opposite_side
}.

(** ** Diagrammatic rules: all 30 proved *)

#[export] Instance R2_diagrammatic : @EDiagrammatic R2_sig := {
  two_points_determine_line := m_two_points_determine_line;
  centre_unique := m_centre_unique;
  center_inside_circle := m_center_inside_circle;
  inside_not_on_circle := m_inside_not_on_circle;
  between_symm := m_between_symm;
  between_same_line_out := m_between_same_line_out;
  between_same_line_in := m_between_same_line_in;
  between_trans_in := m_between_trans_in;
  between_trans_out := m_between_trans_out;
  between_points := m_between_points;
  same_side_rfl := m_same_side_rfl;
  same_side_symm := m_same_side_symm;
  same_side_not_on_line := m_same_side_not_on_line;
  same_side_trans := m_same_side_trans;
  same_side_pigeon_hole := m_same_side_pigeon_hole;
  pasch_1 := m_pasch_1;
  pasch_2 := m_pasch_2;
  pasch_4 := m_pasch_4;
  triple_incidence_1 := m_triple_incidence_1;
  triple_incidence_2 := m_triple_incidence_2;
  triple_incidence_3 := m_triple_incidence_3;
  circle_line_intersections := m_circle_line_intersections;
  circle_points_between := m_circle_points_between;
  circle_points_extend := m_circle_points_extend;
  circles_intersections_diff_side := m_circles_intersections_diff_side;
  intersection_lines_opposing := m_intersection_lines_opposing;
  intersection_circle_line_1 := m_intersection_circle_line_1;
  intersection_circle_line_2 := m_intersection_circle_line_2;
  intersection_circle_circle_1 := m_intersection_circle_circle_1;
  intersection_circle_circle_2 := m_intersection_circle_circle_2
}.

(** ** Metric rules *)

Section Metric.
Local Open Scope mag_scope.

Lemma len_val : forall a b, val (@length R2_sig a b) = dist a b.
Proof. reflexivity. Qed.

Lemma r_zero_segment_if : forall a b : Pt, @length R2_sig a b = 0m -> a = b.
Proof.
  intros a b E. apply (f_equal val) in E. simpl in E. unfold val in E; simpl in E.
  apply sq_zero. rewrite <- dist_sq. unfold dist in *. rewrite E; ring.
Qed.

Lemma r_zero_segment_onlyif : forall a b : Pt, a = b -> @length R2_sig a b = 0m.
Proof.
  intros a b ->. apply NN_eq. simpl; unfold val; simpl.
  unfold dist; rewrite sq_refl; apply sqrt_0.
Qed.

Lemma r_segment_symmetric : forall a b : Pt, @length R2_sig a b = length b a.
Proof. intros; apply NN_eq; simpl; unfold val; simpl; apply dist_sym. Qed.

Lemma dot3_sym : forall a b c, dot3 a b c = dot3 c b a.
Proof. intros; unfold dot3; ring. Qed.

Lemma r_angle_symm : forall a b c : Pt, a <> b -> a <> c -> @angle R2_sig a b c = angle c b a.
Proof.
  intros a b c _ _. apply NN_eq; simpl; unfold val; simpl. unfold angle_r.
  destruct (pt_dec a b); destruct (pt_dec c b); auto.
  rewrite dot3_sym, Rmult_comm; reflexivity.
Qed.

Lemma r_angle_range : forall a b c : Pt, @angle R2_sig a b c <= right_angle + right_angle.
Proof.
  intros a b c. pose proof (angle_r_le_pi a b c) as H.
  destruct (Rle_lt_or_eq_dec _ _ H) as [Hl|He].
  - left. unfold mlt; simpl; unfold nnlt, val; simpl. lra.
  - right. apply NN_eq; simpl; unfold val; simpl. rewrite He; field.
Qed.

Lemma r_degenerated_area : forall a b : Pt, @area R2_sig a a b = 0m.
Proof.
  intros; apply NN_eq; simpl; unfold val, area_r, cr; simpl.
  replace ((px a - px a) * (py b - py a) - (py a - py a) * (px b - px a)) with 0 by ring.
  rewrite Rabs_R0; field.
Qed.

Lemma r_area_symm_1 : forall a b c : Pt, @area R2_sig a b c = area c a b.
Proof.
  intros; apply NN_eq; simpl; unfold val, area_r; simpl.
  replace (cr c a b) with (cr a b c) by (unfold cr; ring). reflexivity.
Qed.

Lemma r_area_symm_2 : forall a b c : Pt, @area R2_sig a b c = area a c b.
Proof.
  intros; apply NN_eq; simpl; unfold val, area_r; simpl.
  replace (cr a c b) with (- cr a b c) by (unfold cr; ring). rewrite Rabs_Ropp; reflexivity.
Qed.

(** the area is determined by the three side lengths (Heron) *)
Lemma cr_sq_sides : forall a b c,
  cr a b c * cr a b c =
  sq a b * sq a c - ((sq a b + sq a c - sq b c) / 2) * ((sq a b + sq a c - sq b c) / 2).
Proof. intros; unfold cr, sq; field. Qed.

Lemma len_sq : forall a b a' b' : Pt, @length R2_sig a b = length a' b' -> sq a b = sq a' b'.
Proof.
  intros a b a' b' E. apply (f_equal val) in E; simpl in E; unfold val in E; simpl in E.
  rewrite <- !dist_sq, E; reflexivity.
Qed.

Lemma r_area_congruence : forall a b c a' b' c' : Pt,
  @length R2_sig a b = length a' b' -> length b c = length b' c' ->
  length c a = length c' a' ->
  angle a b c = angle a' b' c' -> angle b c a = angle b' c' a' ->
  angle c a b = angle c' a' b' ->
  area a b c = area a' b' c'.
Proof.
  intros a b c a' b' c' H1 H2 H3 _ _ _.
  apply len_sq in H1; apply len_sq in H2; apply len_sq in H3.
  rewrite sq_sym, (sq_sym c' a') in H3.
  apply NN_eq; simpl; unfold val, area_r; simpl.
  assert (E : cr a b c * cr a b c = cr a' b' c' * cr a' b' c')
    by (rewrite !cr_sq_sides, H1, H2, H3; reflexivity).
  rewrite <- (sqrt_Rsqr_abs (cr a b c)), <- (sqrt_Rsqr_abs (cr a' b' c')).
  unfold Rsqr; rewrite E; reflexivity.
Qed.

End Metric.

#[export] Instance R2_metric : @EMetric R2_sig := {
  zero_segment_if := r_zero_segment_if;
  zero_segment_onlyif := r_zero_segment_onlyif;
  segment_symmetric := r_segment_symmetric;
  angle_symm := r_angle_symm;
  angle_range := r_angle_range;
  degenerated_area := r_degenerated_area;
  area_symm_1 := r_area_symm_1;
  area_symm_2 := r_area_symm_2;
  area_congruence := r_area_congruence
}.

Print Assumptions R2_constructions.
Print Assumptions R2_diagrammatic.
Print Assumptions R2_metric.
