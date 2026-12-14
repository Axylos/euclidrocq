(** * Transfer.v: the transfer rules (ETransfer) in the analytic model

    Part of the analytic model (see model/README.md).  Each lemma [t_*] is
    one field of [ETransfer] over the concrete model of R2.v.  Angles go
    through [Angle.v]: for a <> b, c <> b, [angle_r a b c] is the vector
    angle [vang (a - b) (c - b)]. *)

From Coq Require Import List Classical Reals Lra Lia Psatz.
From SystemE Require Import SystemE_Core.
From SystemEModel Require Import Geom Diag Constr R2 Angle.
Open Scope R_scope.

(** ** Bridges between the model's functions and the vector language *)

Lemma val_len : forall a b, val (@length R2_sig a b) = dist a b.
Proof. reflexivity. Qed.

Lemma val_ang : forall a b c, val (@angle R2_sig a b c) = angle_r a b c.
Proof. reflexivity. Qed.

Lemma val_area : forall a b c, val (@area R2_sig a b c) = area_r a b c.
Proof. reflexivity. Qed.

Lemma val_add : forall x y : NN, val (@madd NN NN_magnitude x y) = val x + val y.
Proof. reflexivity. Qed.

Lemma val_zero : val (@mzero NN NN_magnitude) = 0.
Proof. reflexivity. Qed.

Lemma val_right : val (@right_angle R2_sig) = PI / 2.
Proof. reflexivity. Qed.

Lemma mlt_val : forall x y : NN, @mlt NN NN_magnitude x y <-> val x < val y.
Proof. reflexivity. Qed.

Ltac to_val := apply NN_eq; repeat progress rewrite ?val_add, ?val_len, ?val_ang,
                 ?val_area, ?val_zero, ?val_right.
Ltac val_in H := apply (f_equal val) in H; repeat progress rewrite ?val_add, ?val_len,
                 ?val_ang, ?val_area, ?val_zero, ?val_right in H.

Lemma angle_r_vang : forall a b c, a <> b -> c <> b ->
  angle_r a b c = vang (vsub a b) (vsub c b).
Proof.
  intros a b c H1 H2. unfold angle_r.
  destruct (pt_dec a b); [contradiction|]. destruct (pt_dec c b); [contradiction|].
  unfold vang.
  replace (dot3 a b c) with (dotv (vsub a b) (vsub c b))
    by (unfold dot3, dotv, vsub, px, py; simpl; ring).
  replace (dist b a) with (nv (vsub a b))
    by (unfold dist, nv; f_equal; unfold sq, nrm, dotv, vsub, px, py; simpl; ring).
  replace (dist b c) with (nv (vsub c b))
    by (unfold dist, nv; f_equal; unfold sq, nrm, dotv, vsub, px, py; simpl; ring).
  reflexivity.
Qed.

Lemma cr_crv : forall a b p, cr a b p = crv (vsub b a) (vsub p a).
Proof. reflexivity. Qed.

Lemma crv_anti : forall p q, crv p q = - crv q p.
Proof. intros; unfold crv; ring. Qed.

Lemma ne_off : forall p a L, onl a L -> ~ onl p L -> p <> a.
Proof. intros p a L Ha Hp E; subst; contradiction. Qed.

Lemma betw_ne : forall a b c, betw a b c -> a <> b /\ b <> c /\ a <> c.
Proof.
  intros a b c [Hne [s [Hs E]]].
  assert (P : 0 < sq a c) by (apply sq_pos; auto).
  assert (E1 : sq (comb a c s) a = s * s * sq a c) by (unfold sq, comb, px, py; simpl; ring).
  assert (E2 : sq (comb a c s) c = (1 - s) * (1 - s) * sq a c)
    by (unfold sq, comb, px, py; simpl; ring).
  split; [|split; auto]; intro F; subst b.
  - rewrite <- F, sq_refl in E1. clear F E2.
    assert (0 < s * s * sq a c) by (apply Rmult_lt_0_compat; auto; nra). lra.
  - rewrite F, sq_refl in E2. clear F E1.
    assert (0 < (1 - s) * (1 - s) * sq a c) by (apply Rmult_lt_0_compat; auto; nra). lra.
Qed.

(** ** Segment and circle transfer *)

Lemma t_between_if : forall a b c, betw a b c ->
  madd (@length R2_sig a b) (length b c) = length a c.
Proof.
  intros a b c Hb. to_val.
  destruct Hb as [Hne [s [Hs E]]]. subst b.
  assert (E1 : dist a (comb a c s) = s * dist a c).
  { apply dist_eq_iff; [pose proof (dist_nonneg a c); nra|].
    replace (s * dist a c * (s * dist a c)) with (s * s * (dist a c * dist a c)) by ring.
    rewrite dist_sq. unfold sq, comb, px, py; simpl; ring. }
  assert (E2 : dist (comb a c s) c = (1 - s) * dist a c).
  { apply dist_eq_iff; [pose proof (dist_nonneg a c); nra|].
    replace ((1 - s) * dist a c * ((1 - s) * dist a c))
      with ((1 - s) * (1 - s) * (dist a c * dist a c)) by ring.
    rewrite dist_sq. unfold sq, comb, px, py; simpl; ring. }
  rewrite E1, E2; ring.
Qed.

Lemma len_sq_eq : forall a b c d, @length R2_sig a b = length c d -> sq a b = sq c d.
Proof. intros a b c d E; val_in E; rewrite <- !dist_sq, E; reflexivity. Qed.

Lemma len_lt_sq : forall a b c d,
  @mlt NN NN_magnitude (@length R2_sig a b) (length c d) <-> sq a b < sq c d.
Proof.
  intros a b c d; rewrite mlt_val, !val_len.
  pose proof (dist_nonneg a b); pose proof (dist_nonneg c d).
  pose proof (dist_sq a b); pose proof (dist_sq c d). split; intro; nra.
Qed.

Lemma sq_len_eq : forall a b c d, sq a b = sq c d -> @length R2_sig a b = length c d.
Proof. intros a b c d E; to_val; unfold dist; rewrite E; reflexivity. Qed.

Lemma t_equal_circles : forall a b c (C D : Cir),
  a = cen C -> a = cen D -> onc b C -> onc c D ->
  @length R2_sig a b = length a c -> C = D.
Proof.
  intros a b c C D HC HD Hb Hc E. apply len_sq_eq in E.
  unfold onc in *. apply cir_eq; [congruence|].
  rewrite <- Hb, <- Hc, <- HC, <- HD, (sq_sym b a), (sq_sym c a); auto.
Qed.

Lemma t_point_on_circle_if : forall a b c (C : Cir),
  a = cen C -> onc b C -> @length R2_sig a c = length a b -> onc c C.
Proof.
  intros a b c C HC Hb E. apply len_sq_eq in E. unfold onc in *.
  rewrite <- Hb, <- HC, (sq_sym c a), (sq_sym b a); auto.
Qed.

Lemma t_point_on_circle_onlyif : forall a b c (C : Cir),
  a = cen C -> onc b C -> onc c C -> @length R2_sig a c = length a b.
Proof.
  intros a b c C HC Hb Hc. apply sq_len_eq. unfold onc in *.
  rewrite (sq_sym a c), (sq_sym a b), HC, Hb, Hc; reflexivity.
Qed.

Lemma t_point_in_circle_if : forall a b c (C : Cir),
  a = cen C -> onc b C -> @mlt NN NN_magnitude (@length R2_sig a c) (length a b) ->
  insc c C.
Proof.
  intros a b c C HC Hb E. apply len_lt_sq in E. unfold onc, insc in *.
  rewrite <- Hb, <- HC, (sq_sym c a), (sq_sym b a); auto.
Qed.

Lemma t_point_in_circle_onlyif : forall a b c (C : Cir),
  a = cen C -> onc b C -> insc c C ->
  @mlt NN NN_magnitude (@length R2_sig a c) (length a b).
Proof.
  intros a b c C HC Hb Hc. apply len_lt_sq. unfold onc, insc in *.
  rewrite (sq_sym a c), (sq_sym a b), HC, Hb; auto.
Qed.

(** ** Area transfer *)

Lemma area_zero_iff : forall a b c, @area R2_sig a b c = mzero <-> cr a b c = 0.
Proof.
  intros a b c; split; intro E.
  - val_in E. simpl in E. unfold area_r in E.
    destruct (Req_dec (cr a b c) 0) as [|N]; auto.
    pose proof (Rabs_pos_lt _ N); lra.
  - to_val. simpl. unfold area_r. rewrite E, Rabs_R0; field.
Qed.

Lemma t_degenerated_area_if : forall a b c L,
  onl a L -> onl b L -> a <> b -> @area R2_sig a b c = mzero -> onl c L.
Proof.
  intros a b c L Ha Hb Hne E. apply area_zero_iff in E.
  apply (onl_cross a b L c Ha Hb Hne); auto.
Qed.

Lemma t_degenerated_area_onlyif : forall a b c L,
  onl a L -> onl b L -> a <> b -> onl c L -> @area R2_sig a b c = mzero.
Proof.
  intros a b c L Ha Hb Hne Hc. apply area_zero_iff.
  apply (onl_cross a b L c Ha Hb Hne); auto.
Qed.

(** with c = a + t (b - a): the three signed areas in terms of X = cr a b d *)
Lemma cr_split : forall a b d t, let c := lp a (vsub b a) t in
  cr a c d = t * cr a b d /\ cr d c b = (1 - t) * cr a b d /\ cr a d b = - cr a b d.
Proof. intros; unfold c, cr, lp, vsub, px, py; simpl; repeat split; ring. Qed.

Lemma area_sum_val : forall a b c d,
  val (@madd NN NN_magnitude (@area R2_sig a c d) (area d c b)) =
  Rabs (cr a c d) / 2 + Rabs (cr d c b) / 2.
Proof. reflexivity. Qed.

Lemma t_sum_areas_if : forall a b c d L,
  onl a L -> onl b L -> onl c L -> a <> b -> a <> c -> b <> c -> ~ onl d L ->
  betw a c b -> madd (@area R2_sig a c d) (area d c b) = area a d b.
Proof.
  intros a b c d L Ha Hb Hc H1 H2 H3 Hd [_ [s [Hs E]]].
  apply NN_eq. rewrite area_sum_val, val_area. unfold area_r.
  rewrite E, comb_lp. destruct (cr_split a b d s) as [E1 [E2 E3]].
  rewrite E1, E2, E3, Rabs_Ropp, !Rabs_mult.
  rewrite (Rabs_right s), (Rabs_right (1 - s)) by lra. field.
Qed.

Lemma t_sum_areas_onlyif : forall a b c d L,
  onl a L -> onl b L -> onl c L -> a <> b -> a <> c -> b <> c -> ~ onl d L ->
  madd (@area R2_sig a c d) (area d c b) = area a d b -> betw a c b.
Proof.
  intros a b c d L Ha Hb Hc H1 H2 H3 Hd E.
  apply (f_equal val) in E. rewrite area_sum_val, val_area in E. unfold area_r in E.
  destruct (onl_param2 L c a b Hc Ha Hb H1) as [t Et].
  assert (HX : cr a b d <> 0) by (intro Z; apply Hd; apply (onl_cross a b L d Ha Hb H1); auto).
  pose proof (Rabs_pos_lt _ HX).
  rewrite Et in E. destruct (cr_split a b d t) as [E1 [E2 E3]].
  rewrite E1, E2, E3, Rabs_Ropp, !Rabs_mult in E.
  assert (Ht : Rabs t + Rabs (1 - t) = 1).
  { apply (Rmult_eq_reg_r (Rabs (cr a b d))); [|lra]. lra. }
  assert (t <> 0) by (intro Z; subst t; apply H2; rewrite Et, lp_0; reflexivity).
  assert (t <> 1) by (intro Z; subst t; apply H3; rewrite Et, lp_1; reflexivity).
  assert (0 < t < 1).
  { destruct (Rle_dec 0 t); destruct (Rle_dec 0 (1 - t)).
    - lra.
    - rewrite Rabs_right, Rabs_left in Ht; lra.
    - rewrite Rabs_left, Rabs_right in Ht; lra.
    - lra. }
  split; auto. exists t; split; auto. rewrite comb_lp; auto.
Qed.

(** ** Angle transfer *)

Lemma vsub_neg : forall a b, vsub b a = vneg (vsub a b).
Proof. intros; apply pt_eq; unfold vsub, vneg, px, py; simpl; ring. Qed.

(** b and c on the same ray from a *)
Lemma same_ray : forall a b c L, onl a L -> onl b L -> onl c L -> a <> b -> c <> a ->
  ~ betw b a c -> exists k, 0 < k /\ vsub c a = scl k (vsub b a).
Proof.
  intros a b c L Ha Hb Hc Hab Hca Hn.
  destruct (onl_param2 L c a b Hc Ha Hb Hab) as [t Et].
  assert (Hv : vnz (vsub b a)) by (apply vsub_nz; auto).
  assert (t <> 0) by (intro Z; subst t; apply Hca; rewrite Et, lp_0; reflexivity).
  destruct (Rlt_le_dec 0 t) as [Ht|Ht].
  - exists t; split; auto. rewrite Et; apply pt_eq; unfold vsub, lp, scl, px, py; simpl; ring.
  - exfalso; apply Hn. apply (betw_param_eq a (vsub b a) 1 0 t); auto.
    + symmetry; apply lp_1.
    + symmetry; apply lp_0.
    + right; lra.
Qed.

Lemma t_degenerated_angle_if : forall a b c L,
  a <> b -> a <> c -> onl a L -> onl b L -> onl c L -> ~ betw b a c ->
  @angle R2_sig b a c = mzero.
Proof.
  intros a b c L Hab Hac Ha Hb Hc Hn.
  destruct (same_ray a b c L Ha Hb Hc Hab (not_eq_sym Hac) Hn) as [k [Hk E]].
  to_val. simpl. rewrite angle_r_vang by auto. rewrite E.
  assert (Hv : vnz (vsub b a)) by (apply vsub_nz; auto).
  rewrite vang_scl_r by auto. apply vang_zero; auto. split.
  - unfold crv; ring.
  - apply nrm_pos; auto.
Qed.

Lemma t_degenerated_angle_onlyif : forall a b c L,
  a <> b -> a <> c -> onl a L -> onl b L ->
  @angle R2_sig b a c = mzero -> onl c L /\ ~ betw b a c.
Proof.
  intros a b c L Hab Hac Ha Hb E. val_in E. simpl in E.
  rewrite angle_r_vang in E by auto.
  apply vang_zero in E; try (apply vsub_nz; auto). destruct E as [Ec Ed].
  split.
  - apply (onl_cross a b L c Ha Hb Hab). rewrite cr_crv; auto.
  - intros [Hbc [s [Hs Ea]]]. subst a.
    assert (Z : dotv (vsub b (comb b c s)) (vsub c (comb b c s)) = - (s * (1 - s)) * sq b c)
      by (unfold dotv, vsub, comb, sq, px, py; simpl; ring).
    rewrite Z in Ed. pose proof (sq_pos b c Hbc).
    assert (0 < s * (1 - s) * sq b c) by (apply Rmult_lt_0_compat; nra). lra.
Qed.

Lemma t_equal_angles : forall a b b' c c' L M,
  onl a L -> onl b L -> onl b' L -> onl a M -> onl c M -> onl c' M ->
  b <> a -> b' <> a -> c <> a -> c' <> a -> ~ betw b a b' -> ~ betw c a c' ->
  @angle R2_sig b a c = angle b' a c'.
Proof.
  intros a b b' c c' L M Ha Hb Hb' HaM Hc Hc' H1 H2 H3 H4 N1 N2.
  destruct (same_ray a b b' L Ha Hb Hb' (not_eq_sym H1) H2 N1) as [k [Hk Ek]].
  destruct (same_ray a c c' M HaM Hc Hc' (not_eq_sym H3) H4 N2) as [k' [Hk' Ek']].
  to_val. rewrite !angle_r_vang by auto. rewrite Ek, Ek'.
  assert (vnz (vsub b a)) by (apply vsub_nz; auto).
  assert (vnz (vsub c a)) by (apply vsub_nz; auto).
  rewrite vang_scl_l, vang_scl_r; auto; apply vnz_scl; auto; lra.
Qed.

(** the setting of the angle-sum rule, in vector form *)
Lemma sum_setting : forall a b c d L M,
  onl a L -> onl a M -> onl b L -> onl c M ->
  a <> b -> a <> c -> ~ onl d L -> ~ onl d M -> L <> M ->
  d <> a /\
  crv (vsub b a) (vsub d a) <> 0 /\ crv (vsub d a) (vsub c a) <> 0 /\
  crv (vsub b a) (vsub c a) <> 0 /\
  (ssd b d M <-> 0 < crv (vsub b a) (vsub c a) * crv (vsub d a) (vsub c a)) /\
  (ssd c d L <-> 0 < crv (vsub b a) (vsub c a) * crv (vsub b a) (vsub d a)).
Proof.
  intros a b c d L M HaL HaM Hb Hc Hab Hac HdL HdM HLM.
  assert (Hda : d <> a) by (apply (ne_off d a L); auto).
  assert (C1 : crv (vsub b a) (vsub d a) <> 0).
  { rewrite <- cr_crv. intro Z; apply HdL. apply (onl_cross a b L d); auto. }
  assert (C2 : crv (vsub d a) (vsub c a) <> 0).
  { rewrite crv_anti, <- cr_crv. intro Z; apply HdM. apply (onl_cross a c M d); auto; lra. }
  assert (C3 : crv (vsub b a) (vsub c a) <> 0).
  { rewrite <- cr_crv. intro Z. apply HLM.
    assert (onl c L) by (apply (onl_cross a b L c); auto).
    apply (two_points_line a c); auto. }
  repeat split; auto.
  - intro S. apply (ssd_cross a c M b d) in S; auto.
    rewrite !cr_crv in S. rewrite (crv_anti (vsub c a) (vsub b a)),
      (crv_anti (vsub c a) (vsub d a)) in S. lra.
  - intro S. apply (ssd_cross a c M b d); auto.
    rewrite !cr_crv. rewrite (crv_anti (vsub c a) (vsub b a)),
      (crv_anti (vsub c a) (vsub d a)). lra.
  - intro S. apply (ssd_cross a b L c d) in S; auto.
  - intro S. apply (ssd_cross a b L c d); auto.
Qed.

Lemma t_sum_angles_if : forall a b c d L M,
  onl a L -> onl a M -> onl b L -> onl c M ->
  a <> b -> a <> c -> ~ onl d L -> ~ onl d M -> L <> M ->
  @angle R2_sig b a c = madd (angle b a d) (angle d a c) ->
  ssd b d M /\ ssd c d L.
Proof.
  intros a b c d L M HaL HaM Hb Hc Hab Hac HdL HdM HLM E.
  destruct (sum_setting a b c d L M) as [Hda [C1 [C2 [C3 [S1 S2]]]]]; auto.
  val_in E. rewrite !angle_r_vang in E by auto.
  apply vang_add in E; try (apply vsub_nz; auto); auto.
  destruct E as [P1 P2]. rewrite S1, S2. split.
  - assert (0 < (crv (vsub b a) (vsub d a) * crv (vsub d a) (vsub c a)) *
               (crv (vsub b a) (vsub d a) * crv (vsub b a) (vsub c a)))
      by (apply Rmult_lt_0_compat; auto).
    assert (0 < crv (vsub b a) (vsub d a) * crv (vsub b a) (vsub d a)) by
      (apply sqr_pos_nz; auto).
    nra.
  - lra.
Qed.

Lemma t_sum_angles_onlyif : forall a b c d L M,
  onl a L -> onl a M -> onl b L -> onl c M ->
  a <> b -> a <> c -> ~ onl d L -> ~ onl d M -> L <> M ->
  ssd b d M -> ssd c d L ->
  @angle R2_sig b a c = madd (angle b a d) (angle d a c).
Proof.
  intros a b c d L M HaL HaM Hb Hc Hab Hac HdL HdM HLM H1 H2.
  destruct (sum_setting a b c d L M) as [Hda [C1 [C2 [C3 [S1 S2]]]]]; auto.
  apply S1 in H1; apply S2 in H2.
  to_val. rewrite !angle_r_vang by auto.
  apply vang_add; try (apply vsub_nz; auto); auto. split; [|lra].
  assert (0 < (crv (vsub b a) (vsub c a) * crv (vsub d a) (vsub c a)) *
              (crv (vsub b a) (vsub c a) * crv (vsub b a) (vsub d a)))
    by (apply Rmult_lt_0_compat; auto).
  assert (0 < crv (vsub b a) (vsub c a) * crv (vsub b a) (vsub c a)) by
    (apply sqr_pos_nz; auto).
  nra.
Qed.

(** the supplementary angles at a point c between a and b *)
Lemma supplementary : forall a b c d, betw a c b -> d <> c ->
  angle_r d c b = PI - angle_r a c d.
Proof.
  intros a b c d Hb Hd. destruct (betw_ne a c b Hb) as [Hac [Hcb Hab]].
  destruct Hb as [_ [s [Hs E]]].
  rewrite !angle_r_vang by auto.
  assert (Hp : vnz (vsub a c)) by (apply vsub_nz; auto).
  assert (Hr : vnz (vsub d c)) by (apply vsub_nz; auto).
  assert (Eq : vsub b c = scl ((1 - s) / s) (vneg (vsub a c))).
  { rewrite E; apply pt_eq; unfold vsub, scl, vneg, comb, px, py; simpl; field; lra. }
  rewrite Eq, vang_scl_r, vang_neg_r, vang_sym; auto.
  - apply Rdiv_lt_0_compat; lra.
  - apply vnz_neg; auto.
Qed.

Lemma t_perpendicular_if : forall a b c d L,
  onl a L -> onl b L -> betw a c b -> ~ onl d L ->
  @angle R2_sig a c d = angle d c b -> angle a c d = right_angle.
Proof.
  intros a b c d L Ha Hb Hc Hd E.
  assert (onl c L) by (apply (m_between_same_line_in a c b L); auto).
  assert (d <> c) by (apply (ne_off d c L); auto).
  val_in E. rewrite (supplementary a b c d) in E by auto.
  to_val. lra.
Qed.

Lemma t_perpendicular_onlyif : forall a b c d L,
  onl a L -> onl b L -> betw a c b -> ~ onl d L ->
  @angle R2_sig a c d = right_angle -> angle a c d = angle d c b.
Proof.
  intros a b c d L Ha Hb Hc Hd E.
  assert (onl c L) by (apply (m_between_same_line_in a c b L); auto).
  assert (d <> c) by (apply (ne_off d c L); auto).
  val_in E. to_val. rewrite (supplementary a b c d) by auto. lra.
Qed.

(** Euclid's parallel postulate *)
Lemma t_lines_intersect : forall a b c d L M N,
  onl a L -> onl b L -> onl b M -> onl c M -> onl c N -> onl d N -> b <> c ->
  ssd a d M ->
  @mlt NN NN_magnitude (madd (@angle R2_sig a b c) (angle b c d))
                       (madd right_angle right_angle) ->
  lmeet L N /\ (forall e, onl e L -> onl e N -> ssd e a M).
Proof.
  intros a b c d L M N Ha Hb HbM Hc HcN Hd Hbc Hs Hlt.
  assert (HaM : ~ onl a M) by (apply (m_same_side_not_on_line a d M); auto).
  assert (HdM : ~ onl d M)
    by (apply (m_same_side_not_on_line d a M); apply m_same_side_symm; auto).
  assert (Hab : a <> b) by (apply (ne_off a b M); auto).
  assert (Hdc : d <> c) by (apply (ne_off d c M); auto).
  set (u := vsub a b); set (v := vsub c b); set (w := vsub d c).
  assert (Hu : vnz u) by (apply vsub_nz; auto).
  assert (Hv : vnz v) by (apply vsub_nz; auto).
  assert (Hw : vnz w) by (apply vsub_nz; auto).
  (* the angle hypothesis: vang u v < vang v w *)
  assert (Hlt' : angle_r a b c + angle_r b c d < PI / 2 + PI / 2) by exact Hlt.
  clear Hlt; rename Hlt' into Hlt.
  rewrite (angle_r_vang a b c), (angle_r_vang b c d) in Hlt by auto.
  rewrite (vsub_neg c b) in Hlt. fold u v w in Hlt.
  rewrite vang_neg_l in Hlt.
  assert (Hang : vang u v < vang v w) by lra.
  (* the same-side hypothesis *)
  apply (ssd_cross b c M a d HbM Hc Hbc) in Hs.
  assert (Ed : cr b c d = crv v w)
    by (unfold cr, crv, v, w, vsub, px, py; simpl; ring).
  rewrite Ed, cr_crv in Hs. fold u v in Hs.
  pose proof (vang_lt u v w Hu Hv Hw Hs Hang) as Huw.
  assert (Cuw : crv u w <> 0) by (intro Z; rewrite Z in Huw; lra).
  set (t := crv v w / crv u w).
  assert (Ht : 0 < t).
  { unfold t. replace (crv v w / crv u w) with (crv u w * crv v w / (crv u w * crv u w))
      by (field; auto). apply Rdiv_lt_0_compat; auto. apply sqr_pos_nz; auto. }
  set (e := lp b u t).
  assert (HeL : onl e L) by (apply onl_lp2; auto).
  assert (HeN : onl e N).
  { apply (onl_cross c d N e HcN Hd (not_eq_sym Hdc)).
    unfold e, t, cr, lp, u, v, w, vsub, px, py in *; simpl in *.
    unfold crv in *; simpl in *. field; auto. }
  assert (HLN : L <> N).
  { intro Z; subst N. apply HaM.
    assert (L = M) by (apply (two_points_line b c); auto). subst; auto. }
  split; [split; auto; exists e; auto|].
  intros e' HL HN.
  assert (Ee : e' = e).
  { destruct (pt_dec e' e) as [|Hne]; auto. exfalso; apply HLN.
    apply (two_points_line e' e); auto. }
  subst e'. apply (ssd_cross b c M e a HbM Hc Hbc).
  assert (Ee : cr b c e = t * crv v u)
    by (unfold e, cr, crv, lp, u, v, vsub, px, py; simpl; ring).
  rewrite Ee, cr_crv. fold u v.
  assert (Hvu : crv v u <> 0) by (intro Z; rewrite Z in Hs; lra).
  pose proof (sqr_pos_nz _ Hvu). nra.
Qed.

(** ** The instance: all 18 transfer rules *)

#[export] Instance R2_transfer : @ETransfer R2_sig := {
  between_if := t_between_if;
  equal_circles := t_equal_circles;
  point_on_circle_if := t_point_on_circle_if;
  point_on_circle_onlyif := t_point_on_circle_onlyif;
  point_in_circle_if := t_point_in_circle_if;
  point_in_circle_onlyif := t_point_in_circle_onlyif;
  degenerated_angle_if := t_degenerated_angle_if;
  degenerated_angle_onlyif := t_degenerated_angle_onlyif;
  sum_angles_if := t_sum_angles_if;
  sum_angles_onlyif := t_sum_angles_onlyif;
  perpendicular_if := t_perpendicular_if;
  perpendicular_onlyif := t_perpendicular_onlyif;
  equal_angles := t_equal_angles;
  lines_intersect := t_lines_intersect;
  degenerated_area_if := t_degenerated_area_if;
  degenerated_area_onlyif := t_degenerated_area_onlyif;
  sum_areas_if := t_sum_areas_if;
  sum_areas_onlyif := t_sum_areas_onlyif
}.

Print Assumptions R2_transfer.
