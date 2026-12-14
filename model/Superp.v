(** * Superp.v: the superposition rule (ESuperposition) in the analytic model

    Part of the analytic model (see model/README.md).  The copied triangle
    is built explicitly: with w a direction of L pointing from d towards g
    (any direction of L if g = d), W = |w|, and the triangle a b c read in
    the frame (a; (b - a)/|ab|, its normal), i.e.
      x = <b - a, c - a> / |ab|,   y = |cr a b c| / |ab|,
    we put
      b' = d + |ab| w / W,
      c' = d + (x w + s y w^perp) / W,   s = +-1 chosen so c' is on h's side.
    This is a rotation (s = 1) or a reflection (s = -1) followed by a
    translation; the three side lengths are preserved, and the angle at b'
    follows by SSS ([angle_sss]: the model's angle is a function of the
    three squared side lengths). *)

From Coq Require Import List Classical Reals Lra Lia Psatz.
From SystemE Require Import SystemE_Core.
From SystemEModel Require Import Geom Diag Constr R2 Angle Transfer.
Open Scope R_scope.

(** the angle is determined by the three sides *)
Lemma angle_sss : forall a b c a' b' c', a <> b -> c <> b -> a' <> b' -> c' <> b' ->
  sq a b = sq a' b' -> sq c b = sq c' b' -> sq a c = sq a' c' ->
  angle_r a b c = angle_r a' b' c'.
Proof.
  intros a b c a' b' c' H1 H2 H3 H4 E1 E2 E3. unfold angle_r.
  destruct (pt_dec a b); [contradiction|]. destruct (pt_dec c b); [contradiction|].
  destruct (pt_dec a' b'); [contradiction|]. destruct (pt_dec c' b'); [contradiction|].
  assert (D : forall p q r, dot3 p q r = (sq p q + sq r q - sq p r) / 2)
    by (intros; unfold dot3, sq; field).
  rewrite !D. unfold dist. rewrite (sq_sym b a), (sq_sym b c), (sq_sym b' a'), (sq_sym b' c').
  rewrite E1, E2, E3. reflexivity.
Qed.

Lemma abs_sq : forall x, Rabs x * Rabs x = x * x.
Proof. intro x; destruct (Rle_dec 0 x); [rewrite Rabs_right | rewrite Rabs_left]; lra || ring. Qed.

(** placing a point at frame coordinates (x, s y) *)
Lemma tri_place : forall dx dy wx wy W lab x y s,
  W * W = wx * wx + wy * wy -> 0 < W -> s * s = 1 ->
  sq (dx + lab * wx / W, dy + lab * wy / W) (dx, dy) = lab * lab /\
  sq (dx + (x * wx - s * y * wy) / W, dy + (x * wy + s * y * wx) / W) (dx, dy)
    = x * x + y * y /\
  sq (dx + lab * wx / W, dy + lab * wy / W)
     (dx + (x * wx - s * y * wy) / W, dy + (x * wy + s * y * wx) / W)
    = (lab - x) * (lab - x) + y * y.
Proof.
  intros dx dy wx wy W lab x y s HW HW0 Hs. unfold sq, px, py; simpl.
  split; [|split].
  - replace ((dx + lab * wx / W - dx) * (dx + lab * wx / W - dx) +
             (dy + lab * wy / W - dy) * (dy + lab * wy / W - dy))
      with (lab * lab * (wx * wx + wy * wy) / (W * W)) by (field; lra).
    rewrite <- HW; field; lra.
  - replace ((dx + (x * wx - s * y * wy) / W - dx) * (dx + (x * wx - s * y * wy) / W - dx) +
             (dy + (x * wy + s * y * wx) / W - dy) * (dy + (x * wy + s * y * wx) / W - dy))
      with ((x * x + (s * s) * (y * y)) * (wx * wx + wy * wy) / (W * W)) by (field; lra).
    rewrite Hs, <- HW; field; lra.
  - match goal with |- ?l = _ =>
      replace l with (((lab - x) * (lab - x) + (s * s) * (y * y)) * (wx * wx + wy * wy) / (W * W))
        by (field; lra) end.
    rewrite Hs, <- HW; field; lra.
Qed.

(** a direction of L pointing from d towards g *)
Lemma dir_towards : forall d g L, onl d L -> onl g L ->
  exists w tg, vnz w /\ la L * px w + lb L * py w = 0 /\ 0 <= tg /\ g = lp d w tg.
Proof.
  intros d g L Hd Hg. destruct (pt_dec g d) as [E|N].
  - exists (ldir L), 0. repeat split.
    + apply ldir_nz.
    + unfold ldir, px, py; simpl; ring.
    + lra.
    + rewrite lp_0; auto.
  - exists (vsub g d), 1. repeat split.
    + apply vsub_nz; auto.
    + unfold onl, lf in *. unfold vsub, px, py in *; simpl. lra.
    + lra.
    + symmetry; apply lp_1.
Qed.

Lemma s_superposition : forall a b c d g h L,
  a <> b -> b <> c -> c <> a ->
  (forall M, onl a M -> onl b M -> ~ onl c M) ->
  onl d L -> onl g L -> ~ onl h L ->
  exists b' c',
    @angle R2_sig d b' c' = angle a b c /\
    @length R2_sig a b = length d b' /\ @length R2_sig b c = length b' c' /\
    @length R2_sig c a = length c' d /\
    onl b' L /\ ~ betw b' d g /\ ssd c' h L.
Proof.
  intros a b c d g h L Hab Hbc Hca Hnc Hd Hg Hh.
  destruct (dir_towards d g L Hd Hg) as [w [tg [Hw [Hwl [Htg Eg]]]]].
  set (W := nv w). assert (HW0 : 0 < W) by (apply nv_pos; auto).
  assert (HW : W * W = px w * px w + py w * py w) by (unfold W; rewrite nv_sq; reflexivity).
  set (lab := dist a b).
  assert (Hlab : 0 < lab).
  { unfold lab, dist. apply sqrt_lt_R0, sq_pos; auto. }
  assert (Hlab2 : lab * lab = sq a b) by (apply dist_sq).
  (* the triangle in its own frame *)
  assert (Hcr : cr a b c <> 0).
  { destruct (line_thru_on a b Hab) as [La Lb]. intro Z.
    apply (Hnc (line_thru a b) La Lb). apply (onl_cross a b _ c La Lb Hab); auto. }
  set (X := dotv (vsub b a) (vsub c a)).
  set (x := X / lab). set (y := Rabs (cr a b c) / lab).
  assert (Hy : 0 < y) by (apply Rdiv_lt_0_compat; auto; apply Rabs_pos_lt; auto).
  assert (Hxy : x * x + y * y = sq c a).
  { unfold x, y. rewrite <- (Rmult_1_r (sq c a)).
    replace (X / lab * (X / lab) + Rabs (cr a b c) / lab * (Rabs (cr a b c) / lab))
      with ((X * X + Rabs (cr a b c) * Rabs (cr a b c)) / (lab * lab)) by (field; lra).
    rewrite abs_sq, cr_crv. unfold X. rewrite lagrange, Hlab2.
    replace (nrm (vsub b a)) with (sq a b) by (unfold nrm, dotv, sq, vsub, px, py; simpl; ring).
    replace (nrm (vsub c a)) with (sq c a) by (unfold nrm, dotv, sq, vsub, px, py; simpl; ring).
    assert (0 < sq a b) by (apply sq_pos; auto). field; lra. }
  assert (Hbx : (lab - x) * (lab - x) + y * y = sq b c).
  { replace ((lab - x) * (lab - x) + y * y) with (lab * lab - 2 * (lab * x) + (x * x + y * y))
      by ring.
    rewrite Hxy, Hlab2. unfold x. replace (lab * (X / lab)) with X by (field; lra).
    unfold X, dotv, sq, vsub, px, py; simpl; ring. }
  (* orientation *)
  set (k := lb L * px w - la L * py w).
  assert (Hk : k <> 0).
  { intro Z. destruct (lab_nz L) as [Hl|Hl]; destruct Hw as [Hw|Hw]; unfold k in Z;
      apply Hw; apply (Rmult_eq_reg_l (la L * la L + lb L * lb L)); try nra;
      pose proof (sqr_pos_nz _ Hl); try nra. }
  assert (Hfh : lf L h <> 0) by exact Hh.
  set (s := if Rlt_dec 0 (k * lf L h) then 1 else -1).
  assert (Hs : s * s = 1) by (unfold s; destruct (Rlt_dec 0 (k * lf L h)); ring).
  assert (Hsk : 0 < s * k * lf L h).
  { unfold s; destruct (Rlt_dec 0 (k * lf L h)) as [P|P]; [lra|].
    assert (k * lf L h <> 0) by (apply Rmult_integral_contrapositive; auto). lra. }
  destruct d as [dx dy].
  set (b' := (dx + lab * px w / W, dy + lab * py w / W)).
  set (c' := (dx + (x * px w - s * y * py w) / W, dy + (x * py w + s * y * px w) / W)).
  destruct (tri_place dx dy (px w) (py w) W lab x y s HW HW0 Hs) as [E1 [E2 E3]].
  fold b' c' in E1, E2, E3.
  assert (Fdb : sq (dx, dy) b' = sq a b) by (rewrite sq_sym, E1; auto).
  assert (Fcb : sq c' b' = sq c b) by (rewrite sq_sym, E3, Hbx, sq_sym; auto).
  assert (Fdc : sq (dx, dy) c' = sq a c) by (rewrite sq_sym, E2, Hxy, sq_sym; auto).
  assert (Nb : (dx, dy) <> b').
  { intro Z. rewrite <- Z, sq_refl in Fdb. pose proof (sq_pos a b Hab). lra. }
  assert (Nc : c' <> b').
  { intro Z. rewrite Z, sq_refl in Fcb. pose proof (sq_pos c b (not_eq_sym Hbc)). lra. }
  assert (Eb' : b' = lp (dx, dy) w (lab / W))
    by (apply pt_eq; unfold b', lp, px, py; simpl; field; lra).
  exists b', c'. repeat split.
  - apply NN_eq. rewrite !val_ang. symmetry.
    apply angle_sss; [exact Hab | exact (not_eq_sym Hbc) | exact Nb | exact Nc
                     | symmetry; exact Fdb | symmetry; exact Fcb | symmetry; exact Fdc].
  - apply sq_len_eq. rewrite Fdb; reflexivity.
  - apply sq_len_eq. rewrite (sq_sym b' c'), Fcb, sq_sym; reflexivity.
  - apply sq_len_eq. rewrite (sq_sym c' (dx, dy)), Fdc, sq_sym; reflexivity.
  - rewrite Eb'. unfold onl. rewrite lf_lp. unfold onl in Hd. rewrite Hd, Hwl. ring.
  - intro B. rewrite Eb' in B.
    assert (Ed : (dx, dy) = lp (dx, dy) w 0) by (symmetry; apply lp_0).
    destruct (betw_inv_eq (dx, dy) w (lab / W) 0 tg _ _ _ Hw eq_refl Ed Eg B) as [[]|[]].
    + assert (0 < lab / W) by (apply Rdiv_lt_0_compat; auto). lra.
    + lra.
  - unfold ssd.
    assert (Ec : lf L c' = s * y * k / W).
    { unfold c', k, lf, px, py in *; simpl in *. unfold onl, lf, px, py in Hd; simpl in Hd.
      match goal with |- ?l = _ => replace l with
        ((la L * dx + lb L * dy + lc L) + (x * (la L * fst w + lb L * snd w)
          + s * y * (lb L * fst w - la L * snd w)) / W) by (field; lra) end.
      rewrite Hd, Hwl. field; lra. }
    rewrite Ec.
    replace (s * y * k / W * lf L h) with ((s * k * lf L h) * (y / W)) by (field; lra).
    apply Rmult_lt_0_compat; auto. apply Rdiv_lt_0_compat; auto.
Qed.

#[export] Instance R2_superposition : @ESuperposition R2_sig := {
  superposition := s_superposition
}.

Print Assumptions R2_superposition.
