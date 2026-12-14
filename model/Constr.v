(** * Constr.v: the construction rules of System E, true in R^2

    Part of the analytic model (see model/README.md).  Each [c_...] lemma
    is the plane-geometry content of one field of [EConstructions]. *)

From Coq Require Import List Classical Reals Lra Lia Psatz.
From SystemEModel Require Import Geom Diag.
Open Scope R_scope.

(** the "[distinct from ...]" clause, as in SystemE_Core.avoids *)
Definition avd (a : Pt) (ps : list Pt) (Ls : list Ln) (Cs : list Cir) : Prop :=
  (forall p, In p ps -> a <> p) /\
  (forall L, In L Ls -> ~ onl a L) /\
  (forall C, In C Cs -> ~ onc a C).

Definition lni (L : Ln) (Ls : list Ln) := forall M, In M Ls -> L <> M.
Definition cni (C : Cir) (Cs : list Cir) := forall D, In D Cs -> C <> D.

Ltac betw_fin := first [ apply vsub_nz; auto | symmetry; apply lp_0 | reflexivity
                       | symmetry; apply lp_1 | lra ].

(** ** Choosing a point on a curve off finitely many obstacles *)

Lemma pick_curve : forall (f : R -> Pt) ps Ls Cs lo hi, lo < hi ->
  (forall p, In p ps -> avoidable (fun t => f t = p)) ->
  (forall L, In L Ls -> avoidable (fun t => onl (f t) L)) ->
  (forall C, In C Cs -> avoidable (fun t => onc (f t) C)) ->
  exists t, lo < t < hi /\ avd (f t) ps Ls Cs.
Proof.
  intros f ps Ls Cs lo hi H Hp HL HC.
  pose proof (avoid_list (fun p t => f t = p) ps Hp) as A1.
  pose proof (avoid_list (fun L t => onl (f t) L) Ls HL) as A2.
  pose proof (avoid_list (fun C t => onc (f t) C) Cs HC) as A3.
  destruct (avoid_pick _ lo hi (avoid_or _ _ A1 (avoid_or _ _ A2 A3)) H) as [t [Ht N]].
  exists t; split; auto. split; [|split].
  - intros p Hin E. apply N; left; exists p; auto.
  - intros L Hin E. apply N; right; left; exists L; auto.
  - intros C Hin E. apply N; right; right; exists C; auto.
Qed.

(** obstacles along a straight curve t |-> p + t v *)

Lemma avoid_pt_lp : forall b v q, vnz v -> avoidable (fun t => lp b v t = q).
Proof.
  intros b v q Hv.
  apply avoid_quad with (A := sq b q)
    (B := 2 * ((px b - px q) * px v + (py b - py q) * py v))
    (C := px v * px v + py v * py v).
  - right; right. pose proof (vnz_pos v Hv); lra.
  - intros t E. pose proof (sq_lp b v q t) as G. rewrite E, sq_refl in G. lra.
Qed.

Lemma avoid_line_lp : forall b v M, ~ (onl b M /\ onl (lp b v 1) M) ->
  avoidable (fun t => onl (lp b v t) M).
Proof.
  intros b v M H.
  apply avoid_quad with (A := lf M b) (B := la M * px v + lb M * py v) (C := 0).
  - destruct (Req_dec (lf M b) 0) as [E|E]; [|left; auto].
    right; left. intro E2. apply H. unfold onl; rewrite lf_lp, E, E2; split; ring.
  - intros t E. unfold onl in E; rewrite lf_lp in E. lra.
Qed.

Lemma avoid_cir_lp : forall b v C, vnz v -> avoidable (fun t => onc (lp b v t) C).
Proof.
  intros b v C Hv.
  apply avoid_quad with (A := sq b (cen C) - r2 C)
    (B := 2 * ((px b - px (cen C)) * px v + (py b - py (cen C)) * py v))
    (C := px v * px v + py v * py v).
  - right; right. pose proof (vnz_pos v Hv); lra.
  - intros t E. unfold onc in E. rewrite sq_lp in E. lra.
Qed.

(** points of a segment/ray [b, c] avoiding obstacles; lines in Ls are not L *)
Lemma pick_on_lp : forall L b c ps Ls Cs lo hi, lo < hi ->
  onl b L -> onl c L -> b <> c -> lni L Ls ->
  exists t, lo < t < hi /\ avd (lp b (vsub c b) t) ps Ls Cs.
Proof.
  intros L b c ps Ls Cs lo hi H Hb Hc Hbc HL.
  pose proof (vsub_nz b c Hbc) as Hv.
  apply pick_curve; auto.
  - intros; apply avoid_pt_lp; auto.
  - intros M HM. apply avoid_line_lp. rewrite lp_1. intros [H1 H2].
    apply (HL M HM). eapply two_points_line; eauto.
  - intros; apply avoid_cir_lp; auto.
Qed.

(** ** Points 2: a point on L *)

Lemma lbase_ne : forall L, lbase L <> lp (lbase L) (ldir L) 1.
Proof.
  intros L E. rewrite <- (lp_0 (lbase L) (ldir L)) in E at 1.
  apply lp_inj in E; [lra | apply ldir_nz].
Qed.

Lemma c_exists_distincts_points_on_line : forall L ps Ls Cs, lni L Ls ->
  exists a, onl a L /\ avd a ps Ls Cs.
Proof.
  intros L ps Ls Cs HL.
  set (b := lbase L). set (c := lp b (ldir L) 1).
  assert (Hb : onl b L) by apply onl_lbase.
  assert (Hc : onl c L) by (apply onl_ldir; auto).
  destruct (pick_on_lp L b c ps Ls Cs 0 1 ltac:(lra) Hb Hc (lbase_ne L) HL) as [t [_ Ha]].
  exists (lp b (vsub c b) t); split; auto. apply onl_lp2; auto.
Qed.

(** ** parallel lines avoiding a list *)

Lemma pick_lshift : forall L f Ls lo hi, f <> 0 -> lo < hi ->
  exists s, lo < s < hi /\ lni (lshift L (s * f)) Ls.
Proof.
  intros L f Ls lo hi Hf H.
  assert (A : avoidable (fun s => exists M, In M Ls /\ lshift L (s * f) = M)).
  { apply avoid_list. intros M _.
    apply avoid_quad with (A := lc M - lc L) (B := f) (C := 0).
    - right; left; auto.
    - intros s E. rewrite <- E, lc_lshift. ring. }
  destruct (avoid_pick _ lo hi A H) as [s [Hs N]].
  exists s; split; auto. intros M HM E. apply N; exists M; auto.
Qed.

(** ** Points 1 *)

Lemma c_distinct_points : forall ps Ls Cs, exists a, avd a ps Ls Cs.
Proof.
  intros ps Ls Cs.
  destruct (pick_lshift (Vert 0) 1 Ls 0 1 ltac:(lra) ltac:(lra)) as [s [_ Hs]].
  destruct (c_exists_distincts_points_on_line _ ps Ls Cs Hs) as [a [_ Ha]].
  exists a; auto.
Qed.

(** ** Points 5 and 6 *)

Lemma c_distinct_point_same_side : forall L b ps Ls Cs, ~ onl b L ->
  exists a, ssd a b L /\ avd a ps Ls Cs.
Proof.
  intros L b ps Ls Cs Hb.
  destruct (pick_lshift L (lf L b) Ls 1 2 ltac:(auto) ltac:(lra)) as [s [Hs HK]].
  destruct (c_exists_distincts_points_on_line _ ps Ls Cs HK) as [a [Ha Hav]].
  exists a; split; auto.
  unfold onl in Ha; rewrite lf_lshift in Ha. unfold ssd.
  replace (lf L a) with (s * lf L b) by lra.
  pose proof (sqr_pos_nz (lf L b) Hb).
  replace (s * lf L b * lf L b) with (s * (lf L b * lf L b)) by ring.
  apply Rmult_lt_0_compat; lra.
Qed.

Lemma c_exists_distinct_point_opposite_side : forall L b ps Ls Cs, ~ onl b L ->
  exists a, ~ onl a L /\ ~ ssd a b L /\ avd a ps Ls Cs.
Proof.
  intros L b ps Ls Cs Hb.
  destruct (pick_lshift L (lf L b) Ls (-2) (-1) ltac:(auto) ltac:(lra)) as [s [Hs HK]].
  destruct (c_exists_distincts_points_on_line _ ps Ls Cs HK) as [a [Ha Hav]].
  unfold onl in Ha; rewrite lf_lshift in Ha.
  pose proof (sqr_pos_nz (lf L b) Hb).
  exists a; split; [|split]; auto.
  - unfold onl; intro E. assert (s * lf L b = 0) by lra.
    apply Rmult_integral in H0; destruct H0; [lra|contradiction].
  - unfold ssd. replace (lf L a) with (s * lf L b) by lra.
    replace (s * lf L b * lf L b) with (s * (lf L b * lf L b)) by ring. nra.
Qed.

(** ** Points 3 and 4 *)

Lemma c_exists_point_between_points_not_on_line : forall L b c ps Ls Cs,
  onl b L -> onl c L -> b <> c -> lni L Ls ->
  exists a, onl a L /\ betw b a c /\ avd a ps Ls Cs.
Proof.
  intros L b c ps Ls Cs Hb Hc Hbc HL.
  destruct (pick_on_lp L b c ps Ls Cs 0 1 ltac:(lra) Hb Hc Hbc HL) as [t [Ht Ha]].
  exists (lp b (vsub c b) t); split; [apply onl_lp2; auto|]. split; auto.
  apply betw_param_eq with (p := b) (v := vsub c b) (t1 := 0) (t2 := t) (t3 := 1);
    betw_fin.
Qed.

Lemma c_extend_point_not_on_line : forall L b c ps Ls Cs,
  onl b L -> onl c L -> b <> c -> lni L Ls ->
  exists a, onl a L /\ betw b c a /\ avd a ps Ls Cs.
Proof.
  intros L b c ps Ls Cs Hb Hc Hbc HL.
  destruct (pick_on_lp L b c ps Ls Cs 1 2 ltac:(lra) Hb Hc Hbc HL) as [t [Ht Ha]].
  exists (lp b (vsub c b) t); split; [apply onl_lp2; auto|]. split; auto.
  apply betw_param_eq with (p := b) (v := vsub c b) (t1 := 0) (t2 := 1) (t3 := t);
    betw_fin.
Qed.

(** ** Lines and circles *)

Lemma c_line_from_points : forall a b, a <> b -> exists L, onl a L /\ onl b L.
Proof. intros a b H; exists (line_thru a b); apply line_thru_on; auto. Qed.

Lemma c_circle_from_points : forall a b, a <> b -> exists C, a = cen C /\ onc b C.
Proof.
  intros a b H; exists (cir_thru a b). destruct (cir_thru_ok a b H); split; auto.
Qed.

(** ** Intersections: line and line *)

Lemma c_intersection_lines : forall L M, lmeet L M -> exists a, onl a L /\ onl a M.
Proof. intros L M [_ H]; exact H. Qed.

(** ** Intersections: line and circle *)

Lemma lc_two : forall q v C, vnz v -> insc q C ->
  exists tp tm, tm < 0 < tp /\ onc (lp q v tp) C /\ onc (lp q v tm) C /\
    (r2 C < sq (lp q v 1) (cen C) -> tp < 1).
Proof.
  intros q v C Hv Hq. unfold insc, onc in *.
  pose proof (vnz_pos v Hv) as HV.
  set (V := px v * px v + py v * py v) in *.
  set (B := (px q - px (cen C)) * px v + (py q - py (cen C)) * py v).
  assert (HC0 : sq q (cen C) - r2 C < 0) by lra.
  destruct (quad_roots V B (sq q (cen C) - r2 C) HV HC0) as [R1 [R2 [R3 [R4 R5]]]].
  set (S := sqrt (B * B - V * (sq q (cen C) - r2 C))) in *.
  exists ((- B + S) / V), ((- B - S) / V). split; [lra|].
  pose proof (sq_lp q v (cen C)) as G. fold V in G. fold B in G.
  split; [rewrite G; lra|]. split; [rewrite G; lra|].
  intro H1. rewrite G in H1. apply R5. lra.
Qed.

Lemma c_intersections_circle_line : forall C L, lcmeet L C ->
  exists a b, onc a C /\ onl a L /\ onc b C /\ onl b L /\ a <> b.
Proof.
  intros C L [q [HqL HqC]].
  destruct (lc_two q (ldir L) C (ldir_nz L) HqC) as [tp [tm [Ht [H1 [H2 _]]]]].
  exists (lp q (ldir L) tp), (lp q (ldir L) tm).
  repeat split; auto using onl_ldir.
  intro E; apply lp_inj in E; [lra | apply ldir_nz].
Qed.

Lemma c_intersection_circle_line : forall C L, lcmeet L C ->
  exists a, onc a C /\ onl a L.
Proof.
  intros C L H. destruct (c_intersections_circle_line C L H) as [a [_ [? [? _]]]].
  exists a; auto.
Qed.

Lemma c_intersection_circle_line_between_points : forall C L b c,
  insc b C -> onl b L -> ~ insc c C -> ~ onc c C -> onl c L ->
  exists a, onc a C /\ onl a L /\ betw b a c.
Proof.
  intros C L b c Hb HbL Hc1 Hc2 HcL.
  assert (Hbc : b <> c) by (intro; subst; contradiction).
  pose proof (vsub_nz b c Hbc) as Hv.
  destruct (lc_two b (vsub c b) C Hv Hb) as [tp [tm [Ht [H1 [H2 H5]]]]].
  rewrite lp_1 in H5. unfold insc, onc in Hc1, Hc2.
  assert (tp < 1) by (apply H5; lra).
  exists (lp b (vsub c b) tp); split; auto. split; [apply onl_lp2; auto|].
  apply betw_param_eq with (p := b) (v := vsub c b) (t1 := 0) (t2 := tp) (t3 := 1);
    betw_fin.
Qed.

Lemma c_intersection_circle_line_extending_points : forall C L b c,
  insc b C -> onl b L -> c <> b -> onl c L ->
  exists a, onc a C /\ onl a L /\ betw a b c.
Proof.
  intros C L b c Hb HbL Hcb HcL.
  assert (Hbc : b <> c) by auto.
  pose proof (vsub_nz b c Hbc) as Hv.
  destruct (lc_two b (vsub c b) C Hv Hb) as [tp [tm [Ht [H1 [H2 _]]]]].
  exists (lp b (vsub c b) tm); split; auto. split; [apply onl_lp2; auto|].
  apply betw_param_eq with (p := b) (v := vsub c b) (t1 := tm) (t2 := 0) (t3 := 1);
    betw_fin.
Qed.

(** ** Intersections: circle and circle *)

Definition cc_ux (C D : Cir) := px (cen D) - px (cen C).
Definition cc_uy (C D : Cir) := py (cen D) - py (cen C).
Definition cc_dd (C D : Cir) := cc_ux C D * cc_ux C D + cc_uy C D * cc_uy C D.
Definition cc_k (C D : Cir) := (cc_dd C D + r2 C - r2 D) / (2 * cc_dd C D).
Definition cc_h (C D : Cir) := sqrt (r2 C / cc_dd C D - cc_k C D * cc_k C D).
Definition ccpt (C D : Cir) (sg : R) : Pt :=
  (px (cen C) + cc_k C D * cc_ux C D - sg * cc_h C D * cc_uy C D,
   py (cen C) + cc_k C D * cc_uy C D + sg * cc_h C D * cc_ux C D).

Lemma ccpt_x : forall C D sg,
  px (ccpt C D sg) = px (cen C) + cc_k C D * cc_ux C D - sg * cc_h C D * cc_uy C D.
Proof. reflexivity. Qed.
Lemma ccpt_y : forall C D sg,
  py (ccpt C D sg) = py (cen C) + cc_k C D * cc_uy C D + sg * cc_h C D * cc_ux C D.
Proof. reflexivity. Qed.

Lemma cc_points : forall C D sg, ccmeet C D -> sg * sg = 1 ->
  onc (ccpt C D sg) C /\ onc (ccpt C D sg) D /\
  (0 < sg -> 0 < cr (cen C) (cen D) (ccpt C D sg)) /\
  (sg < 0 -> cr (cen C) (cen D) (ccpt C D sg) < 0).
Proof.
  intros C D sg [H1 H2] Hsg.
  pose proof (rad_pos C); pose proof (rad_pos D).
  unfold onc, cr, sq. rewrite !ccpt_x, !ccpt_y.
  assert (Ex : px (cen D) = px (cen C) + cc_ux C D) by (unfold cc_ux; ring).
  assert (Ey : py (cen D) = py (cen C) + cc_uy C D) by (unfold cc_uy; ring).
  assert (Hdd : sq (cen C) (cen D) = cc_dd C D) by (unfold sq, cc_dd; rewrite Ex, Ey; ring).
  rewrite Hdd in H1, H2. rewrite Ex, Ey.
  assert (Hk : cc_k C D = (cc_dd C D + r2 C - r2 D) / (2 * cc_dd C D)) by reflexivity.
  assert (Hh0 : cc_h C D = sqrt (r2 C / cc_dd C D - cc_k C D * cc_k C D)) by reflexivity.
  assert (Hd0' : cc_dd C D = cc_ux C D * cc_ux C D + cc_uy C D * cc_uy C D) by reflexivity.
  set (ux := cc_ux C D) in *. set (uy := cc_uy C D) in *. set (dd := cc_dd C D) in *.
  set (k := cc_k C D) in *. set (h := cc_h C D) in *.
  unfold r2 in *.
  assert (Hd0 : 0 < dd).
  { pose proof (Rle_0_sqr (rad C - rad D)); unfold Rsqr in *; lra. }
  set (r1s := rad C * rad C) in *. set (r2s := rad D * rad D) in *.
  set (h2 := r1s / dd - k * k) in *.
  assert (Hh2 : 0 < h2).
  { assert (E : h2 * (4 * dd * dd) =
       ((rad C + rad D) * (rad C + rad D) - dd) * (dd - (rad C - rad D) * (rad C - rad D))).
    { unfold h2; rewrite Hk; unfold r1s, r2s; field; lra. }
    assert (0 < ((rad C + rad D) * (rad C + rad D) - dd) * (dd - (rad C - rad D) * (rad C - rad D)))
      by (apply Rmult_lt_0_compat; lra).
    assert (0 < 4 * dd * dd) by (apply Rmult_lt_0_compat; lra).
    destruct (Rlt_dec 0 h2) as [|Hn]; auto. exfalso. apply Rnot_lt_le in Hn.
    assert (h2 * (4 * dd * dd) <= 0 * (4 * dd * dd)) by (apply Rmult_le_compat_r; lra).
    lra. }
  assert (Hh : h * h = h2) by (rewrite Hh0; apply sqrt_sqrt; lra).
  assert (Hhp : 0 < h) by (rewrite Hh0; apply sqrt_lt_R0; auto).
  split; [|split; [|split]].
  - transitivity ((k * k + (sg * sg) * (h * h)) * dd); [rewrite Hd0'; ring|].
    rewrite Hsg, Hh. unfold h2. field. lra.
  - transitivity (((k - 1) * (k - 1) + (sg * sg) * (h * h)) * dd); [rewrite Hd0'; ring|].
    rewrite Hsg, Hh. unfold h2. rewrite Hk. unfold r1s, r2s. field. lra.
  - intro Hs.
    match goal with |- 0 < ?X => replace X with (sg * h * dd) by (rewrite Hd0'; ring) end.
    apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; auto.
  - intro Hs.
    match goal with |- ?X < 0 => replace X with (sg * (h * dd)) by (rewrite Hd0'; ring) end.
    apply Rmult_neg_pos; auto. apply Rmult_lt_0_compat; auto.
Qed.

Lemma ccmeet_ne : forall C D, ccmeet C D -> cen C <> cen D.
Proof.
  intros C D [H1 _] E. rewrite E, sq_refl in H1.
  pose proof (Rle_0_sqr (rad C - rad D)); unfold Rsqr in *; lra.
Qed.

Lemma c_intersections_circles : forall C D, ccmeet C D ->
  exists a b, onc a C /\ onc a D /\ onc b C /\ onc b D /\ a <> b.
Proof.
  intros C D H.
  destruct (cc_points C D 1 H ltac:(ring)) as [A1 [A2 [A3 _]]].
  destruct (cc_points C D (-1) H ltac:(ring)) as [B1 [B2 [_ B4]]].
  exists (ccpt C D 1), (ccpt C D (-1)). repeat split; auto.
  intro E. specialize (A3 ltac:(lra)). specialize (B4 ltac:(lra)). rewrite E in A3. lra.
Qed.

Lemma c_intersection_circles : forall C D, ccmeet C D -> exists a, onc a C /\ onc a D.
Proof.
  intros C D H. destruct (c_intersections_circles C D H) as [a [_ [? [? _]]]]. eauto.
Qed.

Lemma c_intersection_same_side : forall C D b c d L,
  ccmeet C D -> c = cen C -> d = cen D -> onl c L -> onl d L -> ~ onl b L ->
  exists a, onc a C /\ onc a D /\ ssd a b L.
Proof.
  intros C D b c d L H Ec Ed Hc Hd Hb.
  assert (Hcd : c <> d) by (subst; apply ccmeet_ne; auto).
  rewrite (onl_cross c d L) in Hb by auto.
  destruct (Rtotal_order (cr c d b) 0) as [Hn|[Hn|Hn]]; [|contradiction|].
  - destruct (cc_points C D (-1) H ltac:(ring)) as [B1 [B2 [_ B4]]].
    exists (ccpt C D (-1)). split; [|split]; auto.
    apply (ssd_cross c d L); auto. subst. specialize (B4 ltac:(lra)). nra.
  - destruct (cc_points C D 1 H ltac:(ring)) as [B1 [B2 [B3 _]]].
    exists (ccpt C D 1). split; [|split]; auto.
    apply (ssd_cross c d L); auto. subst. specialize (B3 ltac:(lra)). nra.
Qed.

Lemma c_intersection_opposite_side : forall C D b c d L,
  ccmeet C D -> c = cen C -> d = cen D -> onl c L -> onl d L -> ~ onl b L ->
  exists a, onc a C /\ onc a D /\ ~ ssd a b L /\ ~ onl a L.
Proof.
  intros C D b c d L H Ec Ed Hc Hd Hb.
  assert (Hcd : c <> d) by (subst; apply ccmeet_ne; auto).
  rewrite (onl_cross c d L) in Hb by auto.
  destruct (Rtotal_order (cr c d b) 0) as [Hn|[Hn|Hn]]; [|contradiction|].
  - destruct (cc_points C D 1 H ltac:(ring)) as [B1 [B2 [B3 _]]].
    exists (ccpt C D 1). split; [|split; [|split]]; auto.
    + rewrite (ssd_cross c d L) by auto. subst. specialize (B3 ltac:(lra)). nra.
    + rewrite (onl_cross c d L) by auto. subst. specialize (B3 ltac:(lra)). lra.
  - destruct (cc_points C D (-1) H ltac:(ring)) as [B1 [B2 [_ B4]]].
    exists (ccpt C D (-1)). split; [|split; [|split]]; auto.
    + rewrite (ssd_cross c d L) by auto. subst. specialize (B4 ltac:(lra)). nra.
    + rewrite (onl_cross c d L) by auto. subst. specialize (B4 ltac:(lra)). lra.
Qed.

(** ** Points 7, 8, 9: on, inside, outside a circle *)

Definition cpt (C : Cir) (t : R) : Pt :=
  (px (cen C) + rad C * ((1 - t * t) / (1 + t * t)),
   py (cen C) + rad C * (2 * t / (1 + t * t))).

Lemma one_t2_pos : forall t, 0 < 1 + t * t.
Proof. intro t; pose proof (Rle_0_sqr t); unfold Rsqr in *; lra. Qed.

Lemma onc_cpt : forall C t, onc (cpt C t) C.
Proof.
  intros C t; unfold onc, cpt, sq, r2, px, py; simpl.
  pose proof (one_t2_pos t). field. lra.
Qed.

Lemma avoid_pt_cpt : forall C q, avoidable (fun t => cpt C t = q).
Proof.
  intros C q. pose proof (rad_pos C) as Hr.
  destruct (classic (px q - px (cen C) + rad C = 0 /\ py q - py (cen C) = 0)) as [[E1 E2]|N].
  - apply avoid_empty. intros t E. subst q. unfold cpt, px, py in *; simpl in *.
    pose proof (one_t2_pos t).
    assert (rad C * (2 / (1 + t * t)) = 0).
    { rewrite <- E1. field. lra. }
    apply Rmult_integral in H0; destruct H0; [lra|].
    assert (2 / (1 + t * t) > 0) by (apply Rdiv_lt_0_compat; lra). lra.
  - apply avoid_quad with (A := - (py q - py (cen C))) (B := px q - px (cen C) + rad C) (C := 0).
    + destruct (Req_dec (px q - px (cen C) + rad C) 0); [left|right; left; auto].
      intro; apply N; split; lra.
    + intros t E. subst q. unfold cpt, px, py; simpl. pose proof (one_t2_pos t). field_simplify; [|lra].
      unfold Rdiv. replace (- (rad C * 2 * t) + ((rad C * 2 * t) - 0 * t * t)) with 0 by ring.
      ring.
Qed.

Lemma avoid_line_cpt : forall C M, avoidable (fun t => onl (cpt C t) M).
Proof.
  intros C M. pose proof (rad_pos C) as Hr.
  apply avoid_quad with (A := lf M (cen C) + rad C * la M) (B := 2 * rad C * lb M)
    (C := lf M (cen C) - rad C * la M).
  - destruct (lab_nz M) as [Ha|Hb].
    + destruct (Req_dec (lf M (cen C) + rad C * la M) 0); [right; right|left; auto].
      intro. assert (rad C * la M = 0) by lra. apply Rmult_integral in H1; destruct H1; lra.
    + right; left. intro E. apply Rmult_integral in E; destruct E as [E|E]; [|lra]. lra.
  - intros t E. unfold onl, lf, cpt, px, py in *; simpl in *. pose proof (one_t2_pos t).
    apply (Rmult_eq_reg_r (/ (1 + t * t))); [|apply Rinv_neq_0_compat; lra].
    rewrite Rmult_0_l. rewrite <- E. field. lra.
Qed.

Lemma avoid_cir_cpt : forall C D, C <> D -> avoidable (fun t => onc (cpt C t) D).
Proof.
  intros C D HCD. pose proof (rad_pos C) as Hr.
  set (ex := px (cen C) - px (cen D)). set (ey := py (cen C) - py (cen D)).
  set (K := ex * ex + ey * ey + r2 C - r2 D).
  apply avoid_quad with (A := K + 2 * rad C * ex) (B := 4 * rad C * ey) (C := K - 2 * rad C * ex).
  - destruct (classic (K + 2 * rad C * ex = 0 /\ 4 * rad C * ey = 0 /\ K - 2 * rad C * ex = 0))
      as [[E1 [E2 E3]]|N]; [|tauto].
    exfalso. apply HCD.
    assert (Hex : ex = 0) by (assert (rad C * ex = 0) by lra; apply Rmult_integral in H; destruct H; lra).
    assert (Hey : ey = 0) by (assert (rad C * ey = 0) by lra; apply Rmult_integral in H; destruct H; lra).
    apply cir_eq.
    + apply pt_eq; unfold ex, ey in *; lra.
    + unfold K in *. rewrite Hex, Hey in *. lra.
  - intros t E. pose proof (one_t2_pos t).
    assert (Id : K + 2 * rad C * ex + 4 * rad C * ey * t + (K - 2 * rad C * ex) * t * t
                 = (1 + t * t) * (sq (cpt C t) (cen D) - r2 D)).
    { unfold K, ex, ey, sq, cpt, r2, px, py; simpl. field. lra. }
    rewrite Id. unfold onc in E. rewrite E. ring.
Qed.

Lemma c_exists_distinct_point_on_circle : forall C ps Ls Cs, cni C Cs ->
  exists a, onc a C /\ avd a ps Ls Cs.
Proof.
  intros C ps Ls Cs HC.
  destruct (pick_curve (cpt C) ps Ls Cs 0 1 ltac:(lra)) as [t [_ Ht]].
  - intros; apply avoid_pt_cpt.
  - intros; apply avoid_line_cpt.
  - intros D HD; apply avoid_cir_cpt; auto.
  - exists (cpt C t); split; auto using onc_cpt.
Qed.

(** lines through a point, avoiding a list *)
Definition lthru (o : Pt) (s : R) : Ln := NonVert s (py o - s * px o).

Lemma onl_lthru : forall o s, onl o (lthru o s).
Proof. intros; unfold onl, lf, lthru; simpl; ring. Qed.

Lemma pick_lthru : forall o Ls, exists s, lni (lthru o s) Ls.
Proof.
  intros o Ls.
  assert (A : avoidable (fun s => exists M, In M Ls /\ lthru o s = M)).
  { apply avoid_list. intros M _.
    apply avoid_quad with (A := la M) (B := 1) (C := 0).
    - right; left; lra.
    - intros s E. rewrite <- E. unfold lthru; simpl; ring. }
  destruct (avoid_pick _ 0 1 A ltac:(lra)) as [s [_ N]].
  exists s. intros M HM E. apply N; exists M; auto.
Qed.

Lemma centre_ray : forall C Ls, exists K w,
  onl (cen C) K /\ onl w K /\ onc w C /\ cen C <> w /\ lni K Ls.
Proof.
  intros C Ls. destruct (pick_lthru (cen C) Ls) as [s Hs].
  set (K := lthru (cen C) s).
  assert (HoK : onl (cen C) K) by apply onl_lthru.
  assert (Hin : insc (cen C) C) by (apply m_center_inside_circle; auto).
  destruct (c_intersection_circle_line C K (m_intersection_circle_line_2 _ _ _ Hin HoK))
    as [w [Hw1 Hw2]].
  exists K, w; repeat split; auto.
  intro E; rewrite <- E in Hw1; exact (m_inside_not_on_circle _ _ Hin Hw1).
Qed.

Lemma c_exists_distinct_point_inside_circle : forall C ps Ls Cs,
  exists a, insc a C /\ avd a ps Ls Cs.
Proof.
  intros C ps Ls Cs.
  destruct (centre_ray C Ls) as [K [w [HoK [HwK [Hw [Hne HK]]]]]].
  destruct (c_exists_point_between_points_not_on_line K (cen C) w ps Ls Cs HoK HwK Hne HK)
    as [a [_ [Hb Ha]]].
  exists a; split; auto.
  apply (m_circle_points_between (cen C) w a C); auto.
  - rewrite notout_le, sq_refl; left; apply r2_pos.
  - rewrite notout_le; unfold onc in Hw; lra.
Qed.

Lemma c_exists_distinct_point_outside_circle : forall C ps Ls Cs,
  exists a, outc a C /\ avd a ps Ls Cs.
Proof.
  intros C ps Ls Cs.
  destruct (centre_ray C Ls) as [K [w [HoK [HwK [Hw [Hne HK]]]]]].
  destruct (c_extend_point_not_on_line K (cen C) w ps Ls Cs HoK HwK Hne HK)
    as [a [_ [Hb Ha]]].
  exists a; split; auto.
  apply (m_circle_points_extend (cen C) a w C); auto.
  - rewrite notout_le, sq_refl; left; apply r2_pos.
  - unfold insc, onc in *; lra.
Qed.
