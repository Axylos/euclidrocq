(** * Diag.v: the diagrammatic rules of System E, true in R^2

    Part of the analytic model (see model/README.md).  Each lemma is the
    plane-geometry content of one field of [EDiagrammatic], stated over the
    concrete relations of Geom.v. *)

From Coq Require Import List Classical Reals Lra Lia Psatz.
From SystemEModel Require Import Geom.
Open Scope R_scope.

(** relations not already in Geom.v *)
Definition outc (p : Pt) (C : Cir) := ~ insc p C /\ ~ onc p C.
Definition opp (a b : Pt) (L : Ln) := ~ onl a L /\ ~ onl b L /\ ~ ssd a b L.
Definition lmeet (L M : Ln) := L <> M /\ exists p, onl p L /\ onl p M.
Definition lcmeet (L : Ln) (C : Cir) := exists p, onl p L /\ insc p C.
Definition ccmeet (C D : Cir) :=
  (rad C - rad D) * (rad C - rad D) < sq (cen C) (cen D) /\
  sq (cen C) (cen D) < (rad C + rad D) * (rad C + rad D).

Lemma notout_le : forall p C, ~ outc p C <-> sq p (cen C) <= r2 C.
Proof.
  intros p C; unfold outc, insc, onc; split; intro H.
  - destruct (Rle_dec (sq p (cen C)) (r2 C)) as [|Hn]; auto.
    exfalso; apply H; split; lra.
  - intros [H1 H2]. destruct H; contradiction.
Qed.

Lemma outc_gt : forall p C, outc p C <-> r2 C < sq p (cen C).
Proof.
  intros p C; unfold outc, insc, onc; split.
  - intros [H1 H2]; lra.
  - intro; split; lra.
Qed.

(** ** small sign lemmas *)

Lemma prod_pos_sign : forall x y, 0 < x * y -> (0 < x /\ 0 < y) \/ (x < 0 /\ y < 0).
Proof.
  intros x y H.
  destruct (Rtotal_order x 0) as [Hx|[Hx|Hx]];
  destruct (Rtotal_order y 0) as [Hy|[Hy|Hy]]; subst; try lra; try nra.
Qed.

Lemma pos_l : forall x y, 0 < x * y -> 0 < y -> 0 < x.
Proof. intros x y H Hy; destruct (prod_pos_sign _ _ H) as [[]|[]]; lra. Qed.
Lemma pos_r : forall x y, 0 < x * y -> 0 < x -> 0 < y.
Proof. intros x y H Hx; destruct (prod_pos_sign _ _ H) as [[]|[]]; lra. Qed.
Lemma neg_l : forall x y, 0 < x * y -> y < 0 -> x < 0.
Proof. intros x y H Hy; destruct (prod_pos_sign _ _ H) as [[]|[]]; lra. Qed.
Lemma neg_l' : forall x y, 0 < x * y -> y < 0 -> x < 0.
Proof. exact neg_l. Qed.

Lemma sqr_pos_nz : forall x, x <> 0 -> 0 < x * x.
Proof. intros x H; destruct (Rtotal_order x 0) as [|[|]]; [nra|contradiction|nra]. Qed.

(** ** collinear points as parameters on a line *)

Lemma lp_comb : forall p v t1 t2 s,
  comb (lp p v t1) (lp p v t2) s = lp p v (t1 + s * (t2 - t1)).
Proof. intros; apply pt_eq; unfold comb, lp, px, py; simpl; ring. Qed.

Lemma lp_lp : forall p v t1 t2 w,
  lp (lp p v t1) (vsub (lp p v t2) (lp p v t1)) w = lp p v (t1 + w * (t2 - t1)).
Proof. intros; apply pt_eq; unfold lp, vsub, px, py; simpl; ring. Qed.

Lemma comb_inv : forall b d u, u <> 0 -> d = lp b (vsub (comb b d u) b) (1 / u).
Proof. intros; apply pt_eq; unfold lp, vsub, comb, px, py; simpl; field; auto. Qed.

Lemma betw_param_eq : forall p v t1 t2 t3 a b c, vnz v ->
  a = lp p v t1 -> b = lp p v t2 -> c = lp p v t3 ->
  (t1 < t2 < t3 \/ t3 < t2 < t1) -> betw a b c.
Proof. intros; subst; apply betw_param; auto. Qed.

Lemma betw_inv_eq : forall p v t1 t2 t3 a b c, vnz v ->
  a = lp p v t1 -> b = lp p v t2 -> c = lp p v t3 ->
  betw a b c -> (t1 < t2 < t3 \/ t3 < t2 < t1).
Proof. intros; subst; eapply betw_lp_inv; eauto. Qed.

(** a betweenness hypothesis, in parameter form *)
Lemma betw_lp : forall a b c, betw a b c ->
  exists s, 0 < s < 1 /\ vnz (vsub c a) /\
    a = lp a (vsub c a) 0 /\ b = lp a (vsub c a) s /\ c = lp a (vsub c a) 1.
Proof.
  intros a b c [Hne [s [Hs E]]]. exists s; split; [exact Hs|].
  split; [apply vsub_nz; auto|].
  split; [symmetry; apply lp_0|].
  split; [rewrite E; apply comb_lp|].
  symmetry; apply lp_1.
Qed.

Lemma onl_param2 : forall L a b c, onl a L -> onl b L -> onl c L -> b <> c ->
  exists t, a = lp b (vsub c b) t.
Proof.
  intros L a b c Ha Hb Hc Hne.
  destruct (onl_param L a Ha) as [ta ->].
  destruct (onl_param L b Hb) as [tb ->].
  destruct (onl_param L c Hc) as [tc ->].
  assert (tb <> tc) by (intro; subst; auto).
  exists ((ta - tb) / (tc - tb)). rewrite lp_lp. f_equal. field. lra.
Qed.

(** ** Generalities *)

Lemma m_two_points_determine_line : forall a b L M, a <> b -> onl a L -> onl b L ->
  onl a M -> onl b M -> L = M.
Proof. exact two_points_line. Qed.

Lemma m_centre_unique : forall a b C, a = cen C -> b = cen C -> a = b.
Proof. intros; subst; auto. Qed.

Lemma m_center_inside_circle : forall a C, a = cen C -> insc a C.
Proof. intros; subst; unfold insc; rewrite sq_refl; apply r2_pos. Qed.

Lemma m_inside_not_on_circle : forall a C, insc a C -> ~ onc a C.
Proof. unfold insc, onc; intros; lra. Qed.

(** ** Betweenness *)

Lemma m_between_symm : forall a b c, betw a b c ->
  betw c b a /\ a <> b /\ a <> c /\ ~ betw b a c.
Proof.
  intros a b c H.
  destruct (betw_lp a b c H) as [s [Hs [Hv [Ea [Eb Ec]]]]].
  destruct H as [Hac _].
  split; [|split; [|split]].
  - exact (betw_param_eq _ _ 1 s 0 c b a Hv Ec Eb Ea ltac:(lra)).
  - intro E. assert (lp a (vsub c a) 0 = lp a (vsub c a) s) by congruence.
    apply lp_inj in H; auto; lra.
  - exact Hac.
  - intro H. pose proof (betw_inv_eq _ _ s 0 1 _ _ _ Hv Eb Ea Ec H). lra.
Qed.

Lemma m_between_same_line_out : forall a b c L, betw a b c -> onl a L -> onl b L -> onl c L.
Proof.
  intros a b c L [_ [s [Hs E]]] Ha Hb. unfold onl in *.
  subst b. rewrite lf_comb, Ha in Hb.
  assert (s * lf L c = 0) by lra.
  destruct (Rmult_integral _ _ H); auto; lra.
Qed.

Lemma m_between_same_line_in : forall a b c L, betw a b c -> onl a L -> onl c L -> onl b L.
Proof.
  intros a b c L [_ [s [Hs E]]] Ha Hc. subst b. apply onl_comb; auto.
Qed.

Lemma m_between_trans_in : forall a b c d, betw a b c -> betw a d b -> betw a d c.
Proof.
  intros a b c d H1 H2.
  destruct (betw_lp a b c H1) as [s [Hs [Hv [Ea [Eb Ec]]]]].
  destruct H2 as [_ [s' [Hs' Ed]]].
  rewrite Eb in Ed. rewrite Ea in Ed at 1. rewrite lp_comb in Ed.
  eapply betw_param_eq with (t1 := 0) (t3 := 1); eauto.
  assert (0 < s' * s < 1) by (split; [nra|]; assert (s' * s < s' * 1) by nra; nra).
  lra.
Qed.

Lemma m_between_trans_out : forall a b c d, betw a b c -> betw b c d -> betw a b d.
Proof.
  intros a b c d H1 H2.
  destruct (betw_lp a b c H1) as [s [Hs [Hv [Ea [Eb Ec]]]]].
  set (v := vsub c a) in *.
  destruct H2 as [_ [u [Hu Ecd]]].
  pose proof (comb_inv b d u ltac:(lra)) as Ed.
  rewrite <- Ecd in Ed. rewrite Ec, Eb in Ed. rewrite lp_lp in Ed.
  eapply betw_param_eq with (t1 := 0); eauto.
  left; split; [lra|].
  assert (0 < 1 / u * (1 - s)) by (apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat|]; lra).
  lra.
Qed.

Lemma m_between_points : forall a b c L, a <> b -> b <> c -> c <> a ->
  onl a L -> onl b L -> onl c L -> betw a b c \/ betw b a c \/ betw a c b.
Proof.
  intros a b c L Hab Hbc Hca Ha Hb Hc.
  destruct (onl_param L a Ha) as [ta Ea].
  destruct (onl_param L b Hb) as [tb Eb].
  destruct (onl_param L c Hc) as [tc Ec].
  pose proof (ldir_nz L) as Hv.
  assert (ta <> tb) by (intro; subst; auto).
  assert (tb <> tc) by (intro; subst; auto).
  assert (tc <> ta) by (intro; subst; auto).
  destruct (Rlt_dec ta tb); destruct (Rlt_dec tb tc); destruct (Rlt_dec ta tc).
  all: first
    [ left; eapply betw_param_eq with (t1 := ta) (t2 := tb) (t3 := tc); eauto; lra
    | right; left; eapply betw_param_eq with (t1 := tb) (t2 := ta) (t3 := tc); eauto; lra
    | right; right; eapply betw_param_eq with (t1 := ta) (t2 := tc) (t3 := tb); eauto; lra ].
Qed.

(** ** Same side *)

Lemma m_same_side_rfl : forall a L, ~ onl a L -> ssd a a L.
Proof. unfold onl, ssd; intros; apply sqr_pos_nz; auto. Qed.

Lemma m_same_side_symm : forall a b L, ssd a b L -> ssd b a L.
Proof. unfold ssd; intros; rewrite Rmult_comm; auto. Qed.

Lemma m_same_side_not_on_line : forall a b L, ssd a b L -> ~ onl a L.
Proof. unfold ssd, onl; intros a b L H E; rewrite E in H; lra. Qed.

Lemma m_same_side_trans : forall a b c L, ssd a b L -> ssd a c L -> ssd b c L.
Proof.
  unfold ssd; intros a b c L H1 H2.
  destruct (prod_pos_sign _ _ H1) as [[]|[]];
  destruct (prod_pos_sign _ _ H2) as [[]|[]]; try lra; nra.
Qed.

Lemma m_same_side_pigeon_hole : forall a b c L, ~ onl a L -> ~ onl b L -> ~ onl c L ->
  ~ ssd a b L -> ssd a c L \/ ssd b c L.
Proof.
  unfold ssd, onl; intros a b c L Ha Hb Hc H.
  destruct (Rtotal_order (lf L a) 0) as [|[|]]; try contradiction;
  destruct (Rtotal_order (lf L b) 0) as [|[|]]; try contradiction;
  destruct (Rtotal_order (lf L c) 0) as [|[|]]; try contradiction;
  first [exfalso; apply H; nra | left; nra | right; nra].
Qed.

(** ** Pasch *)

Lemma m_pasch_1 : forall a b c L, betw a b c -> ssd a c L -> ssd a b L.
Proof.
  unfold ssd; intros a b c L [_ [s [Hs E]]] H. subst b. rewrite lf_comb.
  replace (lf L a * ((1 - s) * lf L a + s * lf L c))
    with ((1 - s) * (lf L a * lf L a) + s * (lf L a * lf L c)) by ring.
  pose proof (Rle_0_sqr (lf L a)); unfold Rsqr in *.
  assert (0 <= (1 - s) * (lf L a * lf L a)) by (apply Rmult_le_pos; lra).
  assert (0 < s * (lf L a * lf L c)) by (apply Rmult_lt_0_compat; lra).
  lra.
Qed.

Lemma m_pasch_2 : forall a b c L, betw a b c -> onl a L -> ~ onl b L -> ssd b c L.
Proof.
  unfold ssd, onl; intros a b c L [_ [s [Hs E]]] Ha Hb. subst b. rewrite lf_comb in *.
  rewrite Ha in *.
  assert (lf L c <> 0) by (intro E; apply Hb; rewrite E; ring).
  replace (((1 - s) * 0 + s * lf L c) * lf L c) with (s * (lf L c * lf L c)) by ring.
  apply Rmult_lt_0_compat; [lra|]. apply sqr_pos_nz; auto.
Qed.

Lemma m_pasch_4 : forall a b c L M, L <> M -> onl b L -> onl b M ->
  onl a M -> onl c M -> a <> c -> a <> b -> c <> b ->
  ~ ssd a c L -> betw a b c.
Proof.
  intros a b c L M HLM HbL HbM HaM HcM Hac Hab Hcb Hss.
  assert (HaL : ~ onl a L) by (intro; apply HLM; eapply two_points_line with (a := a) (b := b); eauto).
  assert (HcL : ~ onl c L) by (intro; apply HLM; eapply two_points_line with (a := c) (b := b); eauto).
  unfold onl, ssd in *.
  assert (Hneg : lf L a * lf L c < 0).
  { destruct (Rtotal_order (lf L a * lf L c) 0) as [|[E|]]; auto; try contradiction.
    apply Rmult_integral in E; tauto. }
  set (s := lf L a / (lf L a - lf L c)).
  assert (Hd : lf L a - lf L c <> 0) by (intro; assert (lf L a = lf L c) by lra; nra).
  assert (Hs : 0 < s < 1).
  { unfold s. destruct (Rtotal_order (lf L a) 0) as [|[|]]; try contradiction.
    - assert (0 < lf L c) by nra.
      replace (lf L a / (lf L a - lf L c)) with ((- lf L a) / (lf L c - lf L a)) by (field; lra).
      split; [apply Rdiv_lt_0_compat; lra|].
      apply (Rmult_lt_reg_r (lf L c - lf L a)); [lra|].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra.
    - assert (lf L c < 0) by nra.
      split; [apply Rdiv_lt_0_compat; lra|].
      apply (Rmult_lt_reg_r (lf L a - lf L c)); [lra|].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra. }
  assert (Hq : lf L (comb a c s) = 0) by (rewrite lf_comb; unfold s; field; auto).
  assert (HqM : onl (comb a c s) M) by (apply onl_comb; auto).
  destruct (classic (comb a c s = b)) as [Eq|Nq].
  - split; auto. exists s; split; auto.
  - exfalso; apply HLM. eapply two_points_line with (a := comb a c s) (b := b); eauto.
Qed.

(** ** Triple incidence *)

Lemma cr_anti : forall a b c, cr a b c = - cr a c b.
Proof. intros; unfold cr; ring. Qed.

Lemma ss_ne : forall p q a L, onl a L -> ssd p q L -> p <> a /\ q <> a.
Proof.
  intros p q a L Ha H; split; intro E; subst.
  - apply (m_same_side_not_on_line a q L H Ha).
  - apply (m_same_side_not_on_line a p L (m_same_side_symm _ _ _ H) Ha).
Qed.

Lemma m_triple_incidence_1 : forall L M N a b c d,
  onl a L -> onl a M -> onl a N -> onl b L -> onl c M -> onl d N ->
  ssd c d L -> ssd b c N -> ~ ssd b d M.
Proof.
  intros L M N a b c d HaL HaM HaN HbL HcM HdN H1 H2 H3.
  destruct (ss_ne c d a L HaL H1) as [Hc Hd].
  destruct (ss_ne b c a N HaN H2) as [Hb _].
  apply (ssd_cross a b L) in H1; auto.
  apply (ssd_cross a d N) in H2; auto.
  apply (ssd_cross a c M) in H3; auto.
  rewrite (cr_anti a d b), (cr_anti a d c) in H2.
  rewrite (cr_anti a c b) in H3.
  destruct (prod_pos_sign _ _ H1) as [[]|[]];
  destruct (prod_pos_sign _ _ H3) as [[]|[]]; nra.
Qed.

Lemma m_triple_incidence_2 : forall L M N a b c d,
  onl a L -> onl a M -> onl a N -> onl b L -> onl c M -> onl d N ->
  ssd c d L -> ~ ssd b d M -> ~ onl d M -> b <> a -> ssd b c N.
Proof.
  intros L M N a b c d HaL HaM HaN HbL HcM HdN H1 H2 H3 Hb.
  destruct (ss_ne c d a L HaL H1) as [Hc Hd].
  apply (ssd_cross a b L) in H1; auto.
  rewrite (ssd_cross a c M) in H2; auto.
  rewrite (onl_cross a c M) in H3; auto.
  apply (ssd_cross a d N); auto.
  rewrite (cr_anti a d b), (cr_anti a d c).
  rewrite (cr_anti a c b) in H2.
  destruct (prod_pos_sign _ _ H1) as [[]|[]];
  destruct (Rtotal_order (cr a c d) 0) as [|[|]]; try contradiction; nra.
Qed.

Lemma m_triple_incidence_3 : forall L M N a b c d e,
  onl a L -> onl a M -> onl a N -> onl b L -> onl c M -> onl d N ->
  ssd c d L -> ssd b c N -> ssd d e M -> ssd c e N -> ssd c e L.
Proof.
  intros L M N a b c d e HaL HaM HaN HbL HcM HdN H1 H2 H3 H4.
  destruct (ss_ne c d a L HaL H1) as [Hc Hd].
  destruct (ss_ne b c a N HaN H2) as [Hb _].
  apply (ssd_cross a b L) in H1; auto.
  apply (ssd_cross a d N) in H2; auto.
  apply (ssd_cross a c M) in H3; auto.
  apply (ssd_cross a d N) in H4; auto.
  apply (ssd_cross a b L); auto.
  rewrite (cr_anti a d b), (cr_anti a d c) in H2.
  rewrite (cr_anti a d c) in H4.
  assert (GP : cr a b c * cr a d e - cr a b d * cr a c e + cr a b e * cr a c d = 0)
    by (unfold cr; ring).
  set (BC := cr a b c) in *; set (BD := cr a b d) in *; set (BE := cr a b e) in *;
  set (CD := cr a c d) in *; set (CE := cr a c e) in *; set (DE := cr a d e) in *.
  replace (- BD * - CD) with (BD * CD) in H2 by ring.
  replace (- CD * DE) with (DE * - CD) in H4 by ring.
  rewrite (Rmult_comm BC BD) in H1.
  destruct (prod_pos_sign _ _ H3) as [[Hcd Hce]|[Hcd Hce]].
  - assert (HBD : 0 < BD) by (apply (pos_l _ CD); auto).
    assert (HBC : 0 < BC) by (apply (pos_r BD); auto; rewrite Rmult_comm; auto).
    assert (HDE : DE < 0) by (apply (neg_l _ (- CD)); auto; lra).
    assert (0 < BD * CE) by (apply Rmult_lt_0_compat; auto).
    assert (BC * DE < 0) by (apply Rmult_pos_neg; auto).
    assert (0 < BE * CD) by lra.
    assert (0 < BE) by (apply (pos_l _ CD); auto).
    apply Rmult_lt_0_compat; auto.
  - assert (HBD : BD < 0) by (apply (neg_l' _ CD); auto).
    assert (HBC : BC < 0) by (apply (neg_l' _ BD); auto; rewrite Rmult_comm; auto).
    assert (HDE : 0 < DE) by (apply (pos_l _ (- CD)); auto; lra).
    assert (0 < BD * CE) by nra.
    assert (BC * DE < 0) by (rewrite Rmult_comm; apply Rmult_pos_neg; auto).
    assert (0 < BE * CD) by lra.
    assert (BE < 0) by (apply (neg_l' _ CD); auto).
    nra.
Qed.

(** ** Circles *)

Lemma sq_comb : forall a b o s,
  sq (comb a b s) o = (1 - s) * sq a o + s * sq b o - s * (1 - s) * sq a b.
Proof. intros; unfold sq, comb, px, py; simpl; ring. Qed.

Lemma m_circle_line_intersections : forall a b c L C,
  onl a L -> onl b L -> onl c L -> insc a C -> onc b C -> onc c C -> b <> c ->
  betw b a c.
Proof.
  intros a b c L C Ha Hb Hc Hia Hob Hoc Hbc.
  destruct (onl_param2 L a b c Ha Hb Hc Hbc) as [t Ea].
  set (v := vsub c b) in *.
  pose proof (vsub_nz b c Hbc) as Hv; fold v in Hv.
  unfold insc, onc in *.
  pose proof (sq_lp b v (cen C) t) as G. rewrite <- Ea in G.
  pose proof (sq_lp b v (cen C) 1) as G1. unfold v in G1 at 1; rewrite lp_1 in G1. fold v in G1.
  pose proof (vnz_pos v Hv) as HV.
  set (V := px v * px v + py v * py v) in *.
  set (B := (px b - px (cen C)) * px v + (py b - py (cen C)) * py v) in *.
  assert (HB : 2 * B = - V) by nra.
  assert (V * t * (t - 1) < 0) by nra.
  assert (0 < t < 1).
  { destruct (prod_pos_sign (V * t) (1 - t)) as [[]|[]]; [nra| |]; split; nra. }
  eapply betw_param_eq with (t1 := 0) (t2 := t) (t3 := 1); eauto.
  - symmetry; apply lp_0.
  - unfold v; symmetry; apply lp_1.
Qed.

Lemma m_circle_points_between : forall a b c C,
  ~ outc a C -> ~ outc b C -> betw a c b -> insc c C.
Proof.
  intros a b c C Ha Hb [Hab [s [Hs E]]].
  rewrite notout_le in Ha, Hb. subst c. unfold insc. rewrite sq_comb.
  pose proof (sq_pos a b Hab).
  assert (0 < s * (1 - s) * sq a b) by (apply Rmult_lt_0_compat; [nra|auto]).
  assert ((1 - s) * sq a (cen C) <= (1 - s) * r2 C) by (apply Rmult_le_compat_l; lra).
  assert (s * sq b (cen C) <= s * r2 C) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Lemma m_circle_points_extend : forall a b c C,
  ~ outc a C -> ~ insc c C -> betw a c b -> outc b C.
Proof.
  intros a b c C Ha Hc [Hab [s [Hs E]]].
  rewrite notout_le in Ha. rewrite outc_gt. subst c. unfold insc in Hc. rewrite sq_comb in Hc.
  pose proof (sq_pos a b Hab).
  assert (0 < s * (1 - s) * sq a b) by (apply Rmult_lt_0_compat; [nra|auto]).
  assert ((1 - s) * sq a (cen C) <= (1 - s) * r2 C) by (apply Rmult_le_compat_l; lra).
  assert (s * r2 C < s * sq b (cen C)) by lra.
  apply Rmult_lt_reg_l in H2; lra.
Qed.

Lemma m_circles_intersections_diff_side : forall a b c d C D L,
  C <> D -> onc c C -> onc c D -> onc d C -> onc d D -> c <> d ->
  a = cen C -> b = cen D -> onl a L -> onl b L -> ~ ssd c d L.
Proof.
  intros a b c d C D L HCD Hc1 Hc2 Hd1 Hd2 Hcd Ea Eb Ha Hb.
  unfold onc in *. rewrite <- Ea in Hc1, Hd1. rewrite <- Eb in Hc2, Hd2.
  assert (Hab : a <> b).
  { intro E. apply HCD, cir_eq; [congruence|]. rewrite <- Hc1, <- Hc2, E; reflexivity. }
  rewrite (ssd_cross a b L) by auto.
  set (ux := px b - px a); set (uy := py b - py a).
  assert (HU : 0 < ux * ux + uy * uy) by (apply (vnz_pos (vsub b a)), vsub_nz; auto).
  set (P := ux * (px c - px a) + uy * (py c - py a)).
  set (Q := ux * (px d - px a) + uy * (py d - py a)).
  assert (EP : sq c b = sq c a - 2 * P + (ux * ux + uy * uy)) by (unfold sq, P, ux, uy; ring).
  assert (EQ : sq d b = sq d a - 2 * Q + (ux * ux + uy * uy)) by (unfold sq, Q, ux, uy; ring).
  assert (HPQ : P = Q) by lra.
  assert (LX : P * P + cr a b c * cr a b c = (ux * ux + uy * uy) * sq c a)
    by (unfold P, cr, sq, ux, uy; ring).
  assert (LY : Q * Q + cr a b d * cr a b d = (ux * ux + uy * uy) * sq d a)
    by (unfold Q, cr, sq, ux, uy; ring).
  assert (HXY : (cr a b c - cr a b d) * (cr a b c + cr a b d) = 0).
  { replace ((cr a b c - cr a b d) * (cr a b c + cr a b d))
      with (cr a b c * cr a b c - cr a b d * cr a b d) by ring.
    rewrite HPQ in LX. rewrite Hc1 in LX. rewrite Hd1 in LY. lra. }
  apply Rmult_integral in HXY. destruct HXY as [HX|HX].
  - exfalso. apply Hcd.
    assert (E1 : (ux * ux + uy * uy) * sq c d = (P - Q) * (P - Q) + (cr a b c - cr a b d) * (cr a b c - cr a b d))
      by (unfold P, Q, cr, sq, ux, uy; ring).
    rewrite HPQ in E1. replace (cr a b c - cr a b d) with 0 in E1 by lra.
    apply sq_zero. assert ((ux * ux + uy * uy) * sq c d = 0) by lra.
    apply Rmult_integral in H; destruct H; lra.
  - assert (cr a b d = - cr a b c) by lra. rewrite H.
    pose proof (Rle_0_sqr (cr a b c)); unfold Rsqr in *. lra.
Qed.

(** ** Intersection *)

Lemma opp_point : forall a b L, opp a b L ->
  exists s, 0 < s < 1 /\ a <> b /\ onl (comb a b s) L.
Proof.
  intros a b L [Ha [Hb Hs]]. unfold onl, ssd in *.
  assert (Hneg : lf L a * lf L b < 0).
  { destruct (Rtotal_order (lf L a * lf L b) 0) as [|[E|]]; auto; try contradiction.
    apply Rmult_integral in E; tauto. }
  assert (Hd : lf L a - lf L b <> 0) by (intro; assert (lf L a = lf L b) by lra; nra).
  exists (lf L a / (lf L a - lf L b)). repeat split.
  - destruct (Rtotal_order (lf L a) 0) as [|[|]]; try contradiction.
    + replace (lf L a / (lf L a - lf L b)) with ((- lf L a) / (lf L b - lf L a)) by (field; lra).
      apply Rdiv_lt_0_compat; nra.
    + apply Rdiv_lt_0_compat; nra.
  - destruct (Rtotal_order (lf L a) 0) as [|[|]]; try contradiction.
    + assert (0 < lf L b) by nra.
      apply (Rmult_lt_reg_r (lf L b - lf L a)); [lra|].
      replace (lf L a / (lf L a - lf L b) * (lf L b - lf L a)) with (- lf L a) by (field; lra). lra.
    + assert (lf L b < 0) by nra.
      apply (Rmult_lt_reg_r (lf L a - lf L b)); [lra|].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra.
  - intro E; subst; nra.
  - rewrite lf_comb. field; auto.
Qed.

Lemma m_intersection_lines_opposing : forall a b L M, opp a b L -> onl a M -> onl b M ->
  lmeet L M.
Proof.
  intros a b L M H Ha Hb. destruct (opp_point a b L H) as [s [Hs [Hab Hq]]].
  split.
  - intro; subst. destruct H; contradiction.
  - exists (comb a b s); split; auto. apply onl_comb; auto.
Qed.

Lemma m_intersection_circle_line_1 : forall a b C L,
  ~ outc a C -> ~ outc b C -> opp a b L -> lcmeet L C.
Proof.
  intros a b C L Ha Hb H. destruct (opp_point a b L H) as [s [Hs [Hab Hq]]].
  exists (comb a b s); split; auto.
  apply (m_circle_points_between a b _ C Ha Hb). split; auto. exists s; auto.
Qed.

Lemma m_intersection_circle_line_2 : forall a C L, insc a C -> onl a L -> lcmeet L C.
Proof. intros; exists a; auto. Qed.

Lemma ccmeet_dist : forall C D,
  dist (cen C) (cen D) < rad C + rad D -> rad C < rad D + dist (cen C) (cen D) ->
  rad D < rad C + dist (cen C) (cen D) -> ccmeet C D.
Proof.
  intros C D H1 H2 H3. pose proof (rad_pos C); pose proof (rad_pos D).
  pose proof (dist_nonneg (cen C) (cen D)) as Hd0.
  pose proof (dist_sq (cen C) (cen D)) as Hd.
  set (d := dist (cen C) (cen D)) in *. unfold ccmeet. rewrite <- Hd. split.
  - destruct (Rle_dec (rad C) (rad D)).
    + replace ((rad C - rad D) * (rad C - rad D)) with ((rad D - rad C) * (rad D - rad C)) by ring.
      apply Rmult_le_0_lt_compat; lra.
    + apply Rmult_le_0_lt_compat; lra.
  - apply Rmult_le_0_lt_compat; lra.
Qed.

Lemma onc_dist : forall p C, onc p C -> dist p (cen C) = rad C.
Proof. intros; apply dist_eq_iff; [left; apply rad_pos | exact H]. Qed.
Lemma insc_dist : forall p C, insc p C -> dist p (cen C) < rad C.
Proof. intros; apply dist_lt_iff; [left; apply rad_pos | exact H]. Qed.
Lemma notout_dist : forall p C, ~ outc p C -> dist p (cen C) <= rad C.
Proof. intros; apply dist_le_iff; [left; apply rad_pos | apply notout_le; exact H]. Qed.
Lemma outc_dist : forall p C, outc p C -> rad C < dist p (cen C).
Proof.
  intros p C H. apply outc_gt in H. destruct (Rlt_dec (rad C) (dist p (cen C))) as [|Hn]; auto.
  exfalso. apply Rnot_lt_le in Hn. apply dist_le_iff in Hn; [|left; apply rad_pos].
  unfold r2 in H; lra.
Qed.

Lemma m_intersection_circle_circle_1 : forall a b C D,
  onc a C -> ~ outc b C -> insc a D -> outc b D -> ccmeet C D.
Proof.
  intros a b C D H1 H2 H3 H4.
  apply onc_dist in H1; apply notout_dist in H2; apply insc_dist in H3; apply outc_dist in H4.
  pose proof (dist_triangle (cen C) a (cen D)).
  pose proof (dist_triangle a (cen D) (cen C)).
  pose proof (dist_triangle b (cen C) (cen D)).
  rewrite (dist_sym (cen C) a) in *. rewrite (dist_sym (cen D) (cen C)) in *.
  apply ccmeet_dist; lra.
Qed.

Lemma m_intersection_circle_circle_2 : forall a b C D,
  onc a C -> insc b C -> insc a D -> onc b D -> ccmeet C D.
Proof.
  intros a b C D H1 H2 H3 H4.
  apply onc_dist in H1; apply insc_dist in H2; apply insc_dist in H3; apply onc_dist in H4.
  pose proof (dist_triangle (cen C) a (cen D)).
  pose proof (dist_triangle a (cen D) (cen C)).
  pose proof (dist_triangle b (cen C) (cen D)).
  rewrite (dist_sym (cen C) a) in *. rewrite (dist_sym (cen D) (cen C)) in *.
  apply ccmeet_dist; lra.
Qed.
