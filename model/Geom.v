(** * Geom.v: analytic plane R^2 for the model of System E (helpers)

    Part of the analytic model (see model/README.md).  Uses Coq's Reals;
    never imported by src/.  Everything here is plain real geometry:
    points are pairs, lines are canonical (y = m x + k, or x = k), circles
    are centre + log-radius (so that the representation is canonical and
    Coq's [=] is the geometric equality, without proof irrelevance). *)

From Coq Require Import Reals Lra Lia Psatz List Classical.
Open Scope R_scope.

(** ** Points *)

Definition Pt := (R * R)%type.
Definition px (p : Pt) := fst p.
Definition py (p : Pt) := snd p.

Lemma pt_eq : forall p q : Pt, px p = px q -> py p = py q -> p = q.
Proof. intros [a b] [c d]; simpl; unfold px, py; simpl; intros -> ->; reflexivity. Qed.

Lemma pt_neq : forall p q : Pt, p <> q -> px p <> px q \/ py p <> py q.
Proof.
  intros p q H. destruct (Req_dec (px p) (px q)) as [E|E]; [|left; exact E].
  right; intro E2; apply H, pt_eq; assumption.
Qed.

(** squared distance *)
Definition sq (p q : Pt) : R :=
  (px p - px q) * (px p - px q) + (py p - py q) * (py p - py q).

Lemma sq_nonneg : forall p q, 0 <= sq p q.
Proof.
  intros; unfold sq.
  pose proof (Rle_0_sqr (px p - px q)); pose proof (Rle_0_sqr (py p - py q));
  unfold Rsqr in *; lra.
Qed.

Lemma sq_zero : forall p q, sq p q = 0 -> p = q.
Proof.
  intros p q H; unfold sq in H.
  pose proof (Rle_0_sqr (px p - px q)); pose proof (Rle_0_sqr (py p - py q));
  unfold Rsqr in *.
  assert (E1 : (px p - px q) * (px p - px q) = 0) by lra.
  assert (E2 : (py p - py q) * (py p - py q) = 0) by lra.
  apply Rmult_integral in E1; apply Rmult_integral in E2.
  apply pt_eq; destruct E1, E2; lra.
Qed.

Lemma sq_pos : forall p q, p <> q -> 0 < sq p q.
Proof.
  intros p q H. destruct (sq_nonneg p q) as [|E]; auto.
  exfalso; apply H, sq_zero; auto.
Qed.

Lemma sq_sym : forall p q, sq p q = sq q p.
Proof. intros; unfold sq; ring. Qed.

Lemma sq_refl : forall p, sq p p = 0.
Proof. intros; unfold sq; ring. Qed.

(** point on the line through p with direction v, at parameter t *)
Definition lp (p v : Pt) (t : R) : Pt := (px p + t * px v, py p + t * py v).
Definition vsub (p q : Pt) : Pt := (px p - px q, py p - py q).

(** convex combination (1-s) a + s c *)
Definition comb (a c : Pt) (s : R) : Pt :=
  ((1 - s) * px a + s * px c, (1 - s) * py a + s * py c).

Lemma comb_lp : forall a c s, comb a c s = lp a (vsub c a) s.
Proof. intros; apply pt_eq; unfold comb, lp, vsub, px, py; simpl; ring. Qed.

Lemma lp_0 : forall p v, lp p v 0 = p.
Proof. intros; apply pt_eq; unfold lp, px, py; simpl; ring. Qed.

Lemma lp_1 : forall p q, lp p (vsub q p) 1 = q.
Proof. intros; apply pt_eq; unfold lp, vsub, px, py; simpl; ring. Qed.

(** cross product of (b - a) and (p - a) *)
Definition cr (a b p : Pt) : R :=
  (px b - px a) * (py p - py a) - (py b - py a) * (px p - px a).

(** ** Betweenness *)

Definition betw (a b c : Pt) : Prop :=
  a <> c /\ exists s, 0 < s < 1 /\ b = comb a c s.

Definition vnz (v : Pt) := px v <> 0 \/ py v <> 0.

Lemma vsub_nz : forall p q, p <> q -> vnz (vsub q p).
Proof.
  intros p q H; unfold vnz, vsub, px, py; simpl.
  destruct (pt_neq p q H) as [E|E]; unfold px, py in E; [left|right]; lra.
Qed.

Lemma lp_inj : forall p v t u, vnz v -> lp p v t = lp p v u -> t = u.
Proof.
  intros p v t u Hv E. unfold lp in E. injection E as E1 E2.
  destruct Hv as [Hv|Hv].
  - apply Rmult_eq_reg_r with (px v); auto; lra.
  - apply Rmult_eq_reg_r with (py v); auto; lra.
Qed.

Lemma betw_param : forall p v t1 t2 t3, vnz v ->
  (t1 < t2 < t3 \/ t3 < t2 < t1) -> betw (lp p v t1) (lp p v t2) (lp p v t3).
Proof.
  intros p v t1 t2 t3 Hv Ht. split.
  - intro E; apply lp_inj in E; auto; lra.
  - exists ((t2 - t1) / (t3 - t1)). split.
    + destruct Ht as [[]|[]].
      * split; [apply Rdiv_lt_0_compat; lra|].
        apply (Rmult_lt_reg_r (t3 - t1)); [lra|].
        unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra.
      * replace ((t2 - t1) / (t3 - t1)) with ((t1 - t2) / (t1 - t3))
          by (field; lra).
        split; [apply Rdiv_lt_0_compat; lra|].
        apply (Rmult_lt_reg_r (t1 - t3)); [lra|].
        unfold Rdiv; rewrite Rmult_assoc, Rinv_l; lra.
    + assert (t3 - t1 <> 0) by (destruct Ht as [[]|[]]; lra).
      apply pt_eq; unfold comb, lp, px, py; simpl; field; auto.
Qed.

Lemma betw_lp_inv : forall p v t1 t2 t3, vnz v ->
  betw (lp p v t1) (lp p v t2) (lp p v t3) -> (t1 < t2 < t3 \/ t3 < t2 < t1).
Proof.
  intros p v t1 t2 t3 Hv [Hne [s [Hs E]]].
  assert (t1 <> t3) by (intro; subst; auto).
  rewrite comb_lp in E.
  assert (E2 : lp p v t2 = lp p v (t1 + s * (t3 - t1))).
  { rewrite E; apply pt_eq; unfold lp, vsub, px, py; simpl; ring. }
  apply lp_inj in E2; auto. subst t2.
  destruct (Rlt_dec t1 t3); [left|right]; split; nra.
Qed.

(** ** Lines *)

Inductive Ln := NonVert (m k : R) | Vert (k : R).

Definition la (L : Ln) := match L with NonVert m _ => - m | Vert _ => 1 end.
Definition lb (L : Ln) := match L with NonVert _ _ => 1 | Vert _ => 0 end.
Definition lc (L : Ln) := match L with NonVert _ k => - k | Vert k => - k end.
Definition lf (L : Ln) (p : Pt) := la L * px p + lb L * py p + lc L.

Definition onl (p : Pt) (L : Ln) := lf L p = 0.
Definition ssd (p q : Pt) (L : Ln) := 0 < lf L p * lf L q.

Lemma lab_nz : forall L, la L <> 0 \/ lb L <> 0.
Proof. destruct L; simpl; [right|left]; lra. Qed.

Lemma lf_comb : forall L a c s, lf L (comb a c s) = (1 - s) * lf L a + s * lf L c.
Proof. intros; unfold lf, comb, px, py; simpl; ring. Qed.

Lemma lf_lp : forall L p v t,
  lf L (lp p v t) = lf L p + t * (la L * px v + lb L * py v).
Proof. intros; unfold lf, lp, px, py; simpl; ring. Qed.

Lemma onl_comb : forall L a c s, onl a L -> onl c L -> onl (comb a c s) L.
Proof. unfold onl; intros; rewrite lf_comb, H, H0; ring. Qed.

Lemma onl_lp2 : forall L a c t, onl a L -> onl c L -> onl (lp a (vsub c a) t) L.
Proof. intros; rewrite <- comb_lp; apply onl_comb; auto. Qed.

Definition ldir (L : Ln) : Pt := (- lb L, la L).

Lemma ldir_nz : forall L, vnz (ldir L).
Proof. intro L; unfold vnz, ldir, px, py; simpl; destruct (lab_nz L); [right|left]; lra. Qed.

Lemma onl_ldir : forall L p t, onl p L -> onl (lp p (ldir L) t) L.
Proof. unfold onl; intros; rewrite lf_lp, H; unfold ldir, px, py; simpl; ring. Qed.

Definition lbase (L : Ln) : Pt :=
  match L with NonVert m k => (0, k) | Vert k => (k, 0) end.

Lemma onl_lbase : forall L, onl (lbase L) L.
Proof. destruct L; unfold onl, lf, lbase, px, py; simpl; ring. Qed.

(** every point of L is lbase + t * ldir *)
Lemma onl_param : forall L p, onl p L -> exists t, p = lp (lbase L) (ldir L) t.
Proof.
  intros [m k|k] [x y]; unfold onl, lf, lp, lbase, ldir, px, py; simpl; intro H.
  - exists (- x); apply pt_eq; unfold px, py; simpl; ring_simplify; lra.
  - exists y; apply pt_eq; unfold px, py; simpl; lra.
Qed.

Lemma two_points_line : forall a b L M, a <> b -> onl a L -> onl b L ->
  onl a M -> onl b M -> L = M.
Proof.
  intros [xa ya] [xb yb] [m k|k] [m' k'|k'];
    unfold onl, lf, px, py; simpl; intros Hne H1 H2 H3 H4.
  - assert (Hx : xa <> xb) by (intro; subst; apply Hne; f_equal; lra).
    assert (Hm : m = m').
    { apply (Rmult_eq_reg_r (xa - xb)); [|lra]. nra. }
    subst; f_equal; lra.
  - exfalso; apply Hne; f_equal; nra.
  - exfalso; apply Hne; f_equal; nra.
  - f_equal; lra.
Qed.

(** line through two points *)
Definition line_thru (a b : Pt) : Ln :=
  if Req_EM_T (px a) (px b) then Vert (px a)
  else NonVert ((py b - py a) / (px b - px a))
               (py a - (py b - py a) / (px b - px a) * px a).

Lemma line_thru_on : forall a b, a <> b -> onl a (line_thru a b) /\ onl b (line_thru a b).
Proof.
  intros [xa ya] [xb yb] H; unfold line_thru, onl, lf, px, py; simpl.
  destruct (Req_EM_T xa xb); simpl.
  - split; [ring|lra].
  - split; field; lra.
Qed.

(** cross-product form of a line through two of its points *)
Lemma lf_cross : forall a b L, onl a L -> onl b L -> a <> b ->
  exists l, l <> 0 /\ forall p, cr a b p = l * lf L p.
Proof.
  intros [xa ya] [xb yb] [m k|k]; unfold onl, cr, lf, px, py; simpl; intros H1 H2 Hne.
  - exists (xb - xa); split.
    + intro E; apply Hne; f_equal; nra.
    + intros [x y]; simpl. nra.
  - exists (-(yb - ya)); split.
    + intro E; apply Hne; f_equal; lra.
    + intros [x y]; simpl. nra.
Qed.

Lemma ssd_cross : forall a b L p q, onl a L -> onl b L -> a <> b ->
  (ssd p q L <-> 0 < cr a b p * cr a b q).
Proof.
  intros a b L p q H1 H2 Hne. destruct (lf_cross a b L H1 H2 Hne) as [l [Hl E]].
  unfold ssd; rewrite !E.
  assert (0 < l * l) by nra.
  replace (l * lf L p * (l * lf L q)) with ((l * l) * (lf L p * lf L q)) by ring.
  split; intro; nra.
Qed.

Lemma onl_cross : forall a b L p, onl a L -> onl b L -> a <> b ->
  (onl p L <-> cr a b p = 0).
Proof.
  intros a b L p H1 H2 Hne. destruct (lf_cross a b L H1 H2 Hne) as [l [Hl E]].
  unfold onl; rewrite E. split; intro H. rewrite H; ring.
  destruct (Rmult_integral _ _ H); auto; contradiction.
Qed.

(** lines parallel to L: on (lshift L d) iff lf L = d *)
Definition lshift (L : Ln) (d : R) : Ln :=
  match L with NonVert m k => NonVert m (k + d) | Vert k => Vert (k + d) end.

Lemma lf_lshift : forall L d p, lf (lshift L d) p = lf L p - d.
Proof. destruct L; intros; unfold lf; simpl; ring. Qed.

Lemma lc_lshift : forall L d, lc (lshift L d) = lc L - d.
Proof. destruct L; intros; simpl; ring. Qed.

(** ** Circles: centre and log-radius *)

Record Cir := mkCir { ccx : R; ccy : R; clr : R }.
Definition cen (C : Cir) : Pt := (ccx C, ccy C).
Definition rad (C : Cir) : R := exp (clr C).
Definition r2 (C : Cir) : R := rad C * rad C.

Lemma rad_pos : forall C, 0 < rad C.
Proof. intros; apply exp_pos. Qed.

Lemma r2_pos : forall C, 0 < r2 C.
Proof. intros; unfold r2; pose proof (rad_pos C); nra. Qed.

Lemma cir_eq : forall C D, cen C = cen D -> r2 C = r2 D -> C = D.
Proof.
  intros [a b c] [a' b' c']; unfold cen, r2, rad; simpl; intros E1 E2.
  injection E1 as -> ->.
  assert (exp c = exp c') by (pose proof (exp_pos c); pose proof (exp_pos c'); nra).
  apply exp_inv in H; subst; reflexivity.
Qed.

Definition onc (p : Pt) (C : Cir) := sq p (cen C) = r2 C.
Definition insc (p : Pt) (C : Cir) := sq p (cen C) < r2 C.

(** circle with centre a through b *)
Definition cir_thru (a b : Pt) : Cir := mkCir (px a) (py a) (ln (sqrt (sq b a))).

Lemma cir_thru_ok : forall a b, a <> b ->
  cen (cir_thru a b) = a /\ onc b (cir_thru a b).
Proof.
  intros [xa ya] b H; split; [reflexivity|].
  unfold onc, r2, rad, cir_thru; simpl.
  assert (0 < sq b (xa, ya)) by (apply sq_pos; auto).
  rewrite exp_ln by (apply sqrt_lt_R0; auto).
  rewrite sqrt_sqrt; [reflexivity | lra].
Qed.

(** ** Distances *)

Definition dist (p q : Pt) := sqrt (sq p q).

Lemma dist_nonneg : forall p q, 0 <= dist p q.
Proof. intros; apply sqrt_pos. Qed.

Lemma dist_sq : forall p q, dist p q * dist p q = sq p q.
Proof. intros; apply sqrt_sqrt, sq_nonneg. Qed.

Lemma dist_triangle : forall a b c, dist a c <= dist a b + dist b c.
Proof.
  intros a b c.
  pose proof (dist_nonneg a b); pose proof (dist_nonneg b c); pose proof (dist_nonneg a c).
  pose proof (dist_sq a b); pose proof (dist_sq b c); pose proof (dist_sq a c).
  set (ux := px a - px b); set (uy := py a - py b);
  set (wx := px b - px c); set (wy := py b - py c).
  assert (Hac : sq a c = (ux*ux+uy*uy) + 2*(ux*wx+uy*wy) + (wx*wx+wy*wy))
    by (unfold sq, ux, uy, wx, wy; ring).
  assert (Hab : sq a b = ux*ux+uy*uy) by (unfold sq; reflexivity).
  assert (Hbc : sq b c = wx*wx+wy*wy) by (unfold sq; reflexivity).
  assert (Hcs : ux*wx+uy*wy <= dist a b * dist b c).
  { destruct (Rle_dec (ux*wx+uy*wy) 0); [nra|].
    assert (Hl : (ux*wx+uy*wy)*(ux*wx+uy*wy) <= (dist a b * dist b c) * (dist a b * dist b c)).
    { replace ((dist a b * dist b c) * (dist a b * dist b c))
        with ((dist a b * dist a b) * (dist b c * dist b c)) by ring.
      rewrite H2, H3, Hab, Hbc.
      pose proof (Rle_0_sqr (ux*wy - uy*wx)); unfold Rsqr in *.
      assert (E : (ux*ux+uy*uy)*(wx*wx+wy*wy) - (ux*wx+uy*wy)*(ux*wx+uy*wy)
                  = (ux*wy - uy*wx)*(ux*wy - uy*wx)) by ring.
      lra. }
    assert (0 <= dist a b * dist b c) by (apply Rmult_le_pos; auto).
    destruct (Rle_dec (ux*wx+uy*wy) (dist a b * dist b c)) as [|Hn]; auto.
    exfalso. apply Rnot_le_lt in Hn.
    assert (dist a b * dist b c * (dist a b * dist b c) < (ux*wx+uy*wy) * (ux*wx+uy*wy))
      by (apply Rmult_le_0_lt_compat; auto).
    lra. }
  nra.
Qed.

Lemma dist_lt_iff : forall p q r, 0 <= r -> (sq p q < r * r <-> dist p q < r).
Proof.
  intros; pose proof (dist_nonneg p q); pose proof (dist_sq p q); split; intro; nra.
Qed.

Lemma dist_eq_iff : forall p q r, 0 <= r -> (sq p q = r * r <-> dist p q = r).
Proof.
  intros; pose proof (dist_nonneg p q); pose proof (dist_sq p q); split; intro.
  - destruct (Rtotal_order (dist p q) r) as [|[|]]; auto; nra.
  - subst; lra.
Qed.

Lemma dist_le_iff : forall p q r, 0 <= r -> (sq p q <= r * r <-> dist p q <= r).
Proof.
  intros; pose proof (dist_nonneg p q); pose proof (dist_sq p q); split; intro; nra.
Qed.

Lemma dist_sym : forall p q, dist p q = dist q p.
Proof. intros; unfold dist; rewrite sq_sym; reflexivity. Qed.

(** ** Avoidance: choosing a parameter off finitely many "thin" sets *)

Definition avoidable (P : R -> Prop) : Prop :=
  forall lo hi, lo < hi -> exists lo' hi',
    lo <= lo' /\ lo' < hi' /\ hi' <= hi /\ forall t, lo' < t < hi' -> ~ P t.

Lemma avoid_pick : forall P lo hi, avoidable P -> lo < hi ->
  exists t, lo < t < hi /\ ~ P t.
Proof.
  intros P lo hi HP H. destruct (HP lo hi H) as [l [h [H1 [H2 [H3 H4]]]]].
  exists ((l + h) / 2); split; [lra|]. apply H4; lra.
Qed.

Lemma avoid_or : forall P Q, avoidable P -> avoidable Q -> avoidable (fun t => P t \/ Q t).
Proof.
  intros P Q HP HQ lo hi H. destruct (HP lo hi H) as [l [h [H1 [H2 [H3 H4]]]]].
  destruct (HQ l h H2) as [l' [h' [H1' [H2' [H3' H4']]]]].
  exists l', h'; repeat split; try lra.
  intros t Ht [Pt|Qt]; [apply (H4 t); [lra|auto] | apply (H4' t); auto].
Qed.

Lemma avoid_mono : forall P Q : R -> Prop, (forall t, P t -> Q t) -> avoidable Q -> avoidable P.
Proof.
  intros P Q HPQ HQ lo hi H. destruct (HQ lo hi H) as [l [h [H1 [H2 [H3 H4]]]]].
  exists l, h; repeat split; auto. intros t Ht HPt; exact (H4 t Ht (HPQ t HPt)).
Qed.

Lemma avoid_empty : forall P : R -> Prop, (forall t, ~ P t) -> avoidable P.
Proof. intros P HP lo hi H; exists lo, hi; repeat split; auto; lra. Qed.

Lemma avoid_list : forall {X} (bad : X -> R -> Prop) (xs : list X),
  (forall x, In x xs -> avoidable (bad x)) ->
  avoidable (fun t => exists x, In x xs /\ bad x t).
Proof.
  intros X bad xs; induction xs as [|x xs IH]; intro Hx.
  - apply avoid_empty; intros t [y [[] _]].
  - apply avoid_mono with (Q := fun t => bad x t \/ exists y, In y xs /\ bad y t).
    + intros t [y [[<-|Hy] Hb]]; [left; auto | right; exists y; auto].
    + apply avoid_or; [apply Hx; left; auto|]. apply IH; intros; apply Hx; right; auto.
Qed.

(** a nonzero polynomial of degree <= 2 has at most 2 roots *)
Lemma quad_three_roots : forall A B C r1 r2 r3, r1 < r2 -> r2 < r3 ->
  A + B * r1 + C * r1 * r1 = 0 -> A + B * r2 + C * r2 * r2 = 0 ->
  A + B * r3 + C * r3 * r3 = 0 -> A = 0 /\ B = 0 /\ C = 0.
Proof.
  intros A B C r1 r2 r3 H12 H23 E1 E2 E3.
  assert (F1 : (r1 - r2) * (B + C * (r1 + r2)) = 0) by (rewrite <- (Rminus_diag_eq _ _ (eq_trans E1 (eq_sym E2))); ring).
  assert (F2 : (r1 - r3) * (B + C * (r1 + r3)) = 0) by (rewrite <- (Rminus_diag_eq _ _ (eq_trans E1 (eq_sym E3))); ring).
  destruct (Rmult_integral _ _ F1) as [|G1]; [lra|].
  destruct (Rmult_integral _ _ F2) as [|G2]; [lra|].
  assert (Hc : C * (r2 - r3) = 0) by lra.
  destruct (Rmult_integral _ _ Hc) as [Hc0|]; [|lra].
  subst C. assert (B = 0) by lra. subst B. lra.
Qed.

Lemma avoid_quad : forall (P : R -> Prop) A B C, (A <> 0 \/ B <> 0 \/ C <> 0) ->
  (forall t, P t -> A + B * t + C * t * t = 0) -> avoidable P.
Proof.
  intros P A B C Hnz HP lo hi H.
  set (m1 := lo + (hi - lo) / 3). set (m2 := lo + 2 * (hi - lo) / 3).
  destruct (classic (exists t, lo < t < m1 /\ P t)) as [[r1 [Hr1 P1]]|N1].
  2:{ exists lo, m1; repeat split; unfold m1; try lra.
      intros t Ht Pt; apply N1; exists t; split; [unfold m1 in *; lra|auto]. }
  destruct (classic (exists t, m1 < t < m2 /\ P t)) as [[r2 [Hr2 P2]]|N2].
  2:{ exists m1, m2; repeat split; unfold m1, m2; try lra.
      intros t Ht Pt; apply N2; exists t; split; [unfold m1, m2 in *; lra|auto]. }
  destruct (classic (exists t, m2 < t < hi /\ P t)) as [[r3 [Hr3 P3]]|N3].
  2:{ exists m2, hi; repeat split; unfold m2; try lra.
      intros t Ht Pt; apply N3; exists t; split; [unfold m2 in *; lra|auto]. }
  exfalso. destruct (quad_three_roots A B C r1 r2 r3) as [? [? ?]];
    try (apply HP; auto); try lra; tauto.
Qed.

(** ** Quadratics: explicit roots *)

Lemma sq_lt_sq : forall x y, 0 <= y -> x * x < y * y -> x < y.
Proof.
  intros x y Hy H. destruct (Rlt_dec x y) as [|Hn]; auto.
  apply Rnot_lt_le in Hn. exfalso.
  assert (y * y <= x * x) by (apply Rmult_le_compat; lra). lra.
Qed.

Lemma sq_lt_abs : forall B S, 0 <= S -> B * B < S * S -> B < S /\ - B < S.
Proof.
  intros B S HS H; split; apply sq_lt_sq; auto. replace (- B * - B) with (B * B) by ring; auto.
Qed.

Lemma quad_roots : forall V B C0, 0 < V -> C0 < 0 ->
  let S := sqrt (B * B - V * C0) in
  let tp := (- B + S) / V in let tm := (- B - S) / V in
  V * tp * tp + 2 * B * tp + C0 = 0 /\ V * tm * tm + 2 * B * tm + C0 = 0 /\
  0 < tp /\ tm < 0 /\ (0 < V + 2 * B + C0 -> tp < 1).
Proof.
  intros V B C0 HV HC S tp tm.
  assert (HVC : V * C0 < 0) by (apply Rmult_pos_neg; auto).
  assert (HB2 : 0 <= B * B) by apply Rle_0_sqr.
  assert (HD : 0 <= B * B - V * C0) by lra.
  assert (HS2 : S * S = B * B - V * C0) by (apply sqrt_sqrt; auto).
  assert (HS0 : 0 <= S) by apply sqrt_pos.
  assert (HSB : B < S /\ - B < S) by (apply sq_lt_abs; lra).
  assert (Htp : V * tp = - B + S) by (unfold tp; field; lra).
  assert (Htm : V * tm = - B - S) by (unfold tm; field; lra).
  repeat split.
  - apply (Rmult_eq_reg_l V); [|lra].
    replace (V * (V * tp * tp + 2 * B * tp + C0)) with
      ((V * tp) * (V * tp) + 2 * B * (V * tp) + V * C0) by ring.
    rewrite Htp. replace ((- B + S) * (- B + S) + 2 * B * (- B + S) + V * C0)
      with (S * S - B * B + V * C0) by ring. rewrite HS2; ring.
  - apply (Rmult_eq_reg_l V); [|lra].
    replace (V * (V * tm * tm + 2 * B * tm + C0)) with
      ((V * tm) * (V * tm) + 2 * B * (V * tm) + V * C0) by ring.
    rewrite Htm. replace ((- B - S) * (- B - S) + 2 * B * (- B - S) + V * C0)
      with (S * S - B * B + V * C0) by ring. rewrite HS2; ring.
  - unfold tp; apply Rdiv_lt_0_compat; lra.
  - apply (Rmult_lt_reg_l V); auto. rewrite Htm; lra.
  - intro H1. apply (Rmult_lt_reg_l V); auto. rewrite Htp, Rmult_1_r.
    assert (0 < V + B) by lra.
    assert (S < V + B); [|lra].
    apply sq_lt_sq; [lra|]. rewrite HS2.
    assert (0 < V * (V + 2 * B + C0)) by (apply Rmult_lt_0_compat; auto).
    replace ((V + B) * (V + B)) with (B * B + V * (V + 2 * B + C0) - V * C0) by ring.
    lra.
Qed.

(** squared distance along a parametrized line *)
Lemma sq_lp : forall p v o t,
  sq (lp p v t) o = (px v * px v + py v * py v) * t * t
                    + 2 * ((px p - px o) * px v + (py p - py o) * py v) * t + sq p o.
Proof. intros; unfold sq, lp, px, py; simpl; ring. Qed.

Lemma vnz_pos : forall v, vnz v -> 0 < px v * px v + py v * py v.
Proof. intros v [H|H]; nra. Qed.
