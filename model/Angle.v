(** * Angle.v: the angle between two plane vectors, via acos

    Part of the analytic model (see model/README.md).  Pure real
    geometry on vectors (elements of [Pt]); no reference to System E.
    The key facts are
    - [cos_vang], [sin_vang]: cos and sin of the angle are the normalised
      dot and |cross| products;
    - [vang_zero]: the angle is 0 iff the vectors point the same way;
    - [vang_add]: angle addition, "the angle p q is the sum of p r and
      r q iff r lies strictly inside the (convex) angle p q", proved once
      by the cosine/sine addition formulas and the identities
      (p.r)(r.q) - (p x r)(r x q) = (p.q)|r|^2,
      (p x r)(r.q) + (p.r)(r x q) = (p x q)|r|^2
      (real and imaginary parts of conj(p) r conj(r) q = conj(p) q |r|^2);
    - [vang_lt]: the comparison needed for Euclid's parallel postulate. *)

From Coq Require Import Reals Lra Psatz.
From SystemEModel Require Import Geom.
Open Scope R_scope.

Definition dotv (p q : Pt) : R := px p * px q + py p * py q.
Definition crv (p q : Pt) : R := px p * py q - py p * px q.
Definition nrm (p : Pt) : R := dotv p p.
Definition nv (p : Pt) : R := sqrt (nrm p).
Definition vang (p q : Pt) : R := acos (dotv p q / (nv p * nv q)).

Definition scl (k : R) (p : Pt) : Pt := (k * px p, k * py p).
Definition vneg (p : Pt) : Pt := (- px p, - py p).

Lemma nrm_nonneg : forall p, 0 <= nrm p.
Proof. intros; unfold nrm, dotv; nra. Qed.

Lemma nrm_pos : forall p, vnz p -> 0 < nrm p.
Proof. intros; unfold nrm, dotv; apply vnz_pos; auto. Qed.

Lemma nv_sq : forall p, nv p * nv p = nrm p.
Proof. intros; unfold nv; apply sqrt_sqrt, nrm_nonneg. Qed.

Lemma nv_pos : forall p, vnz p -> 0 < nv p.
Proof. intros; unfold nv; apply sqrt_lt_R0, nrm_pos; auto. Qed.

Lemma lagrange : forall p q,
  dotv p q * dotv p q + crv p q * crv p q = nrm p * nrm q.
Proof. intros; unfold nrm, dotv, crv; ring. Qed.

Lemma vden : forall p q, vnz p -> vnz q ->
  0 < nv p * nv q /\ (nv p * nv q) * (nv p * nv q) = nrm p * nrm q.
Proof.
  intros p q Hp Hq. pose proof (nv_pos p Hp); pose proof (nv_pos q Hq).
  split; [nra|]. rewrite <- (nv_sq p), <- (nv_sq q); ring.
Qed.

Lemma vcos_bound : forall p q, vnz p -> vnz q ->
  -1 <= dotv p q / (nv p * nv q) <= 1.
Proof.
  intros p q Hp Hq. destruct (vden p q Hp Hq) as [HD HD2].
  set (D := nv p * nv q) in *. pose proof (lagrange p q).
  pose proof (Rle_0_sqr (crv p q)); unfold Rsqr in *.
  assert (Hd : dotv p q * dotv p q <= D * D) by lra.
  assert (E : dotv p q / D * D = dotv p q) by (field; repeat split; lra).
  assert (-D <= dotv p q <= D) by (split; nra).
  split; nra.
Qed.

Lemma vang_bound : forall p q, 0 <= vang p q <= PI.
Proof. intros; apply acos_bound. Qed.

Lemma cos_vang : forall p q, vnz p -> vnz q ->
  cos (vang p q) = dotv p q / (nv p * nv q).
Proof. intros; unfold vang; apply cos_acos, vcos_bound; auto. Qed.

Lemma sin_vang : forall p q, vnz p -> vnz q ->
  sin (vang p q) = Rabs (crv p q) / (nv p * nv q).
Proof.
  intros p q Hp Hq. unfold vang. rewrite sin_acos by (apply vcos_bound; auto).
  destruct (vden p q Hp Hq) as [HD HD2].
  set (D := nv p * nv q) in *.
  rewrite <- (sqrt_Rsqr (Rabs (crv p q) / D)).
  2:{ apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; auto]. }
  f_equal. unfold Rsqr. pose proof (lagrange p q).
  replace (Rabs (crv p q) / D * (Rabs (crv p q) / D))
    with ((Rabs (crv p q) * Rabs (crv p q)) / (D * D)) by (field; repeat split; lra).
  rewrite <- Rabs_mult, Rabs_right by (apply Rle_ge; nra).
  rewrite <- HD2 in H.
  replace (crv p q * crv p q) with (D * D - dotv p q * dotv p q) by lra.
  field; lra.
Qed.

Lemma vang_unique : forall p q x, 0 <= x <= PI ->
  cos x = dotv p q / (nv p * nv q) -> vang p q = x.
Proof. intros p q x Hx E; unfold vang; rewrite <- E; apply acos_cos; auto. Qed.

Lemma vang_sym : forall p q, vang p q = vang q p.
Proof. intros; unfold vang, dotv; f_equal; f_equal; ring. Qed.

Lemma nrm_scl : forall k p, nrm (scl k p) = (k * k) * nrm p.
Proof. intros; unfold nrm, dotv, scl, px, py; simpl; ring. Qed.

Lemma nv_scl : forall k p, 0 <= k -> nv (scl k p) = k * nv p.
Proof.
  intros k p Hk; unfold nv; rewrite nrm_scl, sqrt_mult, sqrt_square; auto.
  - apply Rmult_le_pos; auto.
  - apply nrm_nonneg.
Qed.

Lemma vnz_scl : forall k p, k <> 0 -> vnz p -> vnz (scl k p).
Proof.
  intros k p Hk [H|H]; unfold vnz, scl, px, py in *; simpl; [left|right];
    apply Rmult_integral_contrapositive; auto.
Qed.

Lemma vang_scl_l : forall k p q, 0 < k -> vnz p -> vnz q -> vang (scl k p) q = vang p q.
Proof.
  intros k p q Hk Hp Hq. unfold vang. rewrite nv_scl by lra.
  pose proof (nv_pos p Hp); pose proof (nv_pos q Hq).
  f_equal. unfold dotv, scl, px, py; simpl. field. repeat split; lra.
Qed.

Lemma vang_scl_r : forall k p q, 0 < k -> vnz p -> vnz q -> vang p (scl k q) = vang p q.
Proof. intros; rewrite vang_sym, vang_scl_l, vang_sym; auto. Qed.

Lemma nv_neg : forall p, nv (vneg p) = nv p.
Proof. intros; unfold nv, nrm, dotv, vneg, px, py; simpl; f_equal; ring. Qed.

Lemma vnz_neg : forall p, vnz p -> vnz (vneg p).
Proof. intros p [H|H]; unfold vnz, vneg, px, py in *; simpl; [left|right]; lra. Qed.

Lemma vang_neg_r : forall p q, vang p (vneg q) = PI - vang p q.
Proof.
  intros; unfold vang; rewrite nv_neg, <- acos_opp; f_equal.
  unfold dotv, vneg, px, py; simpl. unfold Rdiv; ring.
Qed.

Lemma vang_neg_l : forall p q, vang (vneg p) q = PI - vang p q.
Proof. intros; rewrite vang_sym, vang_neg_r, vang_sym; reflexivity. Qed.

(** the angle is zero iff the vectors are positively parallel *)
Lemma vang_zero : forall p q, vnz p -> vnz q ->
  (vang p q = 0 <-> crv p q = 0 /\ 0 < dotv p q).
Proof.
  intros p q Hp Hq. destruct (vden p q Hp Hq) as [HD HD2]. pose proof (nv_pos p Hp); pose proof (nv_pos q Hq).
  pose proof (lagrange p q) as HL. split.
  - intro E. pose proof (cos_vang p q Hp Hq) as C. rewrite E, cos_0 in C.
    assert (Ed : dotv p q = dotv p q / (nv p * nv q) * (nv p * nv q)) by (field; repeat split; lra).
    rewrite <- C, Rmult_1_l in Ed.
    split; [|lra]. rewrite Ed, HD2 in HL. nra.
  - intros [Hc Hd]. rewrite Hc in HL.
    assert (Ed : dotv p q = nv p * nv q) by nra.
    unfold vang; rewrite Ed. replace (nv p * nv q / (nv p * nv q)) with 1 by (field; repeat split; lra).
    apply acos_1.
Qed.

(** ** angle addition *)

Lemma ident_cos : forall p q r,
  dotv p r * dotv r q - crv p r * crv r q = dotv p q * nrm r.
Proof. intros; unfold nrm, dotv, crv; ring. Qed.

Lemma ident_sin : forall p q r,
  crv p r * dotv r q + dotv p r * crv r q = crv p q * nrm r.
Proof. intros; unfold nrm, dotv, crv; ring. Qed.

Lemma Rabs_sgn : forall x, x <> 0 -> exists s, (s = 1 \/ s = -1) /\ Rabs x = s * x.
Proof.
  intros x Hx. destruct (Rle_dec 0 x).
  - exists 1; split; auto. rewrite Rabs_right; lra.
  - exists (-1); split; auto. rewrite Rabs_left; lra.
Qed.

(** the cos and sin of a sum of two vector angles, times the denominators *)
Lemma vang_sum_cs : forall p q r, vnz p -> vnz q -> vnz r ->
  let x := vang p r + vang r q in
  cos x * (nv p * nv q * nrm r) = dotv p r * dotv r q - Rabs (crv p r) * Rabs (crv r q) /\
  sin x * (nv p * nv q * nrm r) = Rabs (crv p r) * dotv r q + dotv p r * Rabs (crv r q).
Proof.
  intros p q r Hp Hq Hr x. unfold x.
  rewrite cos_plus, sin_plus, !cos_vang, !sin_vang by auto.
  pose proof (nv_pos p Hp); pose proof (nv_pos q Hq); pose proof (nv_pos r Hr).
  rewrite <- (nv_sq r). split; field; repeat split; lra.
Qed.

Lemma vang_target_cs : forall p q r, vnz p -> vnz q -> vnz r ->
  cos (vang p q) * (nv p * nv q * nrm r) = dotv p q * nrm r /\
  sin (vang p q) * (nv p * nv q * nrm r) = Rabs (crv p q) * nrm r.
Proof.
  intros p q r Hp Hq Hr. rewrite cos_vang, sin_vang by auto.
  pose proof (nv_pos p Hp); pose proof (nv_pos q Hq).
  split; field; lra.
Qed.

Lemma vang_add : forall p q r, vnz p -> vnz q -> vnz r ->
  crv p r <> 0 -> crv r q <> 0 -> crv p q <> 0 ->
  (vang p q = vang p r + vang r q <->
   0 < crv p r * crv r q /\ 0 < crv p r * crv p q).
Proof.
  intros p q r Hp Hq Hr H1 H2 H3.
  destruct (vang_sum_cs p q r Hp Hq Hr) as [Cx Sx].
  destruct (vang_target_cs p q r Hp Hq Hr) as [Ct St].
  pose proof (ident_cos p q r); pose proof (ident_sin p q r).
  pose proof (nv_pos p Hp); pose proof (nv_pos q Hq); pose proof (nrm_pos r Hr).
  assert (HD : 0 < nv p * nv q * nrm r) by (apply Rmult_lt_0_compat; [nra|lra]).
  destruct (Rabs_sgn _ H1) as [s1 [Hs1 E1]].
  destruct (Rabs_sgn _ H2) as [s2 [Hs2 E2]].
  destruct (Rabs_sgn _ H3) as [s3 [Hs3 E3]].
  rewrite E1, E2 in Cx, Sx. rewrite E3 in St.
  pose proof (Rabs_pos (crv p r)); pose proof (Rabs_pos (crv r q)).
  pose proof (Rabs_pos_lt _ H1); pose proof (Rabs_pos_lt _ H2); pose proof (Rabs_pos_lt _ H3).
  rewrite E1 in *; rewrite E2 in *; rewrite E3 in *.
  split.
  - intro E. rewrite E in Ct, St.
    (* cos: s1 s2 = 1 ;  sin: s3 = s1 *)
    assert (Ec : (s1 * s2 - 1) * (crv p r * crv r q) = 0) by nra.
    assert (Hs12 : s1 * s2 = 1).
    { destruct (Rmult_integral _ _ Ec) as [|Z]; [lra|].
      exfalso; apply Rmult_integral in Z; tauto. }
    assert (Hs21 : s2 = s1) by (destruct Hs1, Hs2; subst; lra).
    subst s2.
    assert (Es : (s3 - s1) * crv p q * nrm r = 0).
    { replace ((s3 - s1) * crv p q * nrm r) with
        (s3 * crv p q * nrm r - s1 * (crv p r * dotv r q + dotv p r * crv r q)) by
        (rewrite H0; ring). nra. }
    assert (Hs31 : s3 = s1).
    { destruct (Rmult_integral _ _ Es) as [Z|]; [|lra].
      destruct (Rmult_integral _ _ Z); [lra|contradiction]. }
    subst s3. split; destruct Hs1; subst s1; nra.
  - intros [P1 P2].
    assert (Hs21 : s2 = s1) by (destruct Hs1, Hs2; subst; nra).
    assert (Hs31 : s3 = s1) by (destruct Hs1, Hs3; subst; nra).
    subst s2 s3.
    set (x := vang p r + vang r q) in *.
    assert (Hc : cos x * (nv p * nv q * nrm r) = cos (vang p q) * (nv p * nv q * nrm r))
      by (rewrite Cx, Ct; destruct Hs1; subst s1; nra).
    assert (Hc' : cos x = cos (vang p q)) by (apply Rmult_eq_reg_r with (1 := Hc); lra).
    assert (Hsn : sin x * (nv p * nv q * nrm r) = s1 * crv p q * nrm r)
      by (rewrite Sx; destruct Hs1; subst s1; nra).
    assert (Hsp : 0 < sin x).
    { assert (0 < s1 * crv p q * nrm r) by (apply Rmult_lt_0_compat; lra).
      apply (Rmult_lt_reg_r (nv p * nv q * nrm r)); auto. lra. }
    destruct (vang_bound p r); destruct (vang_bound r q).
    assert (Hx : 0 <= x <= PI).
    { split; [unfold x; lra|].
      destruct (Rle_dec x PI) as [|Hn]; auto. exfalso.
      destruct (Rlt_le_dec x (2 * PI)).
      - pose proof (sin_lt_0 x); lra.
      - assert (X2 : x = 2 * PI) by (unfold x in *; lra).
        rewrite X2, sin_2PI in Hsp; lra. }
    rewrite <- (acos_cos x Hx), Hc'. symmetry; apply acos_cos, vang_bound.
Qed.

(** ** a comparison of angles, for the parallel postulate *)

Lemma trig_cmp : forall cu su cw sw, cw < cu -> 0 < su -> 0 < sw ->
  cu * cu + su * su = 1 -> cw * cw + sw * sw = 1 -> cw * su < cu * sw.
Proof.
  intros cu su cw sw H Hsu Hsw Eu Ew.
  destruct (Rle_dec 0 cw).
  - assert (su < sw) by nra. nra.
  - destruct (Rle_dec 0 cu).
    + nra.
    + assert (sw < su) by nra. nra.
Qed.

Lemma ident_three : forall u v w,
  nrm v * crv u w = dotv u v * crv v w - crv v u * dotv v w.
Proof. intros; unfold nrm, dotv, crv; ring. Qed.

(** if u makes a smaller angle with v than w does, and u, w are on the
    same side of v, then w is turned from u the same way as from v *)
Lemma vang_lt : forall u v w, vnz u -> vnz v -> vnz w ->
  0 < crv v u * crv v w -> vang u v < vang v w -> 0 < crv u w * crv v w.
Proof.
  intros u v w Hu Hv Hw Hs Hlt.
  destruct (vang_bound u v); destruct (vang_bound v w).
  assert (Hc : cos (vang v w) < cos (vang u v)) by (apply cos_decreasing_1; lra).
  rewrite !cos_vang in Hc by auto.
  pose proof (sin2_cos2 (vang u v)) as Pu; pose proof (sin2_cos2 (vang v w)) as Pw.
  rewrite cos_vang, sin_vang in Pu, Pw by auto. unfold Rsqr in Pu, Pw.
  pose proof (nv_pos u Hu); pose proof (nv_pos v Hv); pose proof (nv_pos w Hw).
  assert (Hx : crv u v <> 0) by (intro E; replace (crv v u) with (- crv u v) in Hs
                                   by (unfold crv; ring); rewrite E in Hs; lra).
  assert (Hy : crv v w <> 0) by (intro E; rewrite E in Hs; lra).
  pose proof (Rabs_pos_lt _ Hx); pose proof (Rabs_pos_lt _ Hy).
  assert (Tm : dotv v w / (nv v * nv w) * (Rabs (crv u v) / (nv u * nv v)) <
               dotv u v / (nv u * nv v) * (Rabs (crv v w) / (nv v * nv w))).
  { apply trig_cmp; [exact Hc | apply Rdiv_lt_0_compat; nra | apply Rdiv_lt_0_compat; nra | lra | lra]. }
  assert (Tn : dotv v w * Rabs (crv u v) < dotv u v * Rabs (crv v w)).
  { assert (0 < nv u * nv v * (nv v * nv w)) by (apply Rmult_lt_0_compat; nra).
    apply (Rmult_lt_compat_r (nv u * nv v * (nv v * nv w))) in Tm; auto.
    replace (dotv v w / (nv v * nv w) * (Rabs (crv u v) / (nv u * nv v)) *
             (nv u * nv v * (nv v * nv w))) with (dotv v w * Rabs (crv u v)) in Tm
      by (field; repeat split; lra).
    replace (dotv u v / (nv u * nv v) * (Rabs (crv v w) / (nv v * nv w)) *
             (nv u * nv v * (nv v * nv w))) with (dotv u v * Rabs (crv v w)) in Tm
      by (field; repeat split; lra).
    exact Tm. }
  pose proof (ident_three u v w) as I. pose proof (nrm_pos v Hv).
  replace (crv v u) with (- crv u v) in Hs, I by (unfold crv; ring).
  destruct (Rle_dec 0 (crv v w)).
  - rewrite (Rabs_right (crv v w)) in Tn by lra.
    assert (crv u v < 0) by nra.
    rewrite (Rabs_left (crv u v)) in Tn by lra. nra.
  - rewrite (Rabs_left (crv v w)) in Tn by lra.
    assert (0 < crv u v) by nra.
    rewrite (Rabs_right (crv u v)) in Tn by lra. nra.
Qed.
