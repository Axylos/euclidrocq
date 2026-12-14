(** * model/Arcs.v: the analytic model satisfies the arc axioms

    HANDOFF §6: every new axiom needs the model extended.  src/Arcs.v adds
    the class [SystemEArcs] (sort [Arc], [arc α b c p], [circumference α],
    rules A1–A6 of docs/ARCS.md §6.1).  Here it is instantiated over the
    R² model of model/R2.v, with arcs measured by CENTRAL ANGLE (ARCS.md
    §7.1):
    - Arc := NN (the nonnegative reals, as Segment, Angle and Area);
    - circumference α := 2π (for every circle);
    - arc α b c p := with o the centre, u = b - o, v = c - o and
      θ = ∠(u, v) ∈ [0, π] ([vang]):  2π - θ if the centre and p are
      strictly on the same side of the line bc (the sign of u × v times
      cr b c p is positive), else θ.  So: θ when the centre is on the
      other side, π for a diameter, 2π - θ for the major arc.
      Degenerate arguments get some value in [0, 2π]; only A1 constrains
      them, and it holds unconditionally.

    Proofs.
    - A1, A2, A4: by construction (A4: distinct points of a circle make a
      nonzero central angle).
    - A3: θ + (2π - θ) = 2π; for a diameter u × v = 0, so v = -u and
      θ = π on both sides.
    - A5: additivity of the counterclockwise angle [cang] ∈ [0, 2π)
      ([cang_add]).  Its cos and sin are the normalised dot and cross
      products, so cos/sin addition gives the sum modulo 2π; the
      orientation D = u×v + v×w + w×u of the three points equals
      R (sin a + sin b - sin (a+b)) = 4R sin(a/2) sin(b/2) sin((a+b)/2),
      whose sign shows a + b < 2π.
    - A6: the arc is a function of the three side lengths: the radius by
      4 D² R = |ab|² |be|² |ea|² (circumradius; uses the vanishing Gram
      determinant of three plane vectors), D² by Heron ([cr_sq_sides]),
      θ by the law of cosines at the centre, and the side of the centre
      by 2 (u × v) D = |ab|² (a - e)·(b - e) (the angle at e is acute iff
      the centre is on e's side).

    Print Assumptions SystemEArcs_consistent: exactly the four axioms of
    the base model (model/README.md): sig_not_dec, sig_forall_dec,
    functional_extensionality_dep, classic.

    Reals are allowed here only (model/ is never imported by src/). *)

From Coq Require Import Reals Lra Psatz.
From SystemE Require Import SystemE_Core Arcs.
From SystemEModel Require Import Geom Diag R2 Angle Transfer Consistency.
Open Scope R_scope.

(** ** The counterclockwise angle from u to v, in [0, 2π) *)

Definition cang (u v : Pt) : R :=
  if Rle_dec 0 (crv u v) then vang u v else 2 * PI - vang u v.

Lemma cang_cos : forall u v, vnz u -> vnz v ->
  cos (cang u v) = dotv u v / (nv u * nv v).
Proof.
  intros u v Hu Hv. unfold cang. destruct (Rle_dec 0 (crv u v)).
  - apply cos_vang; auto.
  - rewrite cos_minus, cos_2PI, sin_2PI, cos_vang by auto. ring.
Qed.

Lemma cang_sin : forall u v, vnz u -> vnz v ->
  sin (cang u v) = crv u v / (nv u * nv v).
Proof.
  intros u v Hu Hv. unfold cang. destruct (Rle_dec 0 (crv u v)) as [H|H].
  - rewrite sin_vang by auto. rewrite Rabs_right by lra. reflexivity.
  - rewrite sin_minus, cos_2PI, sin_2PI, sin_vang by auto.
    rewrite Rabs_left by lra. unfold Rdiv. ring.
Qed.

Lemma cang_range : forall u v, vnz u -> vnz v -> 0 <= cang u v < 2 * PI.
Proof.
  intros u v Hu Hv. pose proof PI_RGT_0. destruct (vang_bound u v).
  unfold cang. destruct (Rle_dec 0 (crv u v)) as [Hc|Hc].
  - lra.
  - assert (vang u v <> 0).
    { intro E. apply (vang_zero u v Hu Hv) in E. lra. }
    lra.
Qed.

(** two vectors of the same length at angle 0 are equal *)
Lemma cang_pos : forall u v, vnz u -> vnz v -> nrm u = nrm v -> u <> v ->
  0 < cang u v.
Proof.
  intros u v Hu Hv Hn Hne. pose proof PI_RGT_0. destruct (vang_bound u v).
  unfold cang. destruct (Rle_dec 0 (crv u v)) as [Hc0|Hc0]; [|lra].
  destruct (Req_dec (vang u v) 0) as [E|E]; [|lra].
  exfalso. apply (vang_zero u v Hu Hv) in E. destruct E as [Hc Hd].
  pose proof (lagrange u v) as HL. rewrite Hc, <- Hn in HL.
  assert (Hd2 : dotv u v = nrm u) by (pose proof (nrm_nonneg u); nra).
  apply Hne. destruct u as [x1 y1], v as [x2 y2].
  unfold nrm, dotv, px, py in *; simpl in *.
  assert (Z : (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) = 0) by nra.
  pose proof (Rle_0_sqr (x1 - x2)); pose proof (Rle_0_sqr (y1 - y2)); unfold Rsqr in *.
  f_equal; apply Rminus_diag_uniq, Rsqr_0_uniq; unfold Rsqr; lra.
Qed.

(** cos and sin determine an angle in [0, 2π) *)
Lemma trig_uniq : forall x y, 0 <= x < 2 * PI -> 0 <= y < 2 * PI ->
  cos x = cos y -> sin x = sin y -> x = y.
Proof.
  intros x y Hx Hy Ec Es. pose proof PI_RGT_0.
  destruct (Rle_dec x PI) as [Hxp|Hxp].
  - assert (Hyp : y <= PI).
    { destruct (Rle_dec y PI) as [|Hn]; auto.
      assert (sin y < 0) by (apply sin_lt_0; lra).
      assert (0 <= sin x) by (apply sin_ge_0; lra). lra. }
    rewrite <- (acos_cos x), <- (acos_cos y), Ec; auto; lra.
  - assert (Hyp : PI < y).
    { destruct (Rle_dec y PI) as [Hn|Hn]; [|lra].
      assert (sin x < 0) by (apply sin_lt_0; lra).
      assert (0 <= sin y) by (apply sin_ge_0; lra). lra. }
    assert (Ec' : cos (x - PI) = cos (y - PI)) by (rewrite !cos_minus, Ec, Es; ring).
    assert (x - PI = y - PI).
    { rewrite <- (acos_cos (x - PI)), <- (acos_cos (y - PI)), Ec'; auto; lra. }
    lra.
Qed.

(** the sum of two ccw angles has the cos and sin of the composite one *)
Lemma cang_sum_cs : forall u v w, vnz u -> vnz v -> vnz w ->
  cos (cang v w + cang w u) = cos (cang v u) /\
  sin (cang v w + cang w u) = sin (cang v u).
Proof.
  intros u v w Hu Hv Hw.
  rewrite cos_plus, sin_plus, !cang_cos, !cang_sin by auto.
  pose proof (ident_cos v u w) as IC; pose proof (ident_sin v u w) as IS.
  pose proof (nv_pos u Hu); pose proof (nv_pos v Hv); pose proof (nv_pos w Hw).
  pose proof (nv_sq w) as W2.
  split.
  - replace (dotv v w / (nv v * nv w) * (dotv w u / (nv w * nv u)) -
             crv v w / (nv v * nv w) * (crv w u / (nv w * nv u)))
      with ((dotv v w * dotv w u - crv v w * crv w u) / (nv v * nv u * (nv w * nv w)))
      by (field; repeat split; lra).
    rewrite IC, <- W2. field. repeat split; lra.
  - replace (crv v w / (nv v * nv w) * (dotv w u / (nv w * nv u)) +
             dotv v w / (nv v * nv w) * (crv w u / (nv w * nv u)))
      with ((crv v w * dotv w u + dotv v w * crv w u) / (nv v * nv u * (nv w * nv w)))
      by (field; repeat split; lra).
    rewrite IS, <- W2. field. repeat split; lra.
Qed.

Lemma sin_double_ident : forall a b,
  sin (2 * a) + sin (2 * b) - sin (2 * (a + b)) = 4 * sin a * sin b * sin (a + b).
Proof.
  intros a b. rewrite !sin_2a, cos_plus, sin_plus.
  pose proof (sin2_cos2 a) as A; pose proof (sin2_cos2 b) as B. unfold Rsqr in *.
  set (sa := sin a) in *; set (ca := cos a) in *; set (sb := sin b) in *; set (cb := cos b) in *.
  replace (2 * sa * ca + 2 * sb * cb - 2 * (sa * cb + ca * sb) * (ca * cb - sa * sb))
    with (4 * sa * sb * (sa * cb + ca * sb) +
          2 * sa * ca * (1 - (sb * sb + cb * cb)) + 2 * sb * cb * (1 - (sa * sa + ca * ca)))
    by ring.
  rewrite A, B. ring.
Qed.

Lemma sin_half_ident : forall x y,
  sin x + sin y - sin (x + y) = 4 * sin (x / 2) * sin (y / 2) * sin ((x + y) / 2).
Proof.
  intros x y. pose proof (sin_double_ident (x / 2) (y / 2)) as E.
  replace (2 * (x / 2)) with x in E by field.
  replace (2 * (y / 2)) with y in E by field.
  replace (2 * (x / 2 + y / 2)) with (x + y) in E by field.
  replace ((x + y) / 2) with (x / 2 + y / 2) by field. exact E.
Qed.

(** KEY: for three distinct vectors of the same length (points of a circle
    about the origin) in counterclockwise order v, w, u (positive
    orientation D), the ccw angle from v to u is the sum through w. *)
Lemma cang_add : forall u v w, vnz u -> vnz v -> vnz w ->
  nrm v = nrm u -> nrm w = nrm u -> u <> w -> w <> v ->
  0 < crv u v + crv v w + crv w u ->
  cang v u = cang v w + cang w u.
Proof.
  intros u v w Hu Hv Hw Hvu Hwu Huw Hwv HD.
  pose proof PI_RGT_0.
  destruct (cang_sum_cs u v w Hu Hv Hw) as [Ec Es].
  pose proof (cang_range v w Hv Hw) as Ra. pose proof (cang_range w u Hw Hu) as Rb.
  pose proof (cang_range v u Hv Hu) as Rc.
  assert (Pa : 0 < cang v w) by (apply cang_pos; auto; congruence).
  assert (Pb : 0 < cang w u) by (apply cang_pos; auto; congruence).
  set (a := cang v w) in *; set (b := cang w u) in *.
  (* D / |u|^2 = sin a + sin b - sin (a + b) *)
  pose proof (nrm_pos u Hu) as Hr.
  assert (Nv : nv v = nv u) by (unfold nv; rewrite Hvu; reflexivity).
  assert (Nw : nv w = nv u) by (unfold nv; rewrite Hwu; reflexivity).
  pose proof (nv_sq u) as Nu.
  assert (Sa : sin a = crv v w / nrm u)
    by (unfold a; rewrite cang_sin, Nv, Nw, Nu by auto; reflexivity).
  assert (Sb : sin b = crv w u / nrm u)
    by (unfold b; rewrite cang_sin, Nw, Nu by auto; reflexivity).
  assert (Sc : sin (a + b) = - crv u v / nrm u).
  { rewrite Es, cang_sin, Nv, Nu by auto. unfold crv; field; lra. }
  assert (Hpos : 0 < sin a + sin b - sin (a + b)).
  { rewrite Sa, Sb, Sc.
    replace (crv v w / nrm u + crv w u / nrm u - - crv u v / nrm u)
      with ((crv u v + crv v w + crv w u) / nrm u) by (field; lra).
    apply Rdiv_lt_0_compat; lra. }
  rewrite sin_half_ident in Hpos.
  assert (0 < sin (a / 2)) by (apply sin_gt_0; lra).
  assert (0 < sin (b / 2)) by (apply sin_gt_0; lra).
  assert (Hs : 0 < sin ((a + b) / 2)).
  { assert (0 < 4 * sin (a / 2) * sin (b / 2)) by nra. nra. }
  assert (Hab : a + b < 2 * PI).
  { destruct (Rlt_le_dec (a + b) (2 * PI)) as [|Hn]; auto.
    assert (sin ((a + b) / 2) <= 0) by (apply sin_le_0; lra). lra. }
  symmetry. apply trig_uniq; auto; lra.
Qed.

(** ** Arcs of a chord, by sign *)

(** [sarc u v s]: the ccw measure of the arc from u to v (vectors from the
    centre) on the side marked by the sign of s: the major arc 2π - θ if
    s has the sign of u × v (the centre is on the marked side), else θ. *)
Definition sarc (u v : Pt) (s : R) : R :=
  if Rlt_dec 0 (crv u v * s) then 2 * PI - vang u v else vang u v.

Lemma sarc_nonneg : forall u v s, 0 <= sarc u v s.
Proof.
  intros; unfold sarc; pose proof PI_RGT_0; destruct (vang_bound u v).
  destruct (Rlt_dec _ _); lra.
Qed.

Lemma sarc_sign : forall u v s t, 0 < s * t -> sarc u v s = sarc u v t.
Proof.
  intros u v s t H; unfold sarc.
  destruct (Rlt_dec 0 (crv u v * s)), (Rlt_dec 0 (crv u v * t)); auto; exfalso.
  - assert (0 < (crv u v * s) * (s * t)) by (apply Rmult_lt_0_compat; auto).
    assert (0 < s * s) by nra. nra.
  - assert (0 < (crv u v * t) * (s * t)) by (apply Rmult_lt_0_compat; auto).
    assert (0 < t * t) by nra. nra.
Qed.

Lemma sarc_symm : forall u v s, sarc v u (- s) = sarc u v s.
Proof.
  intros; unfold sarc. rewrite vang_sym.
  replace (crv v u * - s) with (crv u v * s) by (unfold crv; ring). reflexivity.
Qed.

Lemma sarc_pos_cang : forall u v s, 0 < s -> sarc u v s = cang v u.
Proof.
  intros u v s Hs; unfold sarc, cang. rewrite vang_sym.
  replace (crv v u) with (- crv u v) by (unfold crv; ring).
  destruct (Rlt_dec 0 (crv u v * s)), (Rle_dec 0 (- crv u v)); auto; exfalso; nra.
Qed.

Lemma sarc_neg_cang : forall u v s, s < 0 -> sarc u v s = cang u v.
Proof.
  intros u v s Hs; unfold sarc, cang.
  destruct (Rlt_dec 0 (crv u v * s)), (Rle_dec 0 (crv u v)); auto; exfalso; nra.
Qed.

Definition D3 (u v w : Pt) : R := crv u v + crv v w + crv w u.

(** A5 on vectors: w on the arc uv marked by the orientation D *)
Lemma sarc_add : forall u v w, vnz u -> vnz v -> vnz w ->
  nrm v = nrm u -> nrm w = nrm u -> u <> w -> w <> v -> D3 u v w <> 0 ->
  sarc u v (D3 u v w) = sarc u w (D3 u v w) + sarc w v (D3 u v w).
Proof.
  intros u v w Hu Hv Hw Hvu Hwu Huw Hwv HD. unfold D3 in *.
  destruct (Rlt_le_dec 0 (crv u v + crv v w + crv w u)) as [P|N].
  - rewrite !sarc_pos_cang by auto.
    rewrite (cang_add u v w) by auto. ring.
  - assert (N' : crv u v + crv v w + crv w u < 0) by lra.
    rewrite !sarc_neg_cang by auto.
    apply cang_add; auto; try congruence.
    unfold crv in *; lra.
Qed.

(** two distinct vectors of equal length: θ > 0 *)
Lemma vang_pos_eq : forall u v, vnz u -> vnz v -> nrm u = nrm v -> u <> v ->
  0 < vang u v.
Proof.
  intros u v Hu Hv Hn Hne. destruct (vang_bound u v).
  destruct (Req_dec (vang u v) 0) as [E|E]; [|lra].
  exfalso. apply (vang_zero u v Hu Hv) in E. destruct E as [Hc Hd].
  pose proof (lagrange u v) as HL. rewrite Hc, <- Hn in HL.
  assert (Hd2 : dotv u v = nrm u) by (pose proof (nrm_nonneg u); nra).
  apply Hne. destruct u as [x1 y1], v as [x2 y2].
  unfold nrm, dotv, px, py in *; simpl in *.
  assert (Z : (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) = 0) by nra.
  pose proof (Rle_0_sqr (x1 - x2)); pose proof (Rle_0_sqr (y1 - y2)); unfold Rsqr in *.
  f_equal; apply Rminus_diag_uniq, Rsqr_0_uniq; unfold Rsqr; lra.
Qed.

Lemma sarc_pos : forall u v s, vnz u -> vnz v -> nrm u = nrm v -> u <> v ->
  0 < sarc u v s.
Proof.
  intros u v s Hu Hv Hn Hne. pose proof (vang_pos_eq u v Hu Hv Hn Hne).
  pose proof PI_RGT_0; destruct (vang_bound u v).
  unfold sarc; destruct (Rlt_dec _ _); lra.
Qed.

(** two distinct collinear vectors of equal length are opposite: θ = π *)
Lemma vang_antipodal : forall u v, vnz u -> vnz v -> nrm u = nrm v -> u <> v ->
  crv u v = 0 -> vang u v = PI.
Proof.
  intros u v Hu Hv Hn Hne Hc.
  pose proof (lagrange u v) as HL. rewrite Hc, <- Hn in HL.
  pose proof (nrm_pos u Hu).
  assert (Hd : dotv u v = nrm u \/ dotv u v = - nrm u).
  { assert ((dotv u v - nrm u) * (dotv u v + nrm u) = 0) by nra.
    destruct (Rmult_integral _ _ H0); [left|right]; lra. }
  destruct Hd as [Hd|Hd].
  - exfalso. assert (0 < vang u v) by (apply vang_pos_eq; auto).
    assert (vang u v = 0); [|lra].
    apply vang_zero; auto. split; auto. lra.
  - assert (Ev : v = vneg u).
    { destruct u as [x1 y1], v as [x2 y2].
      unfold vneg, nrm, dotv, px, py in *; simpl in *.
      assert (Z : (x1 + x2) * (x1 + x2) + (y1 + y2) * (y1 + y2) = 0) by nra.
      pose proof (Rle_0_sqr (x1 + x2)); pose proof (Rle_0_sqr (y1 + y2)); unfold Rsqr in *.
      assert (x1 + x2 = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra).
      assert (y1 + y2 = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra).
      f_equal; lra. }
    subst v. rewrite vang_neg_r.
    replace (vang u u) with 0; [lra|].
    symmetry; apply vang_zero; auto. split; [unfold crv; ring|].
    pose proof (nrm_pos u Hu). unfold nrm in *. lra.
Qed.

(** ** Polynomial facts about three points of a circle *)

Lemma binet : forall x y z t, crv x y * crv z t = dotv x z * dotv y t - dotv x t * dotv y z.
Proof. intros; unfold crv, dotv; ring. Qed.

(** circumradius: 4 D^2 R = |u-v|^2 |v-w|^2 |w-u|^2 *)
Lemma circumradius : forall u v w R, nrm u = R -> nrm v = R -> nrm w = R ->
  4 * (D3 u v w * D3 u v w) * R =
  nrm (vsub u v) * nrm (vsub v w) * nrm (vsub w u).
Proof.
  intros u v w R Hu Hv Hw.
  assert (G : nrm u * nrm v * nrm w + 2 * dotv u v * dotv v w * dotv w u
              - nrm u * dotv v w * dotv v w - nrm v * dotv w u * dotv w u
              - nrm w * dotv u v * dotv u v = 0)
    by (unfold nrm, dotv; ring).
  assert (E1 : D3 u v w * D3 u v w =
     nrm u * nrm v - dotv u v * dotv u v + nrm v * nrm w - dotv v w * dotv v w
     + nrm w * nrm u - dotv w u * dotv w u
     + 2 * (dotv u v * dotv v w - dotv w u * nrm v)
     + 2 * (dotv v w * dotv w u - dotv u v * nrm w)
     + 2 * (dotv w u * dotv u v - dotv v w * nrm u))
    by (unfold D3, nrm, dotv, crv; ring).
  assert (S1 : nrm (vsub u v) = nrm u + nrm v - 2 * dotv u v)
    by (unfold nrm, dotv, vsub, px, py; simpl; ring).
  assert (S2 : nrm (vsub v w) = nrm v + nrm w - 2 * dotv v w)
    by (unfold nrm, dotv, vsub, px, py; simpl; ring).
  assert (S3 : nrm (vsub w u) = nrm w + nrm u - 2 * dotv w u)
    by (unfold nrm, dotv, vsub, px, py; simpl; ring).
  rewrite E1, S1, S2, S3. rewrite Hu, Hv, Hw in *.
  set (p := dotv u v) in *; set (q := dotv v w) in *; set (s := dotv w u) in *.
  replace (4 * (R * R - p * p + R * R - q * q + R * R - s * s + 2 * (p * q - s * R) +
               2 * (q * s - p * R) + 2 * (s * p - q * R)) * R)
    with ((R + R - 2 * p) * (R + R - 2 * q) * (R + R - 2 * s) +
          4 * (R * R * R + 2 * p * q * s - R * q * q - R * s * s - R * p * p)) by ring.
  rewrite G. ring.
Qed.

(** the side of the centre: 2 (u x v) D = |u-v|^2 (u-w).(v-w) *)
Lemma centre_side : forall u v w R, nrm u = R -> nrm v = R -> nrm w = R ->
  2 * crv u v * D3 u v w = nrm (vsub u v) * dotv (vsub u w) (vsub v w).
Proof.
  intros u v w R Hu Hv Hw.
  assert (E1 : 2 * crv u v * D3 u v w =
     2 * (nrm u * nrm v - dotv u v * dotv u v + (dotv u v * dotv v w - dotv w u * nrm v)
          + (dotv w u * dotv u v - nrm u * dotv v w)))
    by (unfold D3, nrm, dotv, crv; ring).
  assert (S1 : nrm (vsub u v) = nrm u + nrm v - 2 * dotv u v)
    by (unfold nrm, dotv, vsub, px, py; simpl; ring).
  assert (S2 : dotv (vsub u w) (vsub v w) = dotv u v - dotv w u - dotv v w + nrm w)
    by (unfold nrm, dotv, vsub, px, py; simpl; ring).
  rewrite E1, S1, S2, Hu, Hv, Hw. ring.
Qed.

(** ** The model's arc function *)

Definition arc_r (C : Cir) (b c p : Pt) : R :=
  sarc (vsub b (cen C)) (vsub c (cen C)) (cr b c p).

Lemma two_pi_nonneg : 0 <= 2 * PI.
Proof. pose proof PI_RGT_0; lra. Qed.

#[export] Instance R2_arc_sig : @EArcSig R2_sig := {
  Arc := NN;
  arc_magnitude := NN_magnitude;
  arc := fun C b c p => mkNN (arc_r C b c p) (sarc_nonneg _ _ _);
  circumference := fun _ => mkNN (2 * PI) two_pi_nonneg
}.

Lemma val_arc : forall C b c p, val (@arc R2_sig R2_arc_sig C b c p) = arc_r C b c p.
Proof. reflexivity. Qed.

Lemma val_circ : forall C, val (@circumference R2_sig R2_arc_sig C) = 2 * PI.
Proof. reflexivity. Qed.

(** ** Bridges *)

Lemma cr_D3 : forall o b c e,
  cr b c e = D3 (vsub b o) (vsub c o) (vsub e o).
Proof. intros; unfold cr, D3, crv, vsub, px, py; simpl; ring. Qed.

Lemma onc_nrm : forall b C, onc b C -> nrm (vsub b (cen C)) = r2 C.
Proof. intros b C H; rewrite <- H; unfold nrm, dotv, sq, vsub, px, py; simpl; ring. Qed.

Lemma onc_vnz : forall b C, onc b C -> vnz (vsub b (cen C)).
Proof.
  intros b C H. apply vsub_nz. intro E. unfold onc in H. rewrite <- E, sq_refl in H.
  pose proof (r2_pos C); lra.
Qed.

Lemma vsub_inj : forall b c o, b <> c -> vsub b o <> vsub c o.
Proof.
  intros b c o H E; apply H. destruct b as [b1 b2], c as [c1 c2], o as [o1 o2].
  unfold vsub, px, py in E; simpl in E. injection E; intros. f_equal; lra.
Qed.

Lemma nrm_vsub_sq : forall a b o, nrm (vsub (vsub a o) (vsub b o)) = sq a b.
Proof. intros; unfold nrm, dotv, sq, vsub, px, py; simpl; ring. Qed.

(** ** A1–A6 in the model *)

Lemma m_arc_symm : forall (C : Cir) (b c p : Pt),
  @arc R2_sig R2_arc_sig C b c p = arc C c b p.
Proof.
  intros. apply NN_eq; rewrite !val_arc; unfold arc_r.
  rewrite <- (sarc_symm (vsub b (cen C))). f_equal. unfold cr; ring.
Qed.

Lemma m_arc_same_side : forall C b c p q L,
  @chord R2_sig C b c L -> ssd p q L -> @arc R2_sig R2_arc_sig C b c p = arc C b c q.
Proof.
  intros C b c p q L [Hb [Hc [Hbc [HbL HcL]]]] Hpq.
  apply NN_eq; rewrite !val_arc; unfold arc_r.
  apply sarc_sign. apply (ssd_cross b c L p q); auto.
Qed.

Lemma m_arc_complement : forall C b c p q L,
  @chord R2_sig C b c L -> @opposite_sides R2_sig p q L ->
  madd (@arc R2_sig R2_arc_sig C b c p) (arc C b c q) = circumference C.
Proof.
  intros C b c p q L [Hb [Hc [Hbc [HbL HcL]]]] [Hp [Hq Hpq]].
  apply NN_eq; change (arc_r C b c p + arc_r C b c q = 2 * PI); unfold arc_r.
  assert (Pp : cr b c p <> 0) by (intro Z; apply Hp; apply (onl_cross b c L p); auto).
  assert (Pq : cr b c q <> 0) by (intro Z; apply Hq; apply (onl_cross b c L q); auto).
  assert (Npq : cr b c p * cr b c q < 0).
  { destruct (Rlt_le_dec 0 (cr b c p * cr b c q)) as [P|P].
    - exfalso; apply Hpq. apply (ssd_cross b c L p q); auto.
    - destruct (Req_dec (cr b c p * cr b c q) 0) as [Z|]; [|lra].
      apply Rmult_integral in Z; tauto. }
  set (u := vsub b (cen C)); set (v := vsub c (cen C)).
  unfold sarc.
  destruct (Rlt_dec 0 (crv u v * cr b c p)) as [H1|H1];
  destruct (Rlt_dec 0 (crv u v * cr b c q)) as [H2|H2].
  - exfalso. assert (0 < (crv u v * cr b c p) * (crv u v * cr b c q))
      by (apply Rmult_lt_0_compat; auto). nra.
  - ring.
  - ring.
  - assert (Z : crv u v = 0).
    { destruct (Req_dec (crv u v) 0) as [|Hn]; auto. exfalso.
      assert (0 < crv u v * crv u v) by (apply sqr_pos_nz; auto). nra. }
    rewrite (vang_antipodal u v); try ring; auto.
    + apply onc_vnz; auto.
    + apply onc_vnz; auto.
    + unfold u, v; rewrite !onc_nrm; auto.
    + apply vsub_inj; auto.
Qed.

Lemma m_arc_pos : forall C b c p L,
  @chord R2_sig C b c L -> ~ onl p L -> mlt mzero (@arc R2_sig R2_arc_sig C b c p).
Proof.
  intros C b c p L [Hb [Hc [Hbc [HbL HcL]]]] Hp.
  change (0 < arc_r C b c p); unfold arc_r.
  apply sarc_pos; try apply onc_vnz; auto.
  - rewrite !onc_nrm; auto.
  - apply vsub_inj; auto.
Qed.

(** side facts in cross-product form *)
Lemma opp_cross : forall a b L q c, onl a L -> onl b L -> a <> b ->
  @opposite_sides R2_sig q c L -> cr a b q * cr a b c < 0.
Proof.
  intros a b L q c Ha Hb Hab [Hq [Hc Hqc]].
  assert (Pq : cr a b q <> 0) by (intro Z; apply Hq; apply (onl_cross a b L q); auto).
  assert (Pc : cr a b c <> 0) by (intro Z; apply Hc; apply (onl_cross a b L c); auto).
  destruct (Rlt_le_dec 0 (cr a b q * cr a b c)) as [P|P].
  - exfalso; apply Hqc. apply (ssd_cross a b L q c); auto.
  - destruct (Req_dec (cr a b q * cr a b c) 0) as [Z|]; [|lra].
    apply Rmult_integral in Z; tauto.
Qed.

Lemma m_arc_sum : forall C b c e p q r L M N,
  @chord R2_sig C b c L -> @chord R2_sig C b e M -> @chord R2_sig C e c N ->
  ssd e p L -> @opposite_sides R2_sig q c M -> @opposite_sides R2_sig r b N ->
  @arc R2_sig R2_arc_sig C b c p = madd (arc C b e q) (arc C e c r).
Proof.
  intros C b c e p q r L M N [Hb [Hc [Hbc [HbL HcL]]]] [_ [He [Hbe [HbM HeM]]]]
    [_ [_ [Hec [HeN HcN]]]] Hep Hqc Hrb.
  apply NN_eq; change (arc_r C b c p = arc_r C b e q + arc_r C e c r); unfold arc_r.
  assert (Ee : cr b c e = D3 (vsub b (cen C)) (vsub c (cen C)) (vsub e (cen C)))
    by apply cr_D3.
  assert (Ec : cr b e c = - D3 (vsub b (cen C)) (vsub c (cen C)) (vsub e (cen C)))
    by (unfold cr, D3, crv, vsub, px, py; simpl; ring).
  assert (Eb : cr e c b = - D3 (vsub b (cen C)) (vsub c (cen C)) (vsub e (cen C)))
    by (unfold cr, D3, crv, vsub, px, py; simpl; ring).
  set (o := cen C) in *. set (u := vsub b o) in *; set (v := vsub c o) in *;
  set (w := vsub e o) in *.
  assert (S1 : 0 < cr b c e * cr b c p) by (apply (ssd_cross b c L e p); auto).
  pose proof (opp_cross b e M q c HbM HeM Hbe Hqc) as S2.
  pose proof (opp_cross e c N r b HeN HcN Hec Hrb) as S3.
  rewrite Ee in S1. rewrite Ec in S2. rewrite Eb in S3.
  assert (HD : D3 u v w <> 0) by (intro Z; rewrite Z in S1; lra).
  rewrite (sarc_sign u v (cr b c p) (D3 u v w)) by nra.
  rewrite (sarc_sign u w (cr b e q) (D3 u v w)) by nra.
  rewrite (sarc_sign w v (cr e c r) (D3 u v w)) by nra.
  apply sarc_add; try apply onc_vnz; auto.
  - unfold u, v, o; rewrite !onc_nrm; auto.
  - unfold u, w, o; rewrite !onc_nrm; auto.
  - apply vsub_inj; auto.
  - apply vsub_inj; auto.
Qed.

(** A6: the arc is a function of the three side lengths *)
Lemma vang_circle : forall u v R, nrm u = R -> nrm v = R ->
  vang u v = acos (((R + R - nrm (vsub u v)) / 2) / (sqrt R * sqrt R)).
Proof.
  intros u v R Hu Hv.
  assert (E : dotv u v = (nrm u + nrm v - nrm (vsub u v)) / 2)
    by (unfold nrm, dotv, vsub, px, py; simpl; field).
  unfold vang, nv. rewrite E, Hu, Hv. reflexivity.
Qed.

Lemma centre_side_sq : forall u v w R, nrm u = R -> nrm v = R -> nrm w = R ->
  crv u v * D3 u v w =
  nrm (vsub u v) * (nrm (vsub u w) + nrm (vsub v w) - nrm (vsub u v)) / 4.
Proof.
  intros u v w R Hu Hv Hw. pose proof (centre_side u v w R Hu Hv Hw) as E.
  assert (Ed : dotv (vsub u w) (vsub v w) =
               (nrm (vsub u w) + nrm (vsub v w) - nrm (vsub u v)) / 2)
    by (unfold nrm, dotv, vsub, px, py; simpl; field).
  rewrite Ed in E. lra.
Qed.

Lemma m_arc_superposition : forall (α β : Cir) (a b e a' b' e' : Pt),
  onc a α -> onc b α -> onc e α -> onc a' β -> onc b' β -> onc e' β ->
  a <> b -> b <> e -> e <> a ->
  @length R2_sig a b = length a' b' -> length b e = length b' e' ->
  length e a = length e' a' ->
  @arc R2_sig R2_arc_sig α a b e = arc β a' b' e'.
Proof.
  intros α β a b e a' b' e' Ha Hb He Ha' Hb' He' Hab Hbe Hea L1 L2 L3.
  apply len_sq in L1; apply len_sq in L2; apply len_sq in L3.
  apply NN_eq; rewrite !val_arc; unfold arc_r.
  set (o := cen α); set (o' := cen β).
  set (u := vsub a o); set (v := vsub b o); set (w := vsub e o).
  set (u' := vsub a' o'); set (v' := vsub b' o'); set (w' := vsub e' o').
  assert (Nu : nrm u = r2 α) by (apply onc_nrm; auto).
  assert (Nv : nrm v = r2 α) by (apply onc_nrm; auto).
  assert (Nw : nrm w = r2 α) by (apply onc_nrm; auto).
  assert (Nu' : nrm u' = r2 β) by (apply onc_nrm; auto).
  assert (Nv' : nrm v' = r2 β) by (apply onc_nrm; auto).
  assert (Nw' : nrm w' = r2 β) by (apply onc_nrm; auto).
  assert (Q1 : nrm (vsub u v) = sq a b) by apply nrm_vsub_sq.
  assert (Q2 : nrm (vsub v w) = sq b e) by apply nrm_vsub_sq.
  assert (Q3 : nrm (vsub w u) = sq e a) by apply nrm_vsub_sq.
  assert (Q4 : nrm (vsub u w) = sq a e) by apply nrm_vsub_sq.
  assert (Q1' : nrm (vsub u' v') = sq a' b') by apply nrm_vsub_sq.
  assert (Q2' : nrm (vsub v' w') = sq b' e') by apply nrm_vsub_sq.
  assert (Q3' : nrm (vsub w' u') = sq e' a') by apply nrm_vsub_sq.
  assert (Q4' : nrm (vsub u' w') = sq a' e') by apply nrm_vsub_sq.
  assert (Q5 : nrm (vsub v w) = sq b e) by apply nrm_vsub_sq.
  assert (L4 : sq a e = sq a' e') by (rewrite (sq_sym a e), (sq_sym a' e'); auto).
  (* the cross products *)
  assert (Cd : cr a b e = D3 u v w) by apply cr_D3.
  assert (Cd' : cr a' b' e' = D3 u' v' w') by apply cr_D3.
  rewrite Cd, Cd'.
  (* equal squared areas (Heron) *)
  assert (DD : D3 u v w * D3 u v w = D3 u' v' w' * D3 u' v' w').
  { rewrite <- Cd, <- Cd', !cr_sq_sides. rewrite L1, L4, L2. reflexivity. }
  (* equal radii *)
  pose proof (circumradius u v w (r2 α) Nu Nv Nw) as CR.
  pose proof (circumradius u' v' w' (r2 β) Nu' Nv' Nw') as CR'.
  rewrite Q1, Q2, Q3 in CR. rewrite Q1', Q2', Q3' in CR'.
  rewrite <- L1, <- L2, <- L3, <- DD in CR'.
  assert (Pos : 0 < sq a b * sq b e * sq e a).
  { pose proof (sq_pos a b Hab); pose proof (sq_pos b e Hbe); pose proof (sq_pos e a Hea).
    apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; auto. }
  assert (HR : r2 α = r2 β).
  { assert (P2 : 0 < D3 u v w * D3 u v w).
    { pose proof (r2_pos α) as Pr. pose proof (Rle_0_sqr (D3 u v w)) as Sq.
      unfold Rsqr in Sq. destruct (Rle_lt_dec (D3 u v w * D3 u v w) 0) as [Hle|]; auto.
      assert (Z : D3 u v w * D3 u v w = 0) by lra. rewrite Z in CR. lra. }
    assert (Z : (4 * (D3 u v w * D3 u v w)) * (r2 α - r2 β) = 0) by lra.
    apply Rmult_integral in Z. destruct Z; lra. }
  (* equal central angles *)
  assert (Ang : vang u v = vang u' v').
  { rewrite (vang_circle u v (r2 α)), (vang_circle u' v' (r2 β)) by auto.
    rewrite Q1, Q1', L1, HR. reflexivity. }
  (* the centre is on the same side *)
  assert (Side : crv u v * D3 u v w = crv u' v' * D3 u' v' w').
  { rewrite (centre_side_sq u v w (r2 α)), (centre_side_sq u' v' w' (r2 β)) by auto.
    rewrite Q1, Q4, Q5, Q1', Q4', L1, L4, L2.
    replace (nrm (vsub v' w')) with (sq b' e') by (symmetry; apply nrm_vsub_sq).
    reflexivity. }
  unfold sarc. rewrite Side, Ang. reflexivity.
Qed.

#[export] Instance R2_arcs : @EArcs R2_sig R2_arc_sig := {
  arc_symm := m_arc_symm;
  arc_same_side := m_arc_same_side;
  arc_complement := m_arc_complement;
  arc_pos := m_arc_pos;
  arc_sum := m_arc_sum;
  arc_superposition := m_arc_superposition
}.

#[export] Instance R2_SystemEArcs : @SystemEArcs R2_SystemE := {
  ea_sig := R2_arc_sig;
  ea_rules := R2_arcs
}.

Theorem SystemEArcs_model : exists (H : SystemE) (HA : @SystemEArcs H), True.
Proof. exists R2_SystemE, R2_SystemEArcs; exact I. Qed.

Theorem SystemEArcs_consistent : ~ (forall (H : SystemE) (HA : @SystemEArcs H), False).
Proof. intro F; exact (F R2_SystemE R2_SystemEArcs). Qed.

Print Assumptions SystemEArcs_consistent.
