(** * Numbers/BookVIII_18_27.v: similar plane and solid numbers, means
    between them, squares and cubes in continued proportion, VIII.18-27

    Library arithmetic is allowed (bridge [times_is_mul], BookVII_05_16.v);
    ratios are Def VII.20, passed to products only through VII.19.  No
    library gcd, divisibility or prime lemma is used.

    Gaps filled (Euclid relies on them without proof):
    - VIII.20-21: the sides Euclid finds may be the unit (e.g. 2, 4, 8:
      the least numbers in the ratio are 1, 2, 4).  Similar plane and solid
      numbers are therefore stated here with sides that are numbers or the
      unit ([sim_plane], [sim_solid]); with Def VII.21 read strictly (sides
      at least 2, [Defs.similar_plane]) VIII.20 is false (2 : 4 = 4 : 8,
      but 2 is not a plane number).  The converse directions (VIII.18-19,
      26-27) are also given for [Defs.similar_plane] and [Defs.similar_solid].
    - VIII.22-23: Euclid concludes "[a] and [c] are similar plane (solid)
      numbers (VIII.20-21) and [a] is square (cube), so [c] is square
      (cube)"; this last step is nowhere proved (Heath).  We prove it from
      VII.19 and VIII.14-15: [a c = b^2] with [a = s^2] makes [s^2] measure
      [b^2], so [s] measures [b] (VIII.14), and [c] is the square of the
      quotient (likewise with cubes, VIII.15).
    - VIII.26-27: the least numbers in the ratio may have a unit as side
      (8 : 32 = 1 : 4); the ratio is then also that of the squares (cubes)
      of the doubled sides (VII.17), which are numbers. *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs Numbers.BookVII_01_04 Numbers.BookVII_05_16
  Numbers.BookVII_17_22 Numbers.BookVII_23_32 Numbers.BookVII_33_39
  Numbers.BookVIII_01_13 Numbers.BookVIII.

(** ** Three and four numbers in continued proportion *)

Definition seq3 (a b c : nat) (i : nat) : nat :=
  match i with 0 => a | 1 => b | _ => c end.

Definition seq4 (a b c d : nat) (i : nat) : nat :=
  match i with 0 => a | 1 => b | 2 => c | _ => d end.

Lemma cp3 : forall a b c, proportional a b b c -> cont_prop (seq3 a b c) 2.
Proof.
  intros a b c H. pose proof (proportional_pos _ _ _ _ H) as (? & ? & _ & ?).
  split; [intros [|[|[|i]]] Hi; simpl; lia|].
  intros [|i] Hi; [exact H|lia].
Qed.

Lemma cp3_inv : forall f, cont_prop f 2 -> proportional (f 0) (f 1) (f 1) (f 2).
Proof. intros f [_ H]. apply H. lia. Qed.

Lemma cp4 : forall a b c d, proportional a b b c -> proportional b c c d ->
  cont_prop (seq4 a b c d) 3.
Proof.
  intros a b c d H1 H2. pose proof (proportional_pos _ _ _ _ H1) as (? & ? & _ & ?).
  pose proof (proportional_pos _ _ _ _ H2) as (_ & _ & _ & ?).
  split; [intros [|[|[|[|i]]]] Hi; simpl; lia|].
  intros [|[|i]] Hi; [exact H1|exact H2|lia].
Qed.

Lemma cp4_inv : forall f, cont_prop f 3 ->
  proportional (f 0) (f 1) (f 1) (f 2) /\ proportional (f 1) (f 2) (f 2) (f 3).
Proof. intros f [_ H]. split; apply H; lia. Qed.

(** [k u : k v = u : v] (VII.17), in library notation. *)
Lemma mult_ratio : forall k u v, 1 <= k -> 1 <= u -> 1 <= v -> proportional (k * u) (k * v) u v.
Proof.
  intros k u v Hk Hu Hv. rewrite <- !times_is_mul.
  apply proportional_sym, prop_VII_17; auto.
Qed.

(** ** Similar plane and solid numbers, sides named *)

(** [x = c d] and [y = e f] with [c : d = e : f] (Def VII.21); the sides
    are numbers or the unit (see the header). *)
Definition sim_plane (x y c d e f : nat) : Prop :=
  1 <= c /\ 1 <= d /\ 1 <= e /\ 1 <= f /\
  x = times c d /\ y = times e f /\ proportional c d e f.

(** [x = c (a b)] and [y = c' (a' b')] with [a : b = a' : b'] and
    [b : c = b' : c'], as in [Defs.similar_solid]. *)
Definition sim_solid (x y a b c a' b' c' : nat) : Prop :=
  1 <= a /\ 1 <= b /\ 1 <= c /\ 1 <= a' /\ 1 <= b' /\ 1 <= c' /\
  x = times c (times a b) /\ y = times c' (times a' b') /\
  proportional a b a' b' /\ proportional b c b' c'.

Lemma similar_plane_sim : forall x y, similar_plane x y ->
  exists c d e f, sim_plane x y c d e f.
Proof.
  intros x y (a & b & a' & b' & ? & ? & ? & ? & ? & ? & ?).
  exists a, b, a', b'.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); auto; lia.
Qed.

Lemma similar_solid_sim : forall x y, similar_solid x y ->
  exists a b c a' b' c', sim_solid x y a b c a' b' c'.
Proof.
  intros x y (a & b & c & a' & b' & c' & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?).
  exists a, b, c, a', b', c'.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))); auto; lia.
Qed.

(** ** Proposition VIII.18 *)

(** "Between two similar plane numbers there is one mean proportional
    number, and the plane number has to the plane number the ratio
    duplicate of that which the corresponding side has to the corresponding
    side."  Euclid: [c : e = d : f] alternately (VII.13); the mean is
    [d e]; [c d : d e = c : e] (VII.17) and [d e : e f = d : f] (VII.18). *)
Theorem prop_VIII_18 : forall x y c d e f, sim_plane x y c d e f ->
  proportional x (times d e) (times d e) y /\ duplicate x y c e.
Proof.
  intros x y c d e f (Hc & Hd & He & Hf & -> & -> & P).
  pose proof (prop_VII_13 _ _ _ _ P) as A.                    (* c : e = d : f *)
  assert (B1 : proportional (times c d) (times d e) c e).
  { rewrite (prop_VII_16 c d). apply proportional_sym, prop_VII_17; auto. }
  assert (B2 : proportional (times d e) (times e f) c e).
  { rewrite (prop_VII_16 e f). eapply proportional_trans; [|apply proportional_sym, A].
    apply proportional_sym, prop_VII_18; auto. }
  split; [eapply proportional_trans; [exact B1|now apply proportional_sym]|].
  exists (times d e). auto.
Qed.

Corollary prop_VIII_18_similar : forall x y, similar_plane x y ->
  exists m, proportional x m m y.
Proof.
  intros x y H. destruct (similar_plane_sim x y H) as (c & d & e & f & S).
  exists (times d e). apply (prop_VIII_18 x y c d e f S).
Qed.

(** ** Proposition VIII.19 *)

(** "Between two similar solid numbers there fall two mean proportional
    numbers, and the solid number has to the similar solid number the ratio
    triplicate of that which the corresponding side has to the
    corresponding side."  Alternately [a : a' = b : b' = c : c'] (VII.13);
    Euclid's means are [c (a' b)] and [c (a' b')], each step being a
    product by a common number (VII.17-18). *)
Theorem prop_VIII_19 : forall x y a b c a' b' c', sim_solid x y a b c a' b' c' ->
  let m1 := times c (times a' b) in let m2 := times c (times a' b') in
  proportional x m1 m1 m2 /\ proportional m1 m2 m2 y /\ triplicate x y a a'.
Proof.
  intros x y a b c a' b' c' (Ha & Hb & Hc & Ha' & Hb' & Hc' & -> & -> & P1 & P2) m1 m2.
  pose proof (prop_VII_13 _ _ _ _ P1) as A1.                  (* a : a' = b : b' *)
  pose proof (prop_VII_13 _ _ _ _ P2) as A2.                  (* b : b' = c : c' *)
  subst m1 m2.
  assert (R1 : proportional (times c (times a b)) (times c (times a' b)) a a').
  { to_mul. replace (c * (a * b)) with ((c * b) * a) by ring.
    replace (c * (a' * b)) with ((c * b) * a') by ring. apply mult_ratio; nia. }
  assert (R2 : proportional (times c (times a' b)) (times c (times a' b')) a a').
  { eapply proportional_trans; [|apply proportional_sym, A1].
    to_mul. replace (c * (a' * b)) with ((c * a') * b) by ring.
    replace (c * (a' * b')) with ((c * a') * b') by ring. apply mult_ratio; nia. }
  assert (R3 : proportional (times c (times a' b')) (times c' (times a' b')) a a').
  { eapply proportional_trans; [|apply proportional_sym, A1].
    eapply proportional_trans; [|apply proportional_sym, A2].
    to_mul. replace (c * (a' * b')) with ((a' * b') * c) by ring.
    replace (c' * (a' * b')) with ((a' * b') * c') by ring. apply mult_ratio; nia. }
  split; [|split].
  - eapply proportional_trans; [exact R1|now apply proportional_sym].
  - eapply proportional_trans; [exact R2|now apply proportional_sym].
  - exists (times c (times a' b)), (times c (times a' b')). auto.
Qed.

Corollary prop_VIII_19_similar : forall x y, similar_solid x y ->
  exists m1 m2, proportional x m1 m1 m2 /\ proportional m1 m2 m2 y.
Proof.
  intros x y H. destruct (similar_solid_sim x y H) as (a & b & c & a' & b' & c' & S).
  destruct (prop_VIII_19 x y a b c a' b' c' S) as (H1 & H2 & _). eauto.
Qed.

(** ** Proposition VIII.20 *)

(** "If one mean proportional number falls between two numbers, then the
    numbers are similar plane numbers."  Euclid: let [p : q] be least in
    the ratio [a : m] (VII.33); [p, q] measure [a, m] the same number of
    times [k], and [m, b] the same number of times [j] (VII.20); so
    [a = p k], [b = q j], and [m = q k = p j] gives [p : k = q : j]
    (VII.19). *)
Theorem prop_VIII_20 : forall a m b, proportional a m m b ->
  exists c d e f, sim_plane a b c d e f.
Proof.
  intros a m b H. pose proof (proportional_pos _ _ _ _ H) as (Ha & Hm & _ & Hb).
  destruct (least_in_ratio_exists a m Ha Hm) as (p & q & P & L).
  pose proof (prop_VII_22 p q L) as R. destruct L as (Hp & Hq & _).
  destruct (rel_prime_measures_ratio p q a m R (proportional_sym _ _ _ _ P)) as (k & Ea & Em).
  destruct (rel_prime_measures_ratio p q m b R
              (proportional_trans _ _ _ _ _ _ (proportional_sym _ _ _ _ H) (proportional_sym _ _ _ _ P)))
    as (j & Em' & Eb).
  assert (Hk : 1 <= k) by (rewrite Ea in Ha; now apply (times_pos_inv_l k p)).
  assert (Hj : 1 <= j) by (rewrite Eb in Hb; now apply (times_pos_inv_l j q)).
  exists p, k, q, j. repeat split; auto.
  - rewrite Ea. apply prop_VII_16.
  - rewrite Eb. apply prop_VII_16.
  - apply cross_prop; auto. to_mul. lia.
Qed.

(** ** Proposition VIII.21 *)

(** "If two mean proportional numbers fall between two numbers, then the
    numbers are similar solid numbers."  Euclid takes the least numbers
    [e, f, g] in the ratio (VIII.2), splits [e] and [g] as similar plane
    numbers (VIII.20), and multiplies.  Equivalently: the four numbers are
    [k p^3, k p^2 q, k p q^2, k q^3] (VIII.2-3 with VII.20, [cp_geo]), and
    [k p^3 = (k p) (p p)], [k q^3 = (k q) (q q)] with [p : p = q : q] and
    [p : k p = q : k q] (VII.17). *)
Theorem prop_VIII_21 : forall a m1 m2 b, proportional a m1 m1 m2 -> proportional m1 m2 m2 b ->
  exists u v w u' v' w', sim_solid a b u v w u' v' w'.
Proof.
  intros a m1 m2 b H1 H2. pose proof (cp4 a m1 m2 b H1 H2) as C.
  destruct (cp_geo _ 3 C ltac:(lia)) as (p & q & k & Hp & Hq & Hk & _ & E).
  pose proof (E 0 ltac:(lia)) as E0. pose proof (E 3 ltac:(lia)) as E3.
  simpl in E0, E3. unfold geo in E0, E3. simpl in E0, E3.
  exists p, p, (k * p), q, q, (k * q).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))); try nia.
  - rewrite E0. to_mul. ring.
  - rewrite E3. to_mul. ring.
  - apply cross_prop; auto; ring.
  - apply cross_prop; auto; try nia; ring.
Qed.

(** ** Proposition VIII.22 *)

(** "If three numbers are in continued proportion, and the first is
    square, then the third is also square."  Euclid: [a, c] are similar
    plane numbers (VIII.20), and [a] is square, so [c] is square.  The last
    step (see header) via VII.19 and VIII.14.  The third is assumed to be a
    number ([2 <= c]); a square number has a side that is a number. *)
Theorem prop_VIII_22 : forall a b c, proportional a b b c -> square a -> 2 <= c -> square c.
Proof.
  intros a b c H (s & Hs & ->) Hc.
  pose proof (proportional_pos _ _ _ _ H) as (_ & Hb & _ & _).
  pose proof (prop_cross _ _ _ _ H) as X.                     (* s s c = b b *)
  assert (M : measures (times s s) (times b b)).
  { exists c. to_mul. rewrite <- X. ring. }
  apply (prop_VIII_14 s b ltac:(lia) Hb) in M. destruct M as [t ->].
  assert (Ec : c = times t t).
  { to_mul. apply (Nat.mul_cancel_l _ _ (s * s)); [nia|]. rewrite X. ring. }
  exists t. split; auto. destruct t as [|[|t]]; to_mul; lia.
Qed.

(** ** Proposition VIII.23 *)

(** "If four numbers are in continued proportion, and the first is a cube,
    then the fourth is also a cube."  Euclid: [a, d] are similar solid
    numbers (VIII.21), and [a] is a cube, so [d] is.  The last step (see
    header): [b^3 = a^2 d] (VII.19 three times), so with [a = s^3] the cube
    of [s^2] measures [b^3], so [s^2] measures [b] (VIII.15). *)
Theorem prop_VIII_23 : forall a b c d, proportional a b b c -> proportional b c c d ->
  cube a -> 2 <= d -> cube d.
Proof.
  intros a b c d H1 H2 (s & Hs & Ea) Hd.
  pose proof (proportional_pos _ _ _ _ H1) as (Ha & Hb & _ & Hc).
  pose proof (prop_cross _ _ _ _ H1) as X1.                   (* a c = b b *)
  pose proof (prop_cross _ _ _ _ (proportional_trans _ _ _ _ _ _ H1 H2)) as X3. (* a d = b c *)
  assert (B3 : b * (b * b) = a * (a * d)).
  { rewrite <- X1, X3. ring. }
  assert (M : measures (times (times s s) (times (times s s) (times s s))) (times b (times b b))).
  { exists d. rewrite Ea in B3. to_mul. rewrite B3. ring. }
  assert (Hss : 1 <= times s s) by (apply times_pos; lia).
  apply (prop_VIII_15 (times s s) b Hss Hb) in M. destruct M as [t Et].
  assert (Ed : d = times t (times t t)).
  { rewrite Et, Ea in B3. to_mul.
    apply (Nat.mul_cancel_l _ _ (s * (s * s) * (s * (s * s)))); [nia|].
    replace (s * (s * s) * (s * (s * s)) * d) with (s * (s * s) * (s * (s * s) * d)) by ring.
    rewrite <- B3. ring. }
  exists t. split; auto. destruct t as [|[|t]]; to_mul; lia.
Qed.

(** ** Propositions VIII.24-25 *)

(** "If two numbers have to one another the ratio which a square number
    has to a square number, and the first is square, then the second is
    also square."  Euclid: one mean falls between the squares (VIII.11),
    so one falls between the numbers (VIII.8); then VIII.22. *)
Theorem prop_VIII_24 : forall a b c d, 1 <= c -> 1 <= d ->
  proportional a b (times c c) (times d d) -> square a -> 2 <= b -> square b.
Proof.
  intros a b c d Hc Hd P Sa Hb.
  destruct (prop_VIII_11 c d Hc Hd) as [M _].
  destruct (prop_VIII_8 _ 2 a b (cp3 _ _ _ M) ltac:(lia) (proportional_sym _ _ _ _ P))
    as (g & Hg & G0 & G2 & _).
  pose proof (cp3_inv g Hg) as Q. rewrite G0, G2 in Q.
  exact (prop_VIII_22 a (g 1) b Q Sa Hb).
Qed.

(** "If two numbers have to one another the ratio which a cubic number has
    to a cubic number, and the first is a cube, then the second is also a
    cube."  (VIII.12, VIII.8, VIII.23.) *)
Theorem prop_VIII_25 : forall a b c d, 1 <= c -> 1 <= d ->
  proportional a b (times c (times c c)) (times d (times d d)) -> cube a -> 2 <= b -> cube b.
Proof.
  intros a b c d Hc Hd P Ca Hb.
  destruct (prop_VIII_12 c d Hc Hd) as [M _].
  destruct (prop_VIII_8 _ 3 a b M ltac:(lia) (proportional_sym _ _ _ _ P))
    as (g & Hg & G0 & G3 & _).
  destruct (cp4_inv g Hg) as [Q1 Q2]. rewrite G0 in Q1. rewrite G3 in Q2.
  exact (prop_VIII_23 a (g 1) (g 2) b Q1 Q2 Ca Hb).
Qed.

(** ** Propositions VIII.26-27 *)

(** Doubling the sides keeps the ratio of the squares and of the cubes
    (VII.17-18). *)
Lemma double_sides_sq : forall p q, 1 <= p -> 1 <= q ->
  proportional (p * p) (q * q) (times (2 * p) (2 * p)) (times (2 * q) (2 * q)).
Proof. intros p q Hp Hq. apply cross_prop; to_mul; try nia; ring. Qed.

Lemma double_sides_cube : forall p q, 1 <= p -> 1 <= q ->
  proportional (p * (p * p)) (q * (q * q))
    (times (2 * p) (times (2 * p) (2 * p))) (times (2 * q) (times (2 * q) (2 * q))).
Proof. intros p q Hp Hq. apply cross_prop; to_mul; try nia; ring. Qed.

(** "Similar plane numbers have to one another the ratio which a square
    number has to a square number."  Euclid: one mean falls between them
    (VIII.18); take the least numbers in the same ratio (VIII.2), whose
    extremes are squares (VIII.2 Porism, [least_cont_geo]); ex aequali
    (VII.14). *)
Theorem prop_VIII_26 : forall x y c d e f, sim_plane x y c d e f ->
  exists s t, 2 <= s /\ 2 <= t /\ proportional x y (times s s) (times t t).
Proof.
  intros x y c d e f S. destruct (prop_VIII_18 x y c d e f S) as [M _].
  pose proof (cp3 _ _ _ M) as C. pose proof (cp_pos _ _ C) as Hx.
  destruct (prop_VIII_2 x (times d e) 2 (Hx 0 ltac:(lia)) (Hx 1 ltac:(lia))) as (h & Hh & Lh & Rh).
  destruct (least_cont_geo h 2 Hh Lh ltac:(lia)) as (p & q & Hp & Hq & _ & E).
  assert (S1 : same_ratios (seq3 x (times d e) y) h 2).
  { intros i Hi. eapply proportional_trans; [|apply proportional_sym, Rh; lia].
    apply proportional_sym, (cp_first_ratio _ 2 C). lia. }
  pose proof (ex_aequali _ _ 2 Hx (cp_pos _ _ Hh) S1 0 2 ltac:(lia) ltac:(lia)) as X.
  rewrite !E in X by lia.
  replace (geo p q 2 0) with (p * p) in X by (unfold geo; simpl; ring).
  replace (geo p q 2 2) with (q * q) in X by (unfold geo; simpl; ring).
  exists (2 * p), (2 * q). split; [lia|split; [lia|]].
  eapply proportional_trans; [exact X|]. now apply double_sides_sq.
Qed.

Corollary prop_VIII_26_similar : forall x y, similar_plane x y ->
  exists s t, 2 <= s /\ 2 <= t /\ proportional x y (times s s) (times t t).
Proof.
  intros x y H. destruct (similar_plane_sim x y H) as (c & d & e & f & S).
  exact (prop_VIII_26 x y c d e f S).
Qed.

(** "Similar solid numbers have to one another the ratio which a cubic
    number has to a cubic number."  (VIII.19, VIII.2 Porism, VII.14.) *)
Theorem prop_VIII_27 : forall x y a b c a' b' c', sim_solid x y a b c a' b' c' ->
  exists s t, 2 <= s /\ 2 <= t /\
    proportional x y (times s (times s s)) (times t (times t t)).
Proof.
  intros x y a b c a' b' c' S. destruct (prop_VIII_19 x y a b c a' b' c' S) as (M1 & M2 & _).
  pose proof (cp4 _ _ _ _ M1 M2) as C. pose proof (cp_pos _ _ C) as Hx.
  destruct (prop_VIII_2 x (times c (times a' b)) 3 (Hx 0 ltac:(lia)) (Hx 1 ltac:(lia)))
    as (h & Hh & Lh & Rh).
  destruct (least_cont_geo h 3 Hh Lh ltac:(lia)) as (p & q & Hp & Hq & _ & E).
  assert (S1 : same_ratios (seq4 x (times c (times a' b)) (times c (times a' b')) y) h 3).
  { intros i Hi. eapply proportional_trans; [|apply proportional_sym, Rh; lia].
    apply proportional_sym, (cp_first_ratio _ 3 C). lia. }
  pose proof (ex_aequali _ _ 3 Hx (cp_pos _ _ Hh) S1 0 3 ltac:(lia) ltac:(lia)) as X.
  rewrite !E in X by lia.
  replace (geo p q 3 0) with (p * (p * p)) in X by (unfold geo; simpl; ring).
  replace (geo p q 3 3) with (q * (q * q)) in X by (unfold geo; simpl; ring).
  exists (2 * p), (2 * q). split; [lia|split; [lia|]].
  eapply proportional_trans; [exact X|]. now apply double_sides_cube.
Qed.

Corollary prop_VIII_27_similar : forall x y, similar_solid x y ->
  exists s t, 2 <= s /\ 2 <= t /\
    proportional x y (times s (times s s)) (times t (times t t)).
Proof.
  intros x y H. destruct (similar_solid_sim x y H) as (a & b & c & a' & b' & c' & S).
  exact (prop_VIII_27 x y a b c a' b' c' S).
Qed.
