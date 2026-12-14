(** * Numbers/BookVII_01_04.v: antenaresis (Euclid's algorithm), VII.1-4

    Euclid's algorithm is "the less being continually subtracted in turn
    from the greater" (antenaresis).  It is defined here as an inductive
    relation [antenaresis a b g]: starting from [a, b], repeatedly subtract
    the less from the greater until the two are equal, and [g] is the
    number reached.  (Euclid stops when the remainder measures the one
    before it; by subtraction alone, the next steps then subtract that
    remainder until two equal numbers are left, which is the same stopping
    point.)  No division and no library gcd is used.

    Gap repaired (Joyce, VII.1 and VII.2; COVERAGE row 137): Euclid assumes
    without comment that the continual subtraction must stop, i.e. that a
    strictly descending sequence of numbers is finite.  Here that is the
    well-foundedness of [nat] ([lt_wf_ind] in [antenaresis_exists]). *)

From Coq Require Import Arith Lia.
From SystemE Require Import Numbers.Defs.

Inductive antenaresis : nat -> nat -> nat -> Prop :=
| ant_stop : forall a, antenaresis a a a
| ant_left : forall a b g, a < b -> antenaresis a (b - a) g -> antenaresis a b g
| ant_right : forall a b g, b < a -> antenaresis (a - b) b g -> antenaresis a b g.

(** The process always ends (well-ordering of numbers, see header). *)
Lemma antenaresis_exists : forall a b, 1 <= a -> 1 <= b -> exists g, antenaresis a b g.
Proof.
  intros a b. remember (a + b) as s eqn:Hs. revert a b Hs.
  induction s as [s IH] using lt_wf_ind. intros a b Hs Ha Hb.
  destruct (lt_eq_lt_dec a b) as [[L|E]|L].
  - destruct (IH (a + (b - a)) ltac:(lia) a (b - a) eq_refl Ha ltac:(lia)) as [g Hg].
    exists g. now apply ant_left.
  - subst. exists b. apply ant_stop.
  - destruct (IH ((a - b) + b) ltac:(lia) (a - b) b eq_refl ltac:(lia) Hb) as [g Hg].
    exists g. now apply ant_right.
Qed.

(** The number reached measures both (Euclid VII.2: "CF measures FD,
    and FD measures DE, so CF measures CE ...", going back up). *)
Lemma antenaresis_common : forall a b g, antenaresis a b g -> measures g a /\ measures g b.
Proof.
  induction 1 as [a|a b g L H [IH1 IH2]|a b g L H [IH1 IH2]].
  - split; apply measures_refl.
  - split; auto. replace b with (a + (b - a)) by lia. now apply measures_add.
  - split; auto. replace a with ((a - b) + b) by lia. now apply measures_add.
Qed.

(** Every common measure measures the number reached (Euclid VII.2: "E
    measures CD and AB, and CD measures BF, so E measures the remainder
    AF ...", going down). *)
Lemma antenaresis_greatest : forall a b g d, antenaresis a b g ->
  measures d a -> measures d b -> measures d g.
Proof.
  induction 1 as [a|a b g L H IH|a b g L H IH]; intros Ha Hb; auto.
  - apply IH; auto. now apply measures_sub.
  - apply IH; auto. now apply measures_sub.
Qed.

Lemma antenaresis_pos : forall a b g, 1 <= a -> antenaresis a b g -> 1 <= g.
Proof.
  intros a b g Ha H. apply antenaresis_common in H as [H _].
  eapply measures_pos; eauto.
Qed.

(** ** Proposition VII.1 *)

(** "When two unequal numbers are set out, and the less is continually
    subtracted in turn from the greater, if the number which is left never
    measures the one before it until a unit is left, then the original
    numbers are relatively prime to one another." *)
Theorem prop_VII_1 : forall a b, 1 <= a -> 1 <= b ->
  antenaresis a b 1 -> rel_prime a b.
Proof.
  intros a b Ha Hb H d Hda Hdb.
  (* If not, some number E measures them both; E measures the unit left,
     which is impossible since E is a number. *)
  pose proof (antenaresis_greatest _ _ _ _ H Hda Hdb) as Hd1.
  pose proof (measures_le _ _ (le_n 1) Hd1).
  pose proof (measures_pos _ _ (le_n 1) Hd1). lia.
Qed.

(** And conversely (used later): relatively prime numbers end at the unit. *)
Lemma antenaresis_rel_prime : forall a b g, 1 <= a ->
  rel_prime a b -> antenaresis a b g -> g = 1.
Proof.
  intros a b g Ha Hr H. apply Hr; now apply antenaresis_common in H.
Qed.

(** ** Proposition VII.2 *)

(** Greatest common measure: a common measure measured by every common
    measure (the porism of VII.2), and greatest in size. *)
Definition gcm (a b g : nat) : Prop :=
  measures g a /\ measures g b /\ forall d, measures d a -> measures d b -> measures d g.

Lemma gcm_greatest : forall a b g d, 1 <= a -> gcm a b g ->
  measures d a -> measures d b -> d <= g.
Proof.
  intros a b g d Ha (Hga & Hgb & H) Hda Hdb.
  apply measures_le; auto. eapply measures_pos; eauto.
Qed.

Lemma gcm_unique : forall a b g g', 1 <= a -> gcm a b g -> gcm a b g' -> g = g'.
Proof.
  intros a b g g' Ha (H1 & H2 & H3) (H1' & H2' & H3').
  apply measures_antisym; auto.
  - eapply measures_pos; eauto.
  - eapply measures_pos; eauto.
Qed.

Lemma gcm_comm : forall a b g, gcm a b g -> gcm b a g.
Proof. intros a b g (H1 & H2 & H3). repeat split; auto. Qed.

Lemma gcm_pos : forall a b g, 1 <= a -> gcm a b g -> 1 <= g.
Proof. intros a b g Ha (H1 & _). eapply measures_pos; eauto. Qed.

(** "To find the greatest common measure of two given numbers not
    relatively prime to one another."  The construction is antenaresis; it
    works equally when they are relatively prime (it then yields the unit),
    and the hypothesis "not relatively prime" only guarantees [2 <= g].
    The third conjunct is the porism: a number measuring two numbers
    measures their greatest common measure. *)
Theorem prop_VII_2 : forall a b, 1 <= a -> 1 <= b ->
  exists g, gcm a b g /\ (forall d, measures d a -> measures d b -> d <= g) /\
            (~ rel_prime a b -> 2 <= g).
Proof.
  intros a b Ha Hb. destruct (antenaresis_exists a b Ha Hb) as [g Hg].
  pose proof (antenaresis_common _ _ _ Hg) as [Hga Hgb].
  assert (G : gcm a b g) by (repeat split; auto; intros; eapply antenaresis_greatest; eauto).
  exists g. split; [exact G|split].
  - intros d Hda Hdb. exact (gcm_greatest a b g d Ha G Hda Hdb).
  - intros Hnr. pose proof (antenaresis_pos _ _ _ Ha Hg).
    destruct (Nat.eq_dec g 1) as [E|E]; [|lia]. subst.
    exfalso. apply Hnr. now apply prop_VII_1.
Qed.

Lemma gcm_exists : forall a b, 1 <= a -> 1 <= b -> exists g, gcm a b g.
Proof. intros a b Ha Hb. destruct (prop_VII_2 a b Ha Hb) as (g & G & _). eauto. Qed.

Lemma rel_prime_gcm : forall a b g, gcm a b g -> rel_prime a b -> g = 1.
Proof. intros a b g (H1 & H2 & _) Hr. now apply Hr. Qed.

Lemma gcm_1_rel_prime : forall a b, gcm a b 1 -> rel_prime a b.
Proof.
  intros a b (_ & _ & H) d Ha Hb. specialize (H d Ha Hb).
  pose proof (measures_le _ _ (le_n 1) H). pose proof (measures_pos _ _ (le_n 1) H). lia.
Qed.

(** ** Proposition VII.3 *)

(** "To find the greatest common measure of three given numbers not
    relatively prime to one another."  Euclid: take the greatest common
    measure [g] of [a, b], then that of [g] and [c].  (As in VII.2, the
    construction works without the hypothesis.) *)
Theorem prop_VII_3 : forall a b c, 1 <= a -> 1 <= b -> 1 <= c ->
  exists e, measures e a /\ measures e b /\ measures e c /\
    (forall d, measures d a -> measures d b -> measures d c -> measures d e) /\
    (forall d, measures d a -> measures d b -> measures d c -> d <= e).
Proof.
  intros a b c Ha Hb Hc.
  destruct (gcm_exists a b Ha Hb) as [g (Hga & Hgb & Hg)].
  pose proof (measures_pos g a Ha Hga) as Hg1.
  destruct (gcm_exists g c Hg1 Hc) as [e (Heg & Hec & He)].
  assert (Hall : forall d, measures d a -> measures d b -> measures d c -> measures d e).
  { intros d Hda Hdb Hdc. apply He; auto. }
  exists e. split; [exact (measures_trans _ _ _ Heg Hga)|].
  split; [exact (measures_trans _ _ _ Heg Hgb)|].
  split; [exact Hec|]. split; [exact Hall|].
  - intros d Hda Hdb Hdc. apply measures_le; [|now apply Hall].
    eapply measures_pos; [exact Hc|eauto].
Qed.

(** ** Proposition VII.4 *)

(** "Any number is either a part or parts of any number, the less of the
    greater."  When [b] does not measure [a], [b] is [m] of the [n]-th
    parts of [a], the parts being the greatest common measure (Euclid's
    proof; when [a, b] are relatively prime the parts are units). *)
Theorem prop_VII_4 : forall a b, 1 <= b -> b < a ->
  part b a \/
  (parts b a /\ exists m n x, 1 <= x /\ 1 <= m /\ m < n /\ b = times m x /\ a = times n x).
Proof.
  intros a b Hb L. destruct (measures_dec b a) as [M|M].
  - left. split; auto.
  - right. split; [split; auto|].
    destruct (gcm_exists a b ltac:(lia) Hb) as [g ([n Hn] & [m Hm] & _)].
    exists m, n, g. pose proof (times_pos_inv_r m g ltac:(lia)).
    pose proof (times_pos_inv_l m g ltac:(lia)).
    assert (m < n) by (apply (times_lt_l_inv _ _ g); lia).
    repeat split; auto.
Qed.
