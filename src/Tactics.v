(** * Tactics.v: first versions of [euclid_apply] and [euclid_finish]

    The proof language of the Book files.  Proofs call only the tactics
    defined here ([euclid_intros], [euclid_apply], [euclid_finish],
    [euclid_cases]); they never name a backend ([mag_linear], [itauto],
    [eauto], ...), so backends can be swapped without touching any proof
    (HANDOFF §5.3).

    ** What the tactics do

    [euclid_intros]
      [intros], unfold the abbreviations [distinct_points_on_line],
      [opposite_sides], [outside_circle], the parallelogram vocabulary of
      Polygon.v ([form_parallelogram] (LeanEuclid's formParallelogram),
      [cquad], [pgram], [parallelogram], [pgram_area_is], [quad_area_ac],
      [quad_area_bd]), and split conjunctions and existentials in the
      hypotheses.

    [euclid_apply t], [euclid_apply t as x], [euclid_apply t as x y]
      Forward reasoning, as LeanEuclid's [euclid_apply].  [t] is a rule of
      [SystemE] or a proved proposition, applied to some (possibly none,
      possibly not all) of its object arguments.  Remaining object
      arguments become evars; every remaining premise is discharged:
        - a premise still containing evars is matched against a hypothesis
          (with backtracking over the choice of hypothesis), which fixes the
          omitted objects, as in LeanEuclid's [point_on_circle_onlyif a d e];
        - a closed premise is proved by [euclid_finish].
      The conclusion is added to the context: existentials are destructed
      into the given names, conjunctions split into separate hypotheses.
      Fails if an object argument is left undetermined.

    [euclid_finish]
      Closes the goal.  Steps:
      1. [euclid_intros]; split conjunctive goals; a goal [~ P] or
         [x <> y] is turned into [False] (for [x <> y] between points the
         equation is substituted away first).
      2. Equations between points are substituted away.  Grounding
         ([euclid_saturate]): forward-instantiate a fixed set of
         rules on the hypotheses currently in context, to a fixpoint:
           between a b c          ⇒ a≠b, b≠c, a≠c, between c b a,
                                    ab + bc = ac               (between_symm, between_if)
           x ≠ y  (points)        ⇒ 0 < xy                     (zero_segment_if)
           is_centre a α          ⇒ inside_circle a α          (center_inside_circle)
           inside_circle c α      ⇒ ¬ on_circle c α            (inside_not_on_circle)
           centre a, b c on α     ⇒ ac = ab                    (point_on_circle_onlyif)
           centre a, b on α, c inside α ⇒ ac < ab              (point_in_circle_onlyif)
           same_side a b L        ⇒ ¬on_line a L, ¬on_line b L, same_side b a L
         Only instances whose premises are literally hypotheses are made,
         so the cost is polynomial in the size of the context.
      3. Normalisation of segment terms: [length x x] is rewritten to [0m];
         when both [length x y] and [length y x] occur, one is rewritten
         into the other (segment_symmetric).  [mag_linear] matches atoms
         syntactically, so this is what lets it see that they are equal.
         Likewise angles ([angle_symm], when the needed disequalities are
         hypotheses) and areas: a triangle with two equal vertices has
         area [0m] (metric 6), and when two of the six orders of a
         triangle occur, one is rewritten into the other (metric 8).
      4. Close by the first of: [assumption]/[contradiction]/[congruence];
         [mag_linear] (linear magnitude reasoning, axiom-free);
         backward proof search [eauto with euclid] over the hint database
         below (diagrammatic and transfer rules whose conclusion is an
         atom; magnitude premises closed by [mag_linear], point
         disequalities by substitution + contradiction);
         finally [mag_tauto] (itauto + mag_linear, for goals needing case
         splits; its proofs depend on Coq's primitive-integer axioms).

    ** Known limits of this first version
      - Grounding covers only the rules listed in step 2.  Facts from other
        rules (angles, areas, Pasch, triple incidence, ...) must either be
        derivable by the backward search, or be added explicitly with
        [euclid_apply].
      - The backward search is depth-bounded (eauto 6) and only uses the
        hints registered below; it does no case analysis over diagram
        configurations (no [between_points] / [same_side_pigeon_hole]
        splits).
      - Point equalities are only used by substitution; there is no
        reasoning about line/circle equality beyond [congruence].
      - Magnitude reasoning is linear only (no Archimedes, no mmul with a
        variable count).
      - No unsat-core / external-solver step yet (§5.3 item 4).
      - [eauto] does not fail when it cannot prove a goal, so the search is
        wrapped in [solve]; any new backend must likewise fail rather
        than leave goals.

    [euclid_cases (x = y)]
      Case split on equality of two points.  Constructive ([point_eq_dec]:
      compare [length x y] with [0m]), so no excluded middle.  Also
      [euclid_cases (x < y)] on magnitudes, [euclid_cases (A \/ B)] on a
      known disjunction, and any proposition under a goal of [False]
      (see "Case analysis" below). *)

From SystemE Require Export SystemE_Core MagnitudeTactic MagnitudeItauto.
From SystemE Require Import Polygon.


Local Open Scope mag_scope.

(** * Vocabulary shared by the propositions *)

Section Vocabulary.
Context `{ESignature}.

(** LeanEuclid: distinctPointsOnLine a b L *)
Definition distinct_points_on_line (a b : Point) (L : Line) : Prop :=
  on_line a L /\ on_line b L /\ a <> b.

(** LeanEuclid: formTriangle a b c AB BC CA *)
Definition form_triangle (a b c : Point) (AB BC CA : Line) : Prop :=
  distinct_points_on_line a b AB /\
  on_line b BC /\ on_line c BC /\ on_line c CA /\ on_line a CA /\
  AB <> BC /\ BC <> CA /\ CA <> AB.

(** LeanEuclid: formRectilinearAngle a b c AB BC *)
Definition form_rectilinear_angle (a b c : Point) (AB BC : Line) : Prop :=
  distinct_points_on_line a b AB /\ distinct_points_on_line b c BC.

End Vocabulary.

(** * Derived facts used by the automation

    All constructive: point equality is decidable through the magnitude
    order ([mlt_total]) and [zero_segment_if], with no classical logic. *)

Section Support.
Context `{SystemE}.

Lemma length_self (a : Point) : length a a = 0m.
Proof. apply zero_segment_onlyif. reflexivity. Qed.

Lemma length_pos (a b : Point) : a <> b -> 0m < length a b.
Proof.
  intro N. destruct (mlt_total 0m (length a b)) as [L|[E|L]].
  - exact L.
  - exfalso. apply N, zero_segment_if. symmetry. exact E.
  - exfalso. exact (mzero_least _ L).
Qed.

(** Two points are equal or not; decided by comparing [length a b] with
    [0m], so no excluded middle is needed. *)
Lemma point_eq_dec (a b : Point) : a = b \/ a <> b.
Proof.
  destruct (mlt_total 0m (length a b)) as [L|[E|L]].
  - right. intros ->. rewrite length_self in L. exact (mlt_irrefl _ L).
  - left. apply zero_segment_if. symmetry. exact E.
  - exfalso. exact (mzero_least _ L).
Qed.

Lemma between_distinct (a b c : Point) :
  between a b c -> a <> b /\ b <> c /\ a <> c.
Proof.
  intro Hb. destruct (between_symm a b c Hb) as [Hc [Hab [Hac _]]].
  destruct (between_symm c b a Hc) as [_ [Hcb _]].
  split; [exact Hab|split; [|exact Hac]].
  intro E. apply Hcb. symmetry. exact E.
Qed.

Lemma between_rev (a b c : Point) : between a b c -> between c b a.
Proof. intro Hb. apply (between_symm a b c Hb). Qed.

Lemma same_side_not_on_line_r (a b : Point) (L : Line) :
  same_side a b L -> ~ on_line b L.
Proof. intro S. apply (same_side_not_on_line b a L), same_side_symm, S. Qed.

(** A point on L and a point off L differ. *)
Lemma on_off_neq (x y : Point) (L : Line) :
  on_line x L -> ~ on_line y L -> x <> y.
Proof. intros Hx Hy E. subst. contradiction. Qed.

(** A line through a point off L is not L. *)
Lemma on_off_line_neq (x : Point) (L M : Line) :
  on_line x M -> ~ on_line x L -> M <> L.
Proof. intros Hx Hy E. subst. contradiction. Qed.

(** Two distinct lines meet in at most one point: if x is on both, every
    other point y of M is off L. *)
Lemma off_line_of_distinct_lines (x y : Point) (L M : Line) :
  L <> M -> on_line x L -> on_line x M -> on_line y M -> x <> y ->
  ~ on_line y L.
Proof.
  intros HLM HxL HxM HyM Hxy HyL.
  apply HLM, (two_points_determine_line x y L M Hxy HxL HyL HxM HyM).
Qed.

(** Excluded middle for magnitude order (constructive: [mlt_total]). *)
Lemma mlt_em {M} `{Magnitude M} (x y : M) : x < y \/ ~ x < y.
Proof.
  destruct (mlt_total x y) as [L|[E|L]].
  - left; exact L.
  - right. subst. apply mlt_irrefl.
  - right. intro L'. exact (mlt_irrefl _ (mlt_trans _ _ _ L L')).
Qed.

(** When the goal is [False], any proposition may be split on: this is
    intuitionistically valid (no excluded middle is assumed). *)
Lemma em_in_false (P : Prop) : ((P \/ ~ P) -> False) -> False.
Proof. intro k. apply k. right. intro p. apply k. left. exact p. Qed.

Lemma point_by_contra (x y : Point) : (x <> y -> False) -> x = y.
Proof. intro k. destruct (point_eq_dec x y); [assumption|contradiction]. Qed.

Lemma mag_eq_by_contra {M} `{Magnitude M} (x y : M) :
  (x <> y -> False) -> x = y.
Proof.
  intro k. destruct (mlt_total x y) as [L|[E|L]].
  - exfalso. apply k. intros ->. exact (mlt_irrefl _ L).
  - exact E.
  - exfalso. apply k. intros ->. exact (mlt_irrefl _ L).
Qed.

Lemma mag_lt_by_contra {M} `{Magnitude M} (x y : M) :
  (~ x < y -> False) -> x < y.
Proof. intro k. destruct (mlt_em x y); [assumption|contradiction]. Qed.

End Support.

(** * Generic helpers *)

(** [add_new pf]: add the fact [pf] unless a hypothesis of the same type
    is already present (fails then, so [repeat] terminates). *)
Ltac add_new pf :=
  let P := type of pf in
  lazymatch goal with
  | _ : P |- _ => fail
  | _ => pose proof pf
  end.

Ltac no_evar :=
  match goal with |- ?g => assert_fails (has_evar g) end.

Ltac is_point x := lazymatch type of x with @Point _ => idtac end.
Ltac is_line x := lazymatch type of x with @Line _ => idtac end.

(** Split conjunctions/existentials in the hypotheses, unfold vocabulary. *)
Ltac euclid_intros :=
  intros;
  repeat (lazymatch goal with |- ~ @eq _ _ _ => fail | |- ~ _ => intro end);
  unfold form_triangle, form_rectilinear_angle, form_parallelogram,
    pgram_area_is, parallelogram, pgram, cquad, quad_area_ac, quad_area_bd in *;
  unfold distinct_points_on_line, opposite_sides, outside_circle,
    line_not_in, circle_not_in in *;
  intros;
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : exists _, _ |- _ => destruct H
         | H : List.In _ nil |- _ => destruct H
         end.

(** * Grounding (step 2) *)

(** A proof of [x <> y] from a hypothesis in either orientation. *)
Ltac neq_term x y :=
  match goal with
  | H : x <> y |- _ => constr:(H)
  | H : y <> x |- _ => constr:(not_eq_sym H)
  end.

(** The rules are grouped into phases, each run to its own fixpoint, and
    the phases are repeated until none adds anything.  (A single [repeat
    match] over all rules rescans every multi-hypothesis pattern after
    each new fact, which is quadratic in the size of the context.) *)
Ltac sat_between1 :=
  repeat match goal with
  | H : between ?a ?b ?c |- _ =>
      first [ add_new (proj1 (between_distinct a b c H))
            | add_new (proj1 (proj2 (between_distinct a b c H)))
            | add_new (proj2 (proj2 (between_distinct a b c H)))
            | add_new (between_rev a b c H)
            | add_new (between_if a b c H) ]
  end.

Ltac sat_between2 :=
  repeat match goal with
  | H1 : between ?a ?b ?c, H2 : between ?a ?d ?b |- _ =>
      add_new (between_trans_in a b c d H1 H2)
  | H1 : between ?a ?b ?c, H2 : between ?b ?c ?d |- _ =>
      add_new (between_trans_out a b c d H1 H2)
  end.

Ltac sat_neq :=
  repeat match goal with
  | H : ?a <> ?b |- _ =>
      is_point a;
      lazymatch goal with
      | _ : 0m < length b a |- _ => fail
      | _ => add_new (length_pos a b H)
      end
  | H : ?L <> ?M |- _ =>
      is_line L; add_new (not_eq_sym H)
  end.

Ltac sat_circle1 :=
  repeat match goal with
  | H : is_centre ?a ?α |- _ => add_new (center_inside_circle a α H)
  | H : inside_circle ?c ?α |- _ => add_new (inside_not_on_circle c α H)
  end.

Ltac sat_same_side :=
  repeat match goal with
  | H : same_side ?a ?b ?L |- _ =>
      first [ add_new (same_side_not_on_line a b L H)
            | add_new (same_side_not_on_line_r a b L H)
            | add_new (same_side_symm a b L H) ]
  end.

Ltac sat_line3 :=
  repeat match goal with
  | Hb : between ?a ?b ?c, HbL : on_line ?b ?L, HaL : ~ on_line ?a ?L |- _ =>
      add_new (pasch_3 a b c L Hb HbL)
  | Hb : between ?a ?b ?c, HaL : on_line ?a ?L, HbL : ~ on_line ?b ?L |- _ =>
      add_new (pasch_2 a b c L Hb HaL HbL)
  | Hb : between ?a ?b ?c, HaL : on_line ?a ?L, HcL : on_line ?c ?L |- _ =>
      add_new (between_same_line_in a b c L Hb HaL HcL)
  | Hb : between ?a ?b ?c, HaL : on_line ?a ?L, HbL : on_line ?b ?L |- _ =>
      add_new (between_same_line_out a b c L Hb HaL HbL)
  end.

Ltac sat_onoff :=
  repeat match goal with
  | Hy : ~ on_line ?y ?L, Hx : on_line ?x ?L |- _ =>
      add_new (on_off_neq x y L Hx Hy)
  | Hy : ~ on_line ?x ?L, Hx : on_line ?x ?M |- _ =>
      lazymatch goal with
      | _ : L <> M |- _ => fail
      | _ => add_new (on_off_line_neq x L M Hx Hy)
      end
  end.

Ltac sat_distinct_lines :=
  repeat match goal with
  | HLM : ?L <> ?M, HxL : on_line ?x ?L, HxM : on_line ?x ?M,
    HyM : on_line ?y ?M |- _ =>
      assert_fails (constr_eq x y);
      lazymatch goal with
      | _ : ~ on_line y L |- _ => fail
      | _ =>
          let Hxy := neq_term x y in
          add_new (off_line_of_distinct_lines x y L M HLM HxL HxM HyM Hxy)
      end
  end.

Ltac sat_circle2 :=
  repeat match goal with
  | Hc : is_centre ?a ?α, Hb : on_circle ?b ?α, Hx : on_circle ?c ?α |- _ =>
      assert_fails (constr_eq b c);
      lazymatch goal with
      | _ : length a b = length a c |- _ => fail
      | _ => add_new (point_on_circle_onlyif a b c α Hc Hb Hx)
      end
  | Hc : is_centre ?a ?α, Hb : on_circle ?b ?α, Hx : inside_circle ?c ?α |- _ =>
      add_new (point_in_circle_onlyif a b c α Hc Hb Hx)
  end.

Ltac euclid_saturate :=
  repeat progress (
    sat_between1; sat_between2; sat_neq; sat_circle1; sat_same_side;
    sat_line3; sat_onoff; sat_distinct_lines; sat_circle2).

(** Two distinct points on two lines make them equal; the equation is
    then substituted away. *)
Ltac euclid_merge_lines :=
  match goal with
  | Hxy : ?x <> ?y, HxL : on_line ?x ?L, HyL : on_line ?y ?L,
    HxM : on_line ?x ?M, HyM : on_line ?y ?M |- _ =>
      is_point x; assert_fails (constr_eq L M);
      let E := fresh "E" in
      pose proof (two_points_determine_line x y L M Hxy HxL HyL HxM HyM) as E;
      first [ subst L | subst M ]
  | Ha : is_centre ?a ?α, Hb : is_centre ?b ?α |- _ =>
      assert_fails (constr_eq a b);
      let E := fresh "E" in
      pose proof (centre_unique a b α Ha Hb) as E;
      first [ subst a | subst b ]
  end.

(** * Normalisation of segment and angle terms (step 3) *)

(** [neq_known x y]: x ≠ y is a hypothesis (in either orientation). *)
Ltac neq_known x y :=
  first [ assert_succeeds (idtac; match goal with _ : x <> y |- _ => idtac end)
        | assert_succeeds (idtac; match goal with _ : y <> x |- _ => idtac end) ].

Ltac neq_proof x y :=
  match goal with
  | H : x <> y |- _ => exact H
  | H : y <> x |- _ => exact (not_eq_sym H)
  end.

Ltac euclid_normalize :=
  repeat match goal with
         | |- context [length ?x ?x] => rewrite (length_self x)
         | H : context [length ?x ?x] |- _ => rewrite (length_self x) in H
         end;
  repeat match goal with
         | H : context [length ?x ?y] |- _ =>
             match goal with
             | _ : context [length y x] |- _ => rewrite (segment_symmetric y x) in *
             | |- context [length y x] => rewrite (segment_symmetric y x) in *
             end
         | |- context [length ?x ?y] =>
             match goal with
             | _ : context [length y x] |- _ => rewrite (segment_symmetric y x) in *
             end
         end;
  (* ∠xyz = ∠zyx when x differs from y and z (metric 4); rewrite one
     orientation into the other when both occur. *)
  repeat match goal with
         | H : context [angle ?x ?y ?z] |- _ =>
             assert_fails (constr_eq x z);
             match goal with
             | _ : context [angle z y x] |- _ => idtac
             | |- context [angle z y x] => idtac
             end;
             first [ neq_known x y; neq_known x z;
                     let e := constr:(angle_symm x y z
                                        ltac:(neq_proof x y) ltac:(neq_proof x z)) in
                     rewrite e in *
                   | neq_known z y; neq_known z x;
                     let e := constr:(angle_symm z y x
                                        ltac:(neq_proof z y) ltac:(neq_proof z x)) in
                     rewrite e in * ]
         | |- context [angle ?x ?y ?z] =>
             assert_fails (constr_eq x z);
             match goal with
             | _ : context [angle z y x] |- _ => idtac
             end;
             first [ neq_known x y; neq_known x z;
                     let e := constr:(angle_symm x y z
                                        ltac:(neq_proof x y) ltac:(neq_proof x z)) in
                     rewrite e in *
                   | neq_known z y; neq_known z x;
                     let e := constr:(angle_symm z y x
                                        ltac:(neq_proof z y) ltac:(neq_proof z x)) in
                     rewrite e in * ]
         end.

(** Areas.  [area_perm x y z p q r]: a proof of [area x y z = area p q r]
    when (p, q, r) is one of the five other orders of (x, y, z)
    (§3.5 metric 8: [area_symm_1], [area_symm_2]; Polygon.v's
    [area_swap12]).  Syntactic, like the rest of the normalisation. *)
Ltac area_perm x y z p q r :=
  lazymatch constr:((p, q, r)) with
  | (x, z, y) => constr:(area_symm_2 x y z)
  | (y, x, z) => constr:(area_swap12 x y z)
  | (z, x, y) => constr:(area_symm_1 x y z)
  | (y, z, x) => constr:(eq_sym (area_symm_1 y z x))
  | (z, y, x) => constr:(eq_trans (area_swap12 x y z) (area_symm_1 y x z))
  end.

(** Degenerate triangles (two equal vertices) have area 0 (metric 6),
    and when two orders of the same triangle occur, the later-found one
    is rewritten into the other, everywhere.  [mag_linear] then sees one
    atom per triangle. *)
Ltac euclid_normalize_area :=
  repeat match goal with
         | |- context [area ?x ?x ?y] => rewrite (degenerated_area x y)
         | H : context [area ?x ?x ?y] |- _ => rewrite (degenerated_area x y) in H
         | |- context [area ?x ?y ?x] => rewrite (area_symm_1 x y x)
         | H : context [area ?x ?y ?x] |- _ => rewrite (area_symm_1 x y x) in H
         | |- context [area ?y ?x ?x] => rewrite (area_symm_1 y x x)
         | H : context [area ?y ?x ?x] |- _ => rewrite (area_symm_1 y x x) in H
         end;
  repeat match goal with
         | H : context [area ?x ?y ?z] |- _ =>
             match goal with
             | _ : context [area ?p ?q ?r] |- _ =>
                 let e := area_perm x y z p q r in rewrite <- e in *
             | |- context [area ?p ?q ?r] =>
                 let e := area_perm x y z p q r in rewrite <- e in *
             end
         | |- context [area ?x ?y ?z] =>
             match goal with
             | |- context [area ?p ?q ?r] =>
                 let e := area_perm x y z p q r in rewrite <- e
             end
         end.

(** Substitute point, line and circle equations between variables. *)
Ltac euclid_subst :=
  repeat match goal with
         | E : @eq (@Point _) ?x ?y |- _ => first [ subst x | subst y ]
         | E : @eq (@Line _) ?x ?y |- _ => first [ subst x | subst y ]
         | E : @eq (@Circle _) ?x ?y |- _ => first [ subst x | subst y ]
         end.

Ltac euclid_prepare :=
  euclid_subst; euclid_saturate;
  repeat (euclid_merge_lines; euclid_subst; euclid_saturate);
  euclid_normalize; euclid_normalize_area.

(** * Relevance filter for magnitude goals

    [mag_linear] is a Fourier–Motzkin procedure: its cost grows quickly
    with the number of atoms, and saturation puts many facts in context.
    For a goal that is itself a magnitude fact, only the hypotheses
    connected to it (through shared atoms, transitively) can matter;
    [mag_filter] keeps those and clears the other magnitude facts. *)

Ltac mag_terms_atoms a b :=
  let M := type of a in
  let l := MagReflect.atoms_term a (@nil M) in MagReflect.atoms_term b l.

Ltac mag_fact_atoms T :=
  lazymatch T with
  | ~ (mlt ?a ?b \/ _) => mag_terms_atoms a b
  | ~ mlt ?a ?b => mag_terms_atoms a b
  | mlt ?a ?b \/ _ => mag_terms_atoms a b
  | mlt ?a ?b => mag_terms_atoms a b
  | ~ @eq ?M ?a ?b =>
      let i := constr:(_ : Magnitude M) in mag_terms_atoms a b
  | @eq ?M ?a ?b =>
      let i := constr:(_ : Magnitude M) in mag_terms_atoms a b
  end.

Ltac shares_goal l :=
  lazymatch l with
  | cons ?x ?l' =>
      first [ match goal with |- context [x] => idtac end | shares_goal l' ]
  end.

Ltac mag_filter :=
  repeat match goal with
         | H : ?T |- _ => let l := mag_fact_atoms T in shares_goal l; revert H
         end;
  repeat match goal with
         | H : ?T |- _ => let l := mag_fact_atoms T in clear H
         end;
  intros.

(** Rewrite the goal's segments and angles into the orientation used by
    the hypotheses (the goal of a backward step is not normalised). *)
Ltac euclid_normalize_goal :=
  repeat match goal with
         | |- context [length ?x ?y] =>
             assert_fails (constr_eq x y);
             match goal with
             | _ : context [length y x] |- _ =>
                 assert_fails (idtac; match goal with _ : context [length x y] |- _ => idtac end);
                 rewrite (segment_symmetric x y)
             end
         | |- context [angle ?x ?y ?z] =>
             assert_fails (constr_eq x z);
             match goal with
             | _ : context [angle z y x] |- _ =>
                 assert_fails (idtac; match goal with _ : context [angle x y z] |- _ => idtac end);
                 first [ rewrite (angle_symm x y z ltac:(neq_proof x y) ltac:(neq_proof x z))
                       | rewrite <- (angle_symm z y x ltac:(neq_proof z y) ltac:(neq_proof z x)) ]
             end
         | |- context [area ?x ?y ?z] =>
             match goal with
             | _ : context [area ?p ?q ?r] |- _ =>
                 assert_fails (idtac; match goal with _ : context [area x y z] |- _ => idtac end);
                 let e := area_perm x y z p q r in rewrite e
             end
         end.

Ltac euclid_mag :=
  lazymatch goal with
  | |- False => mag_linear
  | _ => euclid_normalize_goal; mag_filter; mag_linear
  end.

(** * Closing (step 4) *)

(** Split disjunctive hypotheses (each case is closed separately). *)
Ltac find_disj :=
  match goal with
  | H : ?A \/ _ |- _ =>
      lazymatch A with
      | mlt _ _ => fail
      | _ => H
      end
  end.

(** The choice of the disjunction to split is committed, so a failing
    case costs one pass, not one pass per ordering of the disjunctions. *)
Ltac euclid_split_disj k :=
  let H := find_disj in
  destruct H as [H|H]; euclid_intros; k.

(** [between a b c] and [between b a c] are incompatible (betweenness 1). *)
Ltac between_contra :=
  match goal with
  | H1 : between ?a ?b ?c, H2 : between ?b ?a ?c |- _ =>
      exact (False_ind _ (proj2 (proj2 (proj2 (between_symm a b c H1))) H2))
  end.

(** A point off L is on its own side of L (same-side 1). *)
Ltac same_side_contra :=
  match goal with
  | H1 : ~ same_side ?x ?x ?L, H2 : ~ on_line ?x ?L |- _ =>
      exact (False_ind _ (H1 (same_side_rfl x L H2)))
  end.

(** Same-side goals: a chain of same-side hypotheses (same-side 4). *)
Ltac same_side_path n :=
  lazymatch goal with
  | |- same_side ?x ?y ?L =>
      first [ assumption
            | lazymatch n with
              | S ?m =>
                  match goal with
                  | H : same_side x ?z L |- _ =>
                      assert_fails (constr_eq z y);
                      apply (same_side_trans z x y L (same_side_symm x z L H));
                      same_side_path m
                  end
              end ]
  end.

(** A negated same-side hypothesis refuted by a chain of same-side
    hypotheses. *)
Ltac same_side_neg_contra :=
  match goal with
  | H : ~ same_side ?x ?y ?L |- _ => apply H; same_side_path 3
  end.

(** Goal [False]. *)
Ltac euclid_contra :=
  euclid_prepare;
  first [ contradiction
        | between_contra
        | same_side_contra
        | same_side_neg_contra
        | congruence
        | mag_linear
        | euclid_split_disj ltac:(euclid_contra)
        | mag_tauto ].

(** Goal [x <> y] on points: assume [x = y], substitute, refute. *)
Ltac euclid_neq :=
  let E := fresh "E" in
  intro E; subst; euclid_contra.

Create HintDb euclid discriminated.

(** Backward rules.  [Hint Extern] (rather than [Hint Resolve]) so that
    the class instance is found in the context of each proof. *)
#[export] Hint Extern 1 (inside_circle _ _) => no_evar; simple eapply center_inside_circle : euclid.
#[export] Hint Extern 3 (inside_circle _ _) => no_evar; simple eapply point_in_circle_if : euclid.
#[export] Hint Extern 3 (on_circle _ _) => no_evar; simple eapply point_on_circle_if : euclid.
#[export] Hint Extern 3 (circles_intersect _ _) => no_evar; simple eapply intersection_circle_circle_1 : euclid.
#[export] Hint Extern 3 (circles_intersect _ _) => no_evar; simple eapply intersection_circle_circle_2 : euclid.
#[export] Hint Extern 3 (intersects_circle _ _) => no_evar; simple eapply intersection_circle_line_2 : euclid.
#[export] Hint Extern 4 (intersects_circle _ _) => no_evar; simple eapply intersection_circle_line_1 : euclid.
#[export] Hint Extern 4 (intersects_line _ _) => no_evar; simple eapply intersection_lines_opposing : euclid.
#[export] Hint Extern 3 (on_line _ _) => no_evar; simple eapply between_same_line_in : euclid.
#[export] Hint Extern 3 (on_line _ _) => no_evar; simple eapply between_same_line_out : euclid.
#[export] Hint Extern 2 (same_side _ _ _) => no_evar; simple eapply same_side_symm : euclid.
#[export] Hint Extern 3 (same_side _ _ _) => no_evar; simple eapply pasch_2 : euclid.
#[export] Hint Extern 3 (same_side _ _ _) => no_evar; simple eapply same_side_trans : euclid.
#[export] Hint Extern 2 (between _ _ _) => no_evar; simple eapply between_rev : euclid.
#[export] Hint Extern 4 (between _ _ _) => no_evar; simple eapply circle_line_intersections : euclid.
#[export] Hint Extern 3 (@eq (@Point _) _ _) => simple apply zero_segment_if : euclid.
(** Magnitude premises (only once all objects are fixed). *)
#[export] Hint Extern 1 (mlt _ _) => no_evar; euclid_mag : euclid.
#[export] Hint Extern 1 (mlt _ _ \/ _) => no_evar; euclid_mag : euclid.
#[export] Hint Extern 1 (@eq ?T _ _) =>
  no_evar; let i := constr:(_ : Magnitude T) in euclid_mag : euclid.
(** Negative premises. *)
#[export] Hint Extern 2 (~ @eq (@Point _) _ _) => no_evar; euclid_neq : euclid.
#[export] Hint Extern 3 (~ _) => no_evar; intro; euclid_contra : euclid.

Ltac euclid_search := solve [ eauto 6 with euclid ].

Ltac euclid_quick_close :=
  first [ assumption
        | lazymatch goal with |- same_side _ _ _ => same_side_path 3 end
        | contradiction
        | between_contra
        | same_side_contra
        | euclid_mag
        | exfalso; mag_linear ].

Ltac euclid_slow_close :=
  first [ euclid_search
        | congruence
        | mag_tauto ].

(** Forward reference to [euclid_finish] (redefined below). *)
Ltac euclid_finish_ref := fail.

(** Cheap closers first; then case splits on disjunctive hypotheses
    (e.g. from [between_points]); then the search. *)
Ltac euclid_close :=
  first [ euclid_quick_close
        | euclid_split_disj ltac:(euclid_finish_ref)
        | euclid_slow_close ].

Ltac euclid_finish :=
  first [ assumption | euclid_finish_main ]
with euclid_finish_main :=
  euclid_intros;
  lazymatch goal with
  | |- _ /\ _ => split; euclid_finish
  | |- True => exact I
  | |- False => euclid_contra
  | |- @eq (@Point _) ?x ?y => first [ reflexivity | euclid_prepare; euclid_close ]
  | |- ~ @eq (@Point _) ?x ?y => first [ neq_proof x y | euclid_neq ]
  | |- ~ _ => first [ assumption | intro; euclid_contra ]
  | |- _ => first [ assumption | euclid_prepare; euclid_close ]
  end.

Ltac euclid_finish_ref ::= euclid_finish.

(** * Forward application *)

(** Discharge the premises of hypothesis [H] one by one (see header).  The
    continuation [k] runs inside the backtracking scope, so that if a
    later premise fails, an earlier choice of matching hypothesis is
    revisited. *)
Ltac euclid_feed H k :=
  lazymatch type of H with
  | forall x : ?T, _ =>
      lazymatch type of T with
      | Prop =>
          tryif has_evar T then
            match goal with
            | Hh : _ |- _ => specialize (H Hh); euclid_feed H k
            end
          else
            let Hp := fresh "Hp" in
            assert (Hp : T) by euclid_finish;
            specialize (H Hp); clear Hp; euclid_feed H k
      | _ =>
          let e := open_constr:(_ : T) in
          specialize (H e); euclid_feed H k
      end
  | ?C => assert_fails (has_evar C); k H
  end.

(** Put the conclusion into the context, splitting conjunctions. *)
Ltac euclid_split H :=
  lazymatch type of H with
  | _ /\ _ =>
      let H1 := fresh "H" in let H2 := fresh "H" in
      destruct H as [H1 H2]; euclid_split H1; euclid_split H2
  | _ => idtac
  end.

Ltac euclid_pose t k :=
  euclid_saturate;
  let H := fresh "H" in
  pose proof t as H;
  euclid_feed H k.

Tactic Notation "euclid_apply" constr(t) :=
  euclid_pose t ltac:(fun H => euclid_split H).

Tactic Notation "euclid_apply" constr(t) "as" ident(x) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in destruct H as [x H']; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in destruct H as [x [y H']]; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) ident(z) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in destruct H as [x [y [z H']]]; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) ident(z) ident(w) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in destruct H as [x [y [z [w H']]]]; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) ident(z) ident(w)
    ident(x5) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in destruct H as [x [y [z [w [x5 H']]]]]; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) ident(z) ident(w)
    ident(x5) ident(x6) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in
    destruct H as [x [y [z [w [x5 [x6 H']]]]]]; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) ident(z) ident(w)
    ident(x5) ident(x6) ident(x7) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in
    destruct H as [x [y [z [w [x5 [x6 [x7 H']]]]]]]; euclid_split H').

Tactic Notation "euclid_apply" constr(t) "as" ident(x) ident(y) ident(z) ident(w)
    ident(x5) ident(x6) ident(x7) ident(x8) :=
  euclid_pose t ltac:(fun H =>
    let H' := fresh "H" in
    destruct H as [x [y [z [w [x5 [x6 [x7 [x8 H']]]]]]]]; euclid_split H').

(** [euclid_assert P]: LeanEuclid's [euclid_assert]; [P] is proved by
    [euclid_finish] and added to the context. *)
Tactic Notation "euclid_assert" constr(P) :=
  let Hp := fresh "H" in assert (Hp : P) by euclid_finish.

(** [euclid_have P]: LeanEuclid's [have]; [P] is left as a new goal, to be
    proved with the euclid tactics, and then added to the context. *)
Tactic Notation "euclid_have" constr(P) :=
  let Hp := fresh "H" in assert (Hp : P).

(** * Case analysis

    [euclid_cases (x = y)] on points and [euclid_cases (x < y)] on
    magnitudes are constructive ([point_eq_dec], [mlt_em]).
    [euclid_cases (A \/ B)] splits on a disjunction that is a hypothesis
    (or that [euclid_finish] proves), as LeanEuclid's [split_ors]/[rcases].
    Any other proposition can be split on when the goal is [False] (also
    constructive: [em_in_false]); [euclid_by_contra] first turns a goal of
    a decidable kind (point or magnitude equation, [<], negation) into
    [False]. *)

Tactic Notation "euclid_cases" constr(P) :=
  lazymatch P with
  | @eq (@Point _) ?x ?y => destruct (point_eq_dec x y)
  | mlt ?x ?y => destruct (mlt_em x y)
  | ?A \/ ?B =>
      let Hd := fresh "H" in
      assert (Hd : A \/ B) by euclid_finish;
      destruct Hd as [Hd|Hd]
  | _ =>
      lazymatch goal with
      | |- False => apply (em_in_false P); intros [?|?]
      | _ => fail "euclid_cases: the goal must be False to split on" P
      end
  end.

Ltac euclid_by_contra :=
  lazymatch goal with
  | |- False => idtac
  | |- ~ _ => intro
  | |- @eq (@Point _) ?x ?y => apply point_by_contra; intro
  | |- @eq ?T ?x ?y =>
      let i := constr:(_ : Magnitude T) in apply mag_eq_by_contra; intro
  | |- mlt ?x ?y => apply mag_lt_by_contra; intro
  end.

(** * Derived diagram lemmas

    Facts that LeanEuclid's SMT-backed [euclid_finish] finds on its own
    and that our first-version automation does not.  Each is proved from
    the rules of [SystemE] with the tactics above (no classical logic);
    the propositions use them as extra [euclid_apply] steps. *)

Section DerivedLemmas.
Context `{SystemE}.

(** Two points on the same ray from a, at the same distance from a,
    coincide. *)
Lemma same_ray_eq : forall (a x y : Point) (L : Line),
  ~ between x a y -> on_line a L -> on_line x L -> on_line y L -> a <> x ->
  length a x = length a y -> x = y.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (between_points a x y L).
  euclid_finish.
Qed.

(** SSS uniqueness (the content of I.7, proved directly from the circle
    rules): two points on the same side of de, with the same distances
    from d and from e, coincide.  Both lie on the circles centred d and e
    through f, and two common points of two circles are on opposite sides
    of the line of centres (§3.4 circle 4). *)
Lemma sss_point_eq : forall (d e c f : Point) (L : Line),
  on_line d L -> on_line e L -> d <> e -> same_side c f L ->
  length d c = length d f -> length e c = length e f -> c = f.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (circle_from_points d f) as α.
  euclid_apply (circle_from_points e f) as β.
  euclid_apply (point_on_circle_if d f c α).
  euclid_apply (point_on_circle_if e f c β).
  euclid_apply (circles_intersections_diff_side d e c f α β L).
  euclid_finish.
Qed.

(** SAS uniqueness: a point c on the same side of de as f, with
    ∠edc = ∠edf and dc = df, is f.  (Equal angles on the same side give
    the same ray, by diagram-angle 2 and 1; equal lengths on a ray give
    the same point.) *)
Lemma sas_point_eq : forall (d e c f : Point) (L : Line),
  angle e d c = angle e d f -> same_side c f L ->
  on_line d L -> on_line e L -> d <> e -> length d c = length d f -> c = f.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (line_from_points d f) as M.
  euclid_apply (line_from_points d c) as N.
  euclid_cases (on_line c M).
  - euclid_apply (same_ray_eq d c f M).
    euclid_finish.
  - euclid_cases (same_side c e M).
    + euclid_apply (sum_angles_onlyif d e f c L M).
      euclid_apply (degenerated_angle_onlyif d c f N).
      euclid_finish.
    + euclid_apply (triple_incidence_2 L M N d e f c).
      euclid_apply (sum_angles_onlyif d e c f L N).
      euclid_apply (degenerated_angle_onlyif d f c M).
      euclid_finish.
Qed.

(** Order of four points on a line: if b is between a and d, and c is
    between b and d, then the order is a, b, c, d. *)
Lemma between_inner_l : forall (a b c d : Point),
  between a b d -> between b c d -> between a b c.
Proof.
  euclid_intros.
  euclid_apply (line_from_points a d) as L.
  euclid_apply (between_points a b c L).
  euclid_finish.
Qed.

Lemma between_inner_r : forall (a b c d : Point),
  between a b d -> between b c d -> between a c d.
Proof.
  euclid_intros.
  euclid_apply (between_inner_l a b c d).
  euclid_finish.
Qed.

(** A point of the line xy equidistant from x and y lies between them. *)
Lemma midpoint_between : forall (x g y : Point) (L : Line),
  on_line x L -> on_line g L -> on_line y L -> x <> y -> g <> x -> g <> y ->
  length g x = length g y -> between x g y.
Proof.
  euclid_intros.
  euclid_apply (between_points x g y L).
  euclid_finish.
Qed.

(** Two points c, g between a and e, with ac < ag: c is between a and g. *)
Lemma between_of_lt : forall (a c g e : Point),
  between a c e -> between a g e -> length a c < length a g -> between a c g.
Proof.
  euclid_intros.
  euclid_apply (line_from_points a e) as L.
  euclid_apply (between_points a c g L).
  euclid_finish.
Qed.

(** Equal angles on the same side of a line have the same sides: if
    ∠edc = ∠edf with c, f on the same side of de, then f is on the line
    dc.  Stated as a refutation (a point f off dc is impossible), since
    "f is on dc" is proved by contradiction. *)
Lemma same_angle_line : forall (d e c f : Point) (L M : Line),
  angle e d c = angle e d f -> same_side c f L -> on_line d L -> on_line e L ->
  d <> e -> on_line d M -> on_line c M -> ~ on_line f M -> False.
Proof.
  euclid_intros.
  euclid_apply (line_from_points d f) as N.
  euclid_cases (same_side c e N).
  - euclid_apply (sum_angles_onlyif d e f c L N).
    euclid_apply (degenerated_angle_onlyif d c f M).
    euclid_finish.
  - euclid_apply (triple_incidence_2 L N M d e f c).
    euclid_apply (sum_angles_onlyif d e c f L M).
    euclid_apply (degenerated_angle_onlyif d f c N).
    euclid_finish.
Qed.

(** An angle whose second side leaves the line of the first is not zero
    (diagram-angle 1, ⇐). *)
Lemma angle_pos : forall (a b c : Point) (L : Line),
  on_line a L -> on_line b L -> a <> b -> ~ on_line c L ->
  0m < angle b a c.
Proof.
  euclid_intros.
  euclid_by_contra.
  euclid_apply (degenerated_angle_onlyif a b c L).
  euclid_finish.
Qed.

(** ** LeanEuclid's simpler construction rules

    LeanEuclid states some construction rules without the paper's
    "[distinct from ...]" lists; these are the instances with empty
    lists, under LeanEuclid's names. *)

(** LeanEuclid: extend_point. *)
Lemma extend_point : forall (L : Line) (b c : Point),
  distinct_points_on_line b c L ->
  exists a : Point, on_line a L /\ between b c a.
Proof.
  euclid_intros.
  euclid_apply (extend_point_not_on_line L b c nil nil nil) as a.
  exists a.
  euclid_finish.
Qed.

(** LeanEuclid: exists_point_between_points_on_line. *)
Lemma exists_point_between_points_on_line : forall (L : Line) (b c : Point),
  distinct_points_on_line b c L ->
  exists a : Point, on_line a L /\ between b a c.
Proof.
  euclid_intros.
  euclid_apply (exists_point_between_points_not_on_line L b c nil nil nil) as a.
  exists a.
  euclid_finish.
Qed.

(** Every line misses some point: the apex of the equilateral triangle
    on two of its points (Euclid's I.1 construction) is off it, since
    three points of a line with all three distances equal is impossible
    (one of them is between the other two). *)
Lemma exists_point_off_line : forall (L : Line),
  exists p : Point, ~ on_line p L.
Proof.
  intros L.
  destruct (exists_distincts_points_on_line L nil nil nil) as [a [Ha _]];
    [intros M []|].
  destruct (exists_distincts_points_on_line L (a :: nil) nil nil)
    as [b [Hb [Hab _]]]; [intros M []|].
  assert (b <> a) by (apply Hab; left; reflexivity).
  euclid_apply (circle_from_points a b) as α.
  euclid_apply (circle_from_points b a) as β.
  euclid_apply (intersection_circles α β) as c.
  euclid_apply (point_on_circle_onlyif a b c α).
  euclid_apply (point_on_circle_onlyif b a c β).
  exists c. intro Hc.
  euclid_apply (between_points a b c L).
  euclid_cases (between a b c \/ between b a c \/ between a c b).
  - euclid_apply (between_if a b c). euclid_finish.
  - euclid_cases (between b a c \/ between a c b).
    + euclid_apply (between_if b a c). euclid_finish.
    + euclid_apply (between_if a c b). euclid_finish.
Qed.

(** LeanEuclid: exists_point_opposite. *)
Lemma exists_point_opposite : forall (L : Line) (b : Point),
  ~ on_line b L -> exists a : Point, opposite_sides a b L.
Proof.
  euclid_intros.
  euclid_apply (exists_distinct_point_opposite_side L b nil nil nil) as a.
  exists a.
  euclid_finish.
Qed.

(** LeanEuclid: exists_distincts_points_on_line, with lines to avoid
    (the paper's §3.3 points 2 with "[distinct from M and N]").  The
    membership side conditions of the avoid-lists are discharged by hand,
    since [euclid_finish] does not reason about [List.In]. *)
Lemma exists_point_on_line_off : forall (L M N : Line),
  L <> M -> L <> N -> exists a : Point, on_line a L /\ ~ on_line a M /\ ~ on_line a N.
Proof.
  intros L M N HM HN.
  destruct (exists_distincts_points_on_line L nil (M :: N :: nil) nil) as [a [Ha [_ [Hl _]]]].
  - intros K [E|[E|[]]]; subst; assumption.
  - exists a. split; [exact Ha|split].
    + apply Hl. left. reflexivity.
    + apply Hl. right. left. reflexivity.
Qed.

(** A line M crossing L at h has a point on a's side of L.  This is
    LeanEuclid's extra construction axiom [point_on_line_same_side], here
    proved: of a point of M off L and its reflection through h, one is on
    a's side ([same_side_pigeon_hole]). *)
Lemma exists_point_on_line_same_side : forall (L M : Line) (a h : Point),
  on_line h L -> on_line h M -> L <> M -> ~ on_line a L ->
  exists e : Point, on_line e M /\ same_side e a L.
Proof.
  euclid_intros.
  euclid_apply (exists_point_on_line_off M L L) as e0.
  euclid_apply (extend_point M e0 h) as e1.
  euclid_apply (same_side_pigeon_hole e0 e1 a L).
  euclid_cases (same_side e0 a L \/ same_side e1 a L).
  - exists e0. euclid_finish.
  - exists e1. euclid_finish.
Qed.

(** Two distinct lines with a common point intersect (a point of M off
    L and its extension through the common point are on opposite sides
    of L: [intersection_lines_opposing]).  With [intersection_lines] this
    gives the symmetry of [intersects_line] for distinct lines, LeanEuclid's
    extra axiom [intersection_symm]. *)
Lemma common_point_intersects : forall (L M : Line) (p : Point),
  L <> M -> on_line p L -> on_line p M -> intersects_line L M.
Proof.
  euclid_intros.
  euclid_apply (exists_point_on_line_off M L L) as q.
  euclid_apply (extend_point M q p) as r.
  euclid_apply (intersection_lines_opposing q r L M).
  euclid_finish.
Qed.

End DerivedLemmas.

(** Point equations from the uniqueness lemmas, tried by [euclid_finish]
    on a goal [x = y] (or [y = x]) between points.  The hypotheses that
    fix the configuration (the ray, or the equal angle) are matched
    directly, then the remaining premises are closed by [euclid_finish]. *)
Ltac euclid_point_eq_with x y :=
  first
  [ match goal with
    | Hb : ~ between x ?a y, Ha : on_line ?a ?L, Hx : on_line x ?L,
      Hy : on_line y ?L |- _ =>
        apply (same_ray_eq a x y L Hb Ha Hx Hy); euclid_finish
    end
  | match goal with
    | Ha : angle ?e ?d x = angle ?e ?d y, Hs : same_side x y ?L,
      Hd : on_line ?d ?L, He : on_line ?e ?L |- _ =>
        apply (sas_point_eq d e x y L Ha Hs Hd He); euclid_finish
    end
  | match goal with
    | Hs : same_side x y ?L, Hd : on_line ?d ?L, He : on_line ?e ?L |- _ =>
        assert_fails (constr_eq d e);
        apply (sss_point_eq d e x y L Hd He); euclid_finish
    end ].

Ltac euclid_point_eq :=
  lazymatch goal with
  | |- ?x = ?y =>
      first [ euclid_point_eq_with x y
            | symmetry; euclid_point_eq_with y x ]
  end.

Ltac euclid_quick_close ::=
  first [ assumption
        | lazymatch goal with |- same_side _ _ _ => same_side_path 3 end
        | contradiction
        | between_contra
        | same_side_contra
        | euclid_mag
        | exfalso; mag_linear
        | lazymatch goal with |- @eq (@Point _) _ _ => euclid_point_eq end ].
