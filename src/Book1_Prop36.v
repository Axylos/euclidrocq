(** * Euclid, Elements, Book I, Proposition 36

    "Parallelograms which are on equal bases and in the same parallels
    equal one another."

    Port of LeanEuclid's Book/Prop36.lean, step for step, with the
    deviations below: join be and ch; eh equals fg
    (I.34), hence bc; so be and ch are equal and parallel (I.33), ebch is
    a parallelogram, and I.35 (in the form 35', on the base bc and on the
    base eh) gives abcd = ebch = efgh.  As LeanEuclid's 36', split on
    whether e and b are on the same side of ch; if not, the
    parallelogram on bc is hbce instead (joining bh and ce; omitted by
    Euclid, whose figure has bc and fg in the same direction).
    Differences from LeanEuclid:
      - LeanEuclid proves 36 (with a, d, e, h in order on the parallel)
        separately, using only the first case; its SMT [euclid_finish]
        finds that e and b are then on the same side of ch.  Here 36 is
        derived from 36', which covers every configuration.
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: the convexity facts of the parallelograms
        (bridge lemmas of Book1_Prop34.v; LeanEuclid's SMT theory has
        the extra axiom [parallelogram_same_side]); in the second case,
        h and b are on the same side of ce ([triple_incidence_2]); and the
        two diagonal sums of efgh are equal (Polygon.v's theorem
        [parallelogram_area], an axiom in LeanEuclid). *)

From SystemE Require Import Tactics Polygon Book1_Prop33 Book1_Prop34
  Book1_Prop35.

Section Prop36.
Context `{SystemE}.
Open Scope mag_scope.

Theorem proposition_36' : forall (a b c d e f g h : Point)
    (AH BG AB CD EF HG : Line),
  form_parallelogram a d b c AH BG AB CD /\
  form_parallelogram e h f g AH BG EF HG /\ length b c = length f g ->
  area a b d + area d b c = area e f h + area h f g.
Proof.
  euclid_intros.
  euclid_apply (fp_facts a d b c AH BG AB CD).
  euclid_apply (fp_facts e h f g AH BG EF HG).
  euclid_apply (proposition_34' e h f g AH BG EF HG).
  euclid_apply (line_from_points b e) as BE.
  euclid_apply (line_from_points c h) as CH.
  euclid_apply (parallelogram_area e h f g AH BG EF HG).
  euclid_by_contra.
  euclid_cases (same_side e b CH).
  - euclid_apply (proposition_33 e h b c AH BG BE CH).
    euclid_assert (form_parallelogram e h b c AH BG BE CH).
    euclid_apply (fp_facts e h b c AH BG BE CH).
    euclid_apply (proposition_35' a b c d e h AH BG AB CD BE CH).
    euclid_apply (proposition_35' g h e f c b BG AH HG EF CH BE).
    euclid_finish.
  - (* Omitted by Euclid. *)
    euclid_apply (line_from_points b h) as BH.
    euclid_apply (line_from_points c e) as CE.
    euclid_apply (same_side_of_parallel BG AH h e).
    euclid_apply (triple_incidence_2 BG CH CE c b h e).
    euclid_apply (proposition_33 h e b c AH BG BH CE).
    euclid_assert (form_parallelogram h e b c AH BG BH CE).
    euclid_apply (fp_facts h e b c AH BG BH CE).
    euclid_apply (proposition_35' a b c d h e AH BG AB CD BH CE).
    euclid_apply (proposition_35' f e h g c b BG AH EF HG CE BH).
    euclid_finish.
Qed.

Theorem proposition_36 : forall (a b c d e f g h : Point)
    (AH BG AB CD EF HG : Line),
  form_parallelogram a d b c AH BG AB CD /\
  form_parallelogram e h f g AH BG EF HG /\ length b c = length f g /\
  between a d h /\ between a e h ->
  area a b d + area d b c = area e f h + area h f g.
Proof.
  euclid_intros.
  euclid_apply (proposition_36' a b c d e f g h AH BG AB CD EF HG).
  euclid_finish.
Qed.

End Prop36.

Print Assumptions proposition_36'.
Print Assumptions proposition_36.
