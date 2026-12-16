(** * Euclid, Elements, Book I, Proposition 30

    "Straight lines parallel to the same straight line are also parallel
    to one another."

    Port of LeanEuclid's Book/Prop30.lean, step for step: take g on ab and
    k on cd and join gk, which cuts ef at h; with a, e, c on one side of
    gk and b, f, d on the other, I.29 for ab ∥ ef and for ef ∥ cd makes
    the alternate angles agk and gkd equal, so ab ∥ cd (I.27); by cases
    on the order of g, h, k (two of them omitted by Euclid).
    Differences from LeanEuclid:
      - That gk meets ef, which LeanEuclid's SMT-backed [euclid_apply]
        finds by itself (its SMT theory includes the extra axiom
        [parallel_line_unique], Playfair), is the lemma
        [parallel_transversal_meets] below, proved from Post. 5
        ([lines_intersect]) and I.29: a line through a point of L, other
        than L, meets every parallel to L that misses the point.
      - The points e on ef and c on cd on a's side of gk come from the
        lemma [exists_point_on_line_same_side] (Tactics.v), which proves
        LeanEuclid's extra axiom [point_on_line_same_side].
      - g and k are chosen off the other lines
        ([exists_point_on_line_off]); "cd does not meet ef" is turned
        round with [common_point_intersects] (LeanEuclid's extra axiom
        [intersection_symm] is not used).
      - The extra steps are what LeanEuclid's SMT-backed [euclid_finish]
        finds by itself: which side of gk the points are on
        ([same_side_pigeon_hole]), and renaming the angles at g and k
        along rays ([equal_angles]). *)

From SystemE Require Import Tactics Book1_Prop27 Book1_Prop29.

Section Prop30.
Context `{SystemE}.
Open Scope mag_scope.

(** With s on L and r on M on the same side of the transversal pq, and
    the interior angles spq, pqr making two right angles (I.29), a line N
    through p with a point w inside the angle spq meets M: the angles wpq
    and pqr make less than two right angles (Post. 5). *)
Lemma p30_meet : forall (p q s w r : Point) (L M N T : Line),
  on_line p L /\ on_line p N /\ on_line p T /\ on_line q T /\ on_line q M /\
  on_line s L /\ on_line w N /\ on_line r M /\ p <> q /\ L <> T /\ N <> T /\
  ~ on_line s T /\ ~ on_line w T /\ ~ on_line w L /\
  same_side w s T /\ same_side w q L /\ same_side s r T /\
  angle s p q + angle p q r = right_angle + right_angle ->
  intersects_line N M.
Proof.
  euclid_intros.
  euclid_apply (sum_angles_onlyif p s q w L T).
  euclid_apply (angle_pos p s w L).
  euclid_apply (lines_intersect w p q r N T M).
  euclid_finish.
Qed.

(** A line N through a point p of L, other than L, meets every parallel
    M to L not through p.  Through pq, with b, d on one side and a, c on
    the other, the interior angles make two right angles on each side
    (I.29); a point of N on q's side of L lies inside one of the angles
    bpq, apq, and [p30_meet] applies. *)
Lemma parallel_transversal_meets : forall (p : Point) (L M N : Line),
  on_line p L /\ on_line p N /\ L <> N /\ ~ on_line p M /\
  ~ intersects_line L M ->
  intersects_line N M.
Proof.
  euclid_intros.
  euclid_apply (exists_point_on_line_off M L N) as q.
  euclid_apply (line_from_points p q) as T.
  euclid_apply (exists_point_on_line_off L T T) as b.
  euclid_apply (extend_point L b p) as a.
  euclid_apply (exists_point_on_line_same_side T M b q) as d.
  euclid_apply (extend_point M d q) as c.
  euclid_apply (exists_point_on_line_off N T T) as x.
  euclid_apply (extend_point N x p) as y.
  euclid_apply (proposition_29''''' b d p q L M T).
  euclid_apply (same_side_pigeon_hole a b c T).
  euclid_assert (~ same_side b c T).
  euclid_assert (same_side a c T).
  euclid_apply (proposition_29''''' a c p q L M T).
  euclid_apply (same_side_pigeon_hole x y q L).
  euclid_apply (same_side_pigeon_hole b a x T).
  euclid_apply (same_side_pigeon_hole b a y T).
  euclid_cases (same_side x q L \/ same_side y q L).
  - euclid_cases (same_side b x T \/ same_side a x T).
    + euclid_apply (p30_meet p q b x d L M N T). euclid_finish.
    + euclid_apply (p30_meet p q a x c L M N T). euclid_finish.
  - euclid_cases (same_side b y T \/ same_side a y T).
    + euclid_apply (p30_meet p q b y d L M N T). euclid_finish.
    + euclid_apply (p30_meet p q a y c L M N T). euclid_finish.
Qed.

Theorem proposition_30 : forall (AB CD EF : Line),
  AB <> CD /\ CD <> EF /\ EF <> AB /\ ~ intersects_line AB EF /\
  ~ intersects_line CD EF ->
  ~ intersects_line AB CD.
Proof.
  euclid_intros.
  euclid_have (~ intersects_line EF CD).
  { intro. euclid_apply (intersection_lines EF CD) as p.
    euclid_apply (common_point_intersects CD EF p). euclid_finish. }
  euclid_apply (exists_point_on_line_off AB CD EF) as g.
  euclid_apply (exists_point_on_line_off CD AB EF) as k.
  euclid_apply (line_from_points g k) as GK.
  euclid_apply (parallel_transversal_meets g AB EF GK).
  euclid_apply (intersection_lines GK EF) as h.
  euclid_apply (exists_point_on_line_off AB GK GK) as a.
  euclid_apply (extend_point AB a g) as b.
  euclid_apply (exists_point_on_line_same_side GK EF a h) as e.
  euclid_apply (extend_point EF e h) as f.
  euclid_apply (exists_point_on_line_same_side GK CD a k) as c.
  euclid_apply (extend_point CD c k) as d.
  euclid_assert (~ same_side a f GK).
  euclid_apply (same_side_pigeon_hole a b f GK).
  euclid_assert (same_side b f GK).
  euclid_assert (~ same_side a d GK).
  euclid_apply (same_side_pigeon_hole a b d GK).
  euclid_assert (same_side b d GK).
  euclid_assert (same_side f d GK).
  euclid_assert (same_side e c GK).
  euclid_apply (between_points g h k GK).
  euclid_cases (between g h k \/ between h g k \/ between g k h).
  - euclid_apply (proposition_29'' a b f g h AB EF GK).
    euclid_apply (proposition_29' e f c d g h k EF CD GK).
    euclid_apply (equal_angles g a a h k AB GK).
    euclid_apply (equal_angles k d d h g CD GK).
    euclid_apply (proposition_27 a d g k AB CD GK).
    euclid_finish.
  - euclid_cases (between h g k \/ between g k h).
    + (* Omitted by Euclid. *)
      euclid_apply (proposition_29'' d c e k h CD EF GK).
      euclid_apply (proposition_29' b a f e k g h AB EF GK).
      euclid_apply (equal_angles h e e k g EF GK).
      euclid_apply (equal_angles k d d h g CD GK).
      euclid_apply (proposition_27 a d g k AB CD GK).
      euclid_finish.
    + (* Omitted by Euclid. *)
      euclid_apply (proposition_29'' a b f g h AB EF GK).
      euclid_apply (proposition_29' c d e f g k h CD EF GK).
      euclid_apply (equal_angles h f f k g EF GK).
      euclid_apply (equal_angles g a a h k AB GK).
      euclid_apply (proposition_27 a d g k AB CD GK).
      euclid_finish.
Qed.
End Prop30.

Print Assumptions p30_meet.
Print Assumptions parallel_transversal_meets.
Print Assumptions proposition_30.
