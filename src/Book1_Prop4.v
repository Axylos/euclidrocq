(** * Euclid, Elements, Book I, Proposition 4

    "If two triangles have the two sides equal to two sides respectively,
    and have the angles contained by the equal straight lines equal, they
    will also have the base equal to the base, the triangle will be equal
    to the triangle, and the remaining angles will be equal to the
    remaining angles respectively, namely those which the equal sides
    subtend."

    Port of LeanEuclid's Book/Prop04.lean, the first use of
    superposition.

    LeanEuclid's [superposition] axiom copies all three angles of the
    triangle.  Ours is the errata rule (SystemE_Core.v, §3.7), which
    copies the three sides and only the angle at the second vertex.
    [superposition_full] below derives LeanEuclid's form from ours by
    superposing the same triangle three times, each time with a different
    vertex in the second slot, and identifying the copies by SSS
    uniqueness ([sss_point_eq], proved from the circle rules).  The proof
    of I.4 itself then follows LeanEuclid's steps:
      - superpose abc on de, with c on the side of f (C.N. 4);
      - b falls on e, since ab = de;
      - the angle at d of the copy is ∠edf;
      - so the copy of c falls on f (LeanEuclid asserts first that the
        lines dc' and df coincide; [sas_point_eq] does both at once);
      - the remaining sides and angles are those of the copy. *)

From SystemE Require Import Tactics.

Section Prop4.
Context `{SystemE}.
Open Scope mag_scope.

(** LeanEuclid's [superposition] axiom, derived from the errata rule. *)
Lemma superposition_full : forall (a b c d g h : Point) (AB BC AC L : Line),
  form_triangle a b c AB BC AC /\ distinct_points_on_line d g L /\ ~ on_line h L ->
  exists (b' c' : Point) (BC' AC' : Line),
    angle b a c = angle b' d c' /\ angle a c b = angle d c' b' /\
    angle c b a = angle c' b' d /\
    length a b = length d b' /\ length b c = length b' c' /\
    length c a = length c' d /\ on_line b' L /\ ~ between b' d g /\
    same_side c' h L /\ distinct_points_on_line b' c' BC' /\
    distinct_points_on_line d c' AC'.
Proof.
  euclid_intros.
  (* the copy (d, b', c'), with the angle at b' *)
  euclid_apply (superposition a b c d g h L) as b' c'.
  (* the angle at d: superpose (b, a, c) with b on b'; a falls on d,
     and c on c' *)
  euclid_apply (superposition b a c b' d h L) as a1 c1.
  euclid_apply (same_ray_eq b' a1 d L).
  euclid_apply (sss_point_eq d b' c1 c' L).
  (* the angle at c': superpose (a, c, b) on the line dc' *)
  euclid_assert (d <> b').
  euclid_apply (line_from_points d c') as AC'.
  euclid_apply (superposition a c b d c' b' AC') as c2 b2.
  euclid_apply (same_ray_eq d c2 c' AC').
  euclid_apply (sss_point_eq d c' b2 b' AC').
  euclid_apply (line_from_points b' c') as BC'.
  exists b', c', BC', AC'.
  euclid_finish.
Qed.

Theorem proposition_4 : forall (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  form_triangle a b c AB BC AC /\ form_triangle d e f DE EF DF /\
  length a b = length d e /\ length a c = length d f /\
  angle b a c = angle e d f ->
  length b c = length e f /\ angle a b c = angle d e f /\
  angle a c b = angle d f e.
Proof.
  euclid_intros.
  euclid_apply (superposition_full a b c d e f AB BC AC DE) as b' c' BC' DC'.
  euclid_assert (b' = e).
  euclid_assert (angle e d c' = angle e d f).
  euclid_assert (c' = f).
  euclid_finish.
Qed.

End Prop4.

Print Assumptions superposition_full.
Print Assumptions proposition_4.
