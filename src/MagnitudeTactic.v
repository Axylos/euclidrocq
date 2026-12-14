(** * MagnitudeTactic.v: [mag_linear], linear reasoning over magnitudes

    [mag_linear] proves quantifier-free goals that follow linearly from
    hypotheses about magnitudes: =, <, <=, >, >=, +, 0m and [mmul n] with a
    literal [n].  Several magnitude types may appear at once (lengths,
    angles, areas); each is decided separately.

    Method (reflection).  The hypotheses of one magnitude type are reified
    into syntax ([mexpr]); each side of each fact is normalised to a vector
    of atom multiplicities, so a fact reads  sum a_i x_i  R  sum b_i x_i
    with R one of <, <=.  Equations become two <= facts.  A Gallina
    Fourier-Motzkin procedure ([fm]) then eliminates atoms one by one:
    it only ever (1) multiplies a fact by a natural number, (2) adds two
    facts side by side, (3) cancels common summands from both sides, and
    (4) drops summands from the smaller side (the whole is greater than
    the part).  It succeeds when it reaches a fact  L < 0m.  Each step is
    proved sound from the class axioms ([fm_sound]), so the proof term is
    [check_sound env hs (vm_compute'd eq_refl)]: it uses only the
    [Magnitude] fields and lemmas of MagnitudeFacts.v. *)

Require Import List Bool Arith Lia.
Require Export SystemE.MagnitudeFacts.
Import ListNotations.

Module MagReflect.

Inductive mexpr : Type :=
| MAtom (i : nat)
| MZero
| MAdd (a b : mexpr)
| MMul (k : nat) (a : mexpr).

Inductive mrel : Type := RLt | RLe | REq.

Inductive mhyp : Type := MHyp (r : mrel) (a b : mexpr).

(** ** Vectors of multiplicities *)

Definition vec := list nat.

Fixpoint vadd (u v : vec) : vec :=
  match u, v with
  | [], _ => v
  | _, [] => u
  | a :: u', b :: v' => (a + b) :: vadd u' v'
  end.

Fixpoint vsub (u v : vec) : vec :=
  match u, v with
  | [], _ => []
  | _, [] => u
  | a :: u', b :: v' => (a - b) :: vsub u' v'
  end.

Fixpoint vmin (u v : vec) : vec :=
  match u, v with
  | a :: u', b :: v' => Nat.min a b :: vmin u' v'
  | _, _ => []
  end.

Definition vscale (k : nat) (u : vec) : vec := map (Nat.mul k) u.

Fixpoint single (i k : nat) : vec :=
  match i with
  | O => [k]
  | S i' => 0 :: single i' k
  end.

Definition vzero (u : vec) : bool := forallb (Nat.eqb 0) u.

Definition coef (x : nat) (u : vec) : nat := nth x u 0.

Fixpoint norm (e : mexpr) : vec :=
  match e with
  | MAtom i => single i 1
  | MZero => []
  | MAdd a b => vadd (norm a) (norm b)
  | MMul k a => vscale k (norm a)
  end.

(** ** Constraints  L R Rhs, strict when the flag is true *)

Definition cstr := (vec * vec * bool)%type.

Definition cancel (c : cstr) : cstr :=
  let '(l, r, s) := c in (vsub l r, vsub r l, s).

Definition cscale (k : nat) (c : cstr) : cstr :=
  let '(l, r, s) := c in (vscale k l, vscale k r, s && negb (Nat.eqb k 0)).

Definition cadd (c1 c2 : cstr) : cstr :=
  let '(l1, r1, s1) := c1 in let '(l2, r2, s2) := c2 in
  (vadd l1 l2, vadd r1 r2, s1 || s2).

Definition lhs (c : cstr) : vec := fst (fst c).
Definition rhs (c : cstr) : vec := snd (fst c).

Definition combine (x : nat) (c1 c2 : cstr) : cstr :=
  cancel (cadd (cscale (coef x (rhs c2)) c1) (cscale (coef x (lhs c1)) c2)).

Definition weaken (x : nat) (c : cstr) : cstr :=
  let '(l, r, s) := c in (vsub l (single x (coef x l)), r, s).

Definition taut (c : cstr) : bool :=
  let '(l, r, s) := c in negb s && vzero l.

Definition contra (c : cstr) : bool :=
  let '(l, r, s) := c in s && vzero r.

Definition upper x (c : cstr) : bool := Nat.ltb 0 (coef x (lhs c)).
Definition lower x (c : cstr) : bool := Nat.ltb 0 (coef x (rhs c)).

Definition elim (x : nat) (cs : list cstr) : list cstr :=
  let us := filter (upper x) cs in
  let ls := filter (lower x) cs in
  let rest := filter (fun c => negb (upper x c) && negb (lower x c)) cs in
  filter (fun c => negb (taut c))
    (rest ++ map (weaken x) us ++ flat_map (fun u => map (combine x u) ls) us).

(** Choose the atom whose elimination produces fewest combinations. *)
Definition width (cs : list cstr) : nat :=
  fold_right (fun c n => Nat.max n (Nat.max (length (lhs c)) (length (rhs c)))) 0 cs.

Definition cost (x : nat) (cs : list cstr) : option nat :=
  let u := length (filter (upper x) cs) in
  let l := length (filter (lower x) cs) in
  if Nat.eqb (u + l) 0 then None else Some (u * l + u).

Fixpoint pick_aux (n : nat) (cs : list cstr) (best : option (nat * nat)) :=
  match n with
  | O => best
  | S n' =>
      let best' :=
        match cost n' cs, best with
        | None, _ => best
        | Some k, None => Some (n', k)
        | Some k, Some (_, k') => if Nat.ltb k k' then Some (n', k) else best
        end in
      pick_aux n' cs best'
  end.

Definition pick (cs : list cstr) : option nat :=
  option_map fst (pick_aux (width cs) cs None).

(** Duplicate constraints are dropped after each elimination (vectors
    compared up to trailing zeros). *)
Fixpoint veqb (u v : vec) : bool :=
  match u, v with
  | [], _ => vzero v
  | _, [] => vzero u
  | a :: u', b :: v' => Nat.eqb a b && veqb u' v'
  end.

Definition cstr_eqb (c1 c2 : cstr) : bool :=
  let '(l1, r1, s1) := c1 in let '(l2, r2, s2) := c2 in
  veqb l1 l2 && veqb r1 r2 && Bool.eqb s1 s2.

Fixpoint dedup (acc cs : list cstr) : list cstr :=
  match cs with
  | [] => acc
  | c :: cs' => dedup (if existsb (cstr_eqb c) acc then acc else c :: acc) cs'
  end.

(** Fourier-Motzkin can grow the constraint set exponentially.  To fail fast
    instead of exhausting memory, [fm] gives up (answers [false], which is
    always sound) when the next elimination would leave more than
    [fm_budget] constraints. *)
Definition fm_budget := 3000.

Fixpoint fm (fuel : nat) (cs : list cstr) : bool :=
  if existsb contra cs then true else
  match fuel with
  | O => false
  | S f => match pick_aux (width cs) cs None with
           | None => false
           | Some (x, k) =>
               if Nat.ltb fm_budget (length cs + k) then false
               else fm f (dedup [] (elim x cs))
           end
  end.

Definition hyp_cstrs (h : mhyp) : list cstr :=
  match h with
  | MHyp RLt a b => [cancel (norm a, norm b, true)]
  | MHyp RLe a b => [cancel (norm a, norm b, false)]
  | MHyp REq a b => [cancel (norm a, norm b, false); cancel (norm b, norm a, false)]
  end.

Definition check (hs : list mhyp) : bool :=
  let cs := flat_map hyp_cstrs hs in fm (S (width cs)) cs.

(** ** Semantics and soundness *)

Section Sound.
Context {M : Type} `{Magnitude M}.
Local Open Scope mag_scope.

Fixpoint den (env : list M) (v : vec) : M :=
  match v, env with
  | c :: v', a :: env' => mmul c a + den env' v'
  | _, _ => 0m
  end.

Fixpoint interp_expr (env : list M) (e : mexpr) : M :=
  match e with
  | MAtom i => nth i env 0m
  | MZero => 0m
  | MAdd a b => interp_expr env a + interp_expr env b
  | MMul k a => mmul k (interp_expr env a)
  end.

Definition interp_hyp (env : list M) (h : mhyp) : Prop :=
  match h with
  | MHyp RLt a b => interp_expr env a < interp_expr env b
  | MHyp RLe a b => interp_expr env a <= interp_expr env b
  | MHyp REq a b => interp_expr env a = interp_expr env b
  end.

Fixpoint interp_imp (env : list M) (hs : list mhyp) : Prop :=
  match hs with
  | [] => False
  | h :: hs' => interp_hyp env h -> interp_imp env hs'
  end.

Definition holds (env : list M) (c : cstr) : Prop :=
  let '(l, r, s) := c in
  if s then den env l < den env r else den env l <= den env r.

Lemma den_nil env : den env [] = 0m.
Proof. destruct env; reflexivity. Qed.

Lemma den_env_nil v : den [] v = 0m.
Proof. destruct v; reflexivity. Qed.

Lemma den_vadd env u v : den env (vadd u v) = den env u + den env v.
Proof.
  revert env v; induction u as [|a u IH]; intros env v.
  - simpl. now rewrite den_nil, madd_0_l.
  - destruct v as [|b v]; simpl.
    + now rewrite den_nil, madd_0_r.
    + destruct env as [|e env]; simpl; [now rewrite madd_0_l|].
      rewrite mmul_add_n, IH. apply madd_swap.
Qed.

Lemma den_vscale env k u : den env (vscale k u) = mmul k (den env u).
Proof.
  revert env; induction u as [|a u IH]; intros env.
  - simpl. rewrite den_nil, mmul_zero. reflexivity.
  - destruct env as [|e env]; simpl; [now rewrite mmul_zero|].
    rewrite mmul_madd, mmul_mul. f_equal. apply IH.
Qed.

Lemma den_split env u v : den env u = den env (vmin u v) + den env (vsub u v).
Proof.
  revert env v; induction u as [|a u IH]; intros env v.
  - simpl. rewrite !den_nil. now rewrite madd_0_l.
  - destruct v as [|b v]; simpl.
    + now rewrite den_nil, madd_0_l.
    + destruct env as [|e env]; simpl; [now rewrite madd_0_l|].
      rewrite (IH env v). replace a with (Nat.min a b + (a - b))%nat at 1 by lia.
      rewrite mmul_add_n. apply madd_swap.
Qed.

Lemma vmin_comm u v : vmin u v = vmin v u.
Proof.
  revert v; induction u as [|a u IH]; intros [|b v]; simpl; auto.
  now rewrite Nat.min_comm, IH.
Qed.

Lemma den_vzero env v : vzero v = true -> den env v = 0m.
Proof.
  revert env; induction v as [|a v IH]; intros env Z; [apply den_nil|].
  unfold vzero in Z; simpl in Z. apply andb_true_iff in Z as [Z1 Z2].
  destruct a; [|discriminate].
  destruct env as [|e env]; simpl; [reflexivity|].
  rewrite madd_0_l. now apply IH.
Qed.

Lemma den_single env i : den env (single i 1) = nth i env 0m.
Proof.
  revert env; induction i as [|i IH]; intros [|e env]; simpl; auto;
    rewrite ?den_nil, ?madd_0_r, ?madd_0_l; auto.
Qed.

Lemma norm_ok env e : interp_expr env e = den env (norm e).
Proof.
  induction e; simpl.
  - now rewrite den_single.
  - now rewrite den_nil.
  - now rewrite den_vadd, IHe1, IHe2.
  - now rewrite den_vscale, IHe.
Qed.

Lemma den_vsub_le env u v : den env (vsub u v) <= den env u.
Proof.
  pose proof (mle_add_l (den env (vsub u v)) (den env (vmin u v))) as L.
  now rewrite <- den_split in L.
Qed.

Lemma holds_cancel env c : holds env c -> holds env (cancel c).
Proof.
  destruct c as [[l r] s]; simpl.
  rewrite (den_split env l r), (den_split env r l), (vmin_comm r l).
  destruct s; [apply madd_lt_cancel_l | apply madd_le_cancel_l].
Qed.

Lemma holds_scale env k c : holds env c -> holds env (cscale k c).
Proof.
  destruct c as [[l r] s]; simpl. rewrite !den_vscale.
  destruct s; simpl.
  - destruct (Nat.eqb_spec k 0) as [->|N]; simpl.
    + intros _. now right.
    + now apply mmul_lt_mono.
  - apply mmul_le_mono.
Qed.

Lemma holds_add env c1 c2 : holds env c1 -> holds env c2 -> holds env (cadd c1 c2).
Proof.
  destruct c1 as [[l1 r1] s1], c2 as [[l2 r2] s2]; simpl. rewrite !den_vadd.
  destruct s1, s2; simpl; intros.
  - now apply madd_lt_mono.
  - now apply madd_lt_le_mono.
  - now apply madd_le_lt_mono.
  - now apply madd_le_mono.
Qed.

Lemma holds_combine env x c1 c2 :
  holds env c1 -> holds env c2 -> holds env (combine x c1 c2).
Proof.
  intros. unfold combine. apply holds_cancel, holds_add; now apply holds_scale.
Qed.

Lemma holds_weaken env x c : holds env c -> holds env (weaken x c).
Proof.
  destruct c as [[l r] s]; simpl. pose proof (den_vsub_le env l (single x (coef x l))).
  destruct s; intro; [eapply mle_lt_trans | eapply mle_trans]; eauto.
Qed.

Lemma holds_contra env c : holds env c -> contra c = true -> False.
Proof.
  destruct c as [[l r] s]; simpl. intros Hc C.
  apply andb_true_iff in C as [-> Z]. rewrite (den_vzero env r Z) in Hc.
  exact (mzero_least _ Hc).
Qed.

Lemma elim_sound env x cs :
  Forall (holds env) cs -> Forall (holds env) (elim x cs).
Proof.
  rewrite !Forall_forall. intros Hcs c Hc. unfold elim in Hc.
  apply filter_In in Hc as [Hc _].
  apply in_app_iff in Hc as [Hc|Hc].
  - apply filter_In in Hc as [Hc _]. auto.
  - apply in_app_iff in Hc as [Hc|Hc].
    + apply in_map_iff in Hc as (u & <- & Hu). apply filter_In in Hu as [Hu _].
      auto using holds_weaken.
    + apply in_flat_map in Hc as (u & Hu & Hc). apply in_map_iff in Hc as (l & <- & Hl).
      apply filter_In in Hu as [Hu _]. apply filter_In in Hl as [Hl _].
      auto using holds_combine.
Qed.

Lemma dedup_sound env acc cs :
  Forall (holds env) acc -> Forall (holds env) cs ->
  Forall (holds env) (dedup acc cs).
Proof.
  revert acc; induction cs as [|c cs IH]; simpl; intros acc Ha Hcs; [exact Ha|].
  inversion Hcs; subst. apply IH; [|assumption].
  destruct (existsb (cstr_eqb c) acc); [exact Ha | now constructor].
Qed.

Lemma fm_sound env fuel cs : Forall (holds env) cs -> fm fuel cs = true -> False.
Proof.
  revert cs; induction fuel as [|f IH]; intros cs Hcs F; simpl in F;
    destruct (existsb contra cs) eqn:E.
  1,3: apply existsb_exists in E as (c & Hc & C);
       rewrite Forall_forall in Hcs; exact (holds_contra env c (Hcs c Hc) C).
  - discriminate.
  - destruct (pick_aux (width cs) cs None) as [[x k]|]; [|discriminate].
    destruct (Nat.ltb fm_budget (length cs + k)); [discriminate|].
    apply (IH _ (dedup_sound env [] _ (Forall_nil _) (elim_sound env x cs Hcs)) F).
Qed.

Lemma hyp_cstrs_sound env h : interp_hyp env h -> Forall (holds env) (hyp_cstrs h).
Proof.
  destruct h as [[] a b]; cbn [interp_hyp hyp_cstrs]; rewrite !norm_ok; intro Hh.
  - constructor; [|constructor]. apply (holds_cancel env (_, _, true)). exact Hh.
  - constructor; [|constructor]. apply (holds_cancel env (_, _, false)). exact Hh.
  - constructor; [|constructor; [|constructor]];
      [apply (holds_cancel env (norm a, norm b, false))
      |apply (holds_cancel env (norm b, norm a, false))]; cbn [holds]; right; auto.
Qed.

Lemma interp_imp_intro env hs :
  (Forall (interp_hyp env) hs -> False) -> interp_imp env hs.
Proof.
  induction hs as [|h hs IH]; simpl; intros F.
  - now apply F.
  - intro Hh. apply IH. intro Hs. apply F. now constructor.
Qed.

Theorem check_sound env hs : check hs = true -> interp_imp env hs.
Proof.
  intro C. apply interp_imp_intro. intro Hs. unfold check in C.
  apply (fm_sound env _ _ ) in C; [exact C|].
  rewrite Forall_forall in *. intros c Hc.
  apply in_flat_map in Hc as (h & Hh & Hc).
  pose proof (hyp_cstrs_sound env h (Hs h Hh)) as F.
  rewrite Forall_forall in F. auto.
Qed.

End Sound.

(** ** Reification *)

Ltac is_litb n :=
  lazymatch n with
  | O => constr:(true)
  | S ?m => is_litb m
  | _ => constr:(false)
  end.

Ltac in_list x l :=
  lazymatch l with
  | cons ?y ?l' => first [constr_eq x y | in_list x l']
  end.

Ltac add_atom x env :=
  match constr:(tt) with
  | _ => let _ := match constr:(tt) with _ => in_list x env end in env
  | _ => constr:(cons x env)
  end.

Ltac atoms_term t env :=
  lazymatch t with
  | madd ?a ?b => let env := atoms_term a env in atoms_term b env
  | mzero => env
  | mmul ?n ?a =>
      let b := is_litb n in
      lazymatch b with
      | true => atoms_term a env
      | false => add_atom t env
      end
  | _ => add_atom t env
  end.

Ltac atoms_goal G env :=
  lazymatch G with
  | False => env
  | (mlt ?a ?b \/ ?a = ?b) -> ?G' =>
      let env := atoms_term a env in let env := atoms_term b env in atoms_goal G' env
  | mlt ?a ?b -> ?G' =>
      let env := atoms_term a env in let env := atoms_term b env in atoms_goal G' env
  | (?a = ?b) -> ?G' =>
      let env := atoms_term a env in let env := atoms_term b env in atoms_goal G' env
  end.

Ltac lookup x l :=
  lazymatch l with
  | cons ?y ?l' =>
      match constr:(tt) with
      | _ => let _ := match constr:(tt) with _ => constr_eq x y end in constr:(O)
      | _ => let n := lookup x l' in constr:(S n)
      end
  end.

Ltac reify_term t env :=
  lazymatch t with
  | madd ?a ?b =>
      let a' := reify_term a env in let b' := reify_term b env in constr:(MAdd a' b')
  | mzero => constr:(MZero)
  | mmul ?n ?a =>
      let b := is_litb n in
      lazymatch b with
      | true => let a' := reify_term a env in constr:(MMul n a')
      | false => let i := lookup t env in constr:(MAtom i)
      end
  | _ => let i := lookup t env in constr:(MAtom i)
  end.

Ltac reify_goal G env :=
  lazymatch G with
  | False => constr:(@nil mhyp)
  | (mlt ?a ?b \/ ?a = ?b) -> ?G' =>
      let a' := reify_term a env in let b' := reify_term b env in
      let r := reify_goal G' env in constr:(cons (MHyp RLe a' b') r)
  | mlt ?a ?b -> ?G' =>
      let a' := reify_term a env in let b' := reify_term b env in
      let r := reify_goal G' env in constr:(cons (MHyp RLt a' b') r)
  | (?a = ?b) -> ?G' =>
      let a' := reify_term a env in let b' := reify_term b env in
      let r := reify_goal G' env in constr:(cons (MHyp REq a' b') r)
  end.

(** Decide the goal [False] using the hypotheses of magnitude type [M]. *)
Ltac solve_type M inst :=
  repeat match goal with
         | H : @mlt M _ _ _ |- _ => revert H
         | H : @mlt M _ ?a ?b \/ ?a = ?b |- _ => revert H
         | H : @eq M _ _ |- _ => revert H
         end;
  lazymatch goal with
  | |- ?G =>
      let env := atoms_goal G (@nil M) in
      let hs := reify_goal G env in
      change (@interp_imp M inst env hs);
      apply (@check_sound M inst env hs);
      vm_compute; reflexivity
  end.

End MagReflect.

(** ** The tactic *)

Ltac mag_prep :=
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : ~ (mlt ?a ?b \/ ?a = ?b) |- _ => apply mnot_le_lt in H
         | H : ~ mlt ?a ?b |- _ => apply mnot_lt_le in H
         | H : (mlt ?a ?b \/ ?a = ?b) -> False |- _ => apply mnot_le_lt in H
         | H : mlt ?a ?b -> False |- _ => apply mnot_lt_le in H
         end;
  repeat match goal with
         | H : ?a = ?b -> False |- _ => change (a <> b) in H
         end;
  repeat match goal with
         | H : ?a <> ?b |- _ =>
             let T := type of a in
             let inst := constr:(_ : Magnitude T) in
             destruct (@mneq_cases T inst a b H); clear H
         end.

Ltac mag_close :=
  mag_prep;
  match goal with
  | H : @mlt ?M ?inst _ _ |- _ => MagReflect.solve_type M inst
  | H : @mlt ?M ?inst _ _ \/ _ |- _ => MagReflect.solve_type M inst
  | H : @eq ?M _ _ |- _ =>
      let inst := constr:(_ : Magnitude M) in MagReflect.solve_type M inst
  end.

Ltac mag_linear :=
  intros;
  lazymatch goal with
  | |- _ /\ _ => split; mag_linear
  | |- True => exact I
  | |- False => mag_close
  | |- mlt ?a ?b \/ ?a = ?b => apply mle_by_contra; intro; mag_close
  | |- mlt ?a ?b => apply mlt_by_contra; intro; mag_close
  | |- @eq ?T ?a ?b =>
      let inst := constr:(_ : Magnitude T) in
      apply (@mle_antisym T inst); mag_linear
  | |- ~ _ => intro; mag_close
  end.
