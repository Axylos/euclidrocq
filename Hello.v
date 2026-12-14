(** * Hello.v: a 10-minute Proof General workout

    Open this file in Emacs. Proof General starts coqtop the first time you
    step. The window splits into three panes:
      - this script
      - *goals*     what is left to prove
      - *response*  messages, errors and query results
    C-c C-l re-tiles the three panes if they get messed up.

    Processed text turns blue ("locked") and you can't edit it until you undo
    back past it. Follow the numbered steps in order. *)

(** ** 1. Stepping forward
    Put the cursor anywhere on this line and press M-n (or C-c C-n) once per
    sentence. Every sentence ends with a period. Watch the blue region grow. *)

Definition greeting : nat := 42.

Check greeting.            (* *response* shows: greeting : nat *)
Compute greeting + 1.      (* *response* shows: = 43 : nat *)

(** ** 2. Your first proof
    Keep pressing M-n. After [Proof.] the *goals* pane shows the goal, and
    after each tactic it shows what is left. *)

Theorem hello_world : forall n : nat, n + 0 = n.
Proof.
  intros n.                (* goal: n + 0 = n, with n in context *)
  induction n as [| k IH].
  - reflexivity.           (* base case: 0 + 0 = 0 *)
  - simpl.                 (* goal: S (k + 0) = S k *)
    rewrite IH.
    reflexivity.
Qed.

(** ** 3. Undo
    Press M-p (or C-c C-u) a few times. The blue region shrinks and the goals
    pane goes back to earlier states. Then step forward again with M-n.

    ** 4. Jump to a point
    Move the cursor to the [Qed.] line below and press C-c RET. Everything up
    to the cursor is processed at once. Move the cursor back up into proof 2
    and press C-c RET again: it undoes back to there. *)

Theorem and_swap : forall P Q : Prop, P /\ Q -> Q /\ P.
Proof.
  intros P Q [HP HQ].
  split.
  - exact HQ.
  - exact HP.
Qed.

(** ** 5. Seeing an error
    Uncomment the next proof (delete the opening and closing comment marks)
    and step into it. [reflexivity] fails because 2 + 2 is not 5; the error
    shows in *response* and the bad sentence is highlighted. Fix it to 4,
    or undo with M-p and comment it out again. *)

(*
Theorem bad_math : 2 + 2 = 5.
Proof. reflexivity. Qed.
*)

(** ** 6. Queries (work anywhere, nothing gets locked)
    With the cursor on a name such as [plus_n_O] or [and_swap]:
      C-c C-a C-c   Check:  show its type
      C-c C-a C-p   Print:  show its definition or proof term
      C-c C-a C-a   Search: find lemmas matching a pattern you type,
                    e.g. (_ + 0 = _)
    M-. on a name jumps to where it is defined (company-coq).

    ** 7. The whole buffer
      C-c C-b   process the whole file (goes all the way to the end)
      C-c C-r   retract: undo everything back to the start
      C-c C-.   move the cursor to the end of the blue region
      C-c C-c   interrupt a slow tactic
      C-c C-x   stop coqtop (stepping again restarts it)

    ** 8. company-coq extras
      - Arrows and quantifiers display as symbols (forall shows as ∀,
        -> as →, /\ as ∧). The file still stores plain ASCII.
      - Start typing a tactic, e.g. [rewr], and a completion popup appears. *)

Lemma practice : forall a b : nat, a + b = b + a.
Proof.
  (* Your turn. Hint: there's a library lemma for this. Find it with
     C-c C-a C-a and the pattern (_ + _ = _ + _), then use [apply] or
     [exact]. Or add [Require Import Lia.] at the top of the file and
     finish with the [lia] tactic. *)
Admitted.
