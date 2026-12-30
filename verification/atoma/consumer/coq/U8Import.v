(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* An independent interpretation of a byte export that calls the one function
   of one imported sibling file. The inputs are the bytes of both files and the
   file name under which the helper was supplied. The helper body and the
   postcondition use the single-file profile of U8Source unchanged. *)
From Coq Require Import List String Ascii Arith Bool.
Require ScalarSource U8Source.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(* Skip blanks and ordinary line comments, but never documentation. *)
Fixpoint skip (fuel : nat) (bytes : list nat) : list nat :=
  match fuel, bytes with
  | S _, 47 :: 47 :: 47 :: _ => bytes
  | S _, 47 :: 47 :: 33 :: _ => bytes
  | S fuel', 47 :: 47 :: rest => skip fuel' (ScalarSource.after_comment rest)
  | S fuel', c :: rest => if ScalarSource.white c then skip fuel' rest else bytes
  | _, _ => bytes
  end.

Fixpoint strip (prefix : string) (bytes : list nat) : option (list nat) :=
  match prefix, bytes with
  | EmptyString, _ => Some bytes
  | String p prefix', c :: rest =>
      if nat_of_ascii p =? c then strip prefix' rest else None
  | _, [] => None
  end.

Definition mark (text : string) (bytes : list nat) : option (list nat) :=
  strip text (skip (List.length bytes) bytes).
Definition word (bytes : list nat) : string * list nat :=
  ScalarSource.take_word (skip (List.length bytes) bytes).

(* Read const <alias> = @import("<stem>.zig"); from the first bytes. No blank
   is skipped after the at sign or inside the quotes. The remaining bytes go to
   the U8Source lexer, which has no token for a quote, an at sign or an equals
   sign, so a second import cannot follow. *)
Definition parse_import (bytes : list nat) : option (string * string * list nat) :=
  let '(const, after_const) := word bytes in
  let '(alias, after_alias) := word after_const in
  match mark "=" after_alias with
  | Some after_equals =>
      match mark "@import" after_equals with
      | Some after_import =>
          match mark "(" after_import with
          | Some after_open =>
              match mark """" after_open with
              | Some name =>
                  let '(stem, after_stem) := ScalarSource.take_word name in
                  match strip ".zig""" after_stem with
                  | Some after_name =>
                      match mark ")" after_name with
                      | Some after_close =>
                          match mark ";" after_close with
                          | Some rest =>
                              if String.eqb const "const" && U8Source.identifier alias &&
                                 negb (String.eqb stem EmptyString) && U8Source.letters stem
                              then Some (alias, (stem ++ ".zig")%string, rest) else None
                          | None => None
                          end
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition well_formed (bytes : list nat) : bool :=
  (List.length bytes <=? 2048) && U8Source.valid_bytes bytes.

(* Exactly one public function, with no documentation and no declaration that
   could import or call anything. Its body must depend on its parameter. *)
Definition parse_helper (bytes : list nat) : option (string * U8Source.expression) :=
  if well_formed bytes then
    match option_map U8Source.symbols (U8Source.lex (List.length bytes) bytes) with
    | Some (Some ("pub" :: "fn" :: name :: "(" :: parameter :: ":" :: "u8" :: ")" ::
                  "u8" :: "{" :: "return" :: rest)) =>
        if U8Source.identifier name && U8Source.identifier parameter &&
           negb (String.eqb name parameter)
        then match U8Source.parse_return parameter rest with
             | Some (e, [";"; "}"]) =>
                 if U8Source.has_byte_operand e then Some (name, e) else None
             | _ => None
             end
        else None
    | _ => None
    end
  else None.

(* The caller's expression keeps the call as a node of its own. *)
Inductive expression :=
| parameter_value
| byte_constant (value : nat)
| helper_call (argument : expression)
| wrapping_add (lhs rhs : expression)
| range_branch (low high : nat) (yes no : expression).

Definition has_byte_operand (e : expression) : bool :=
  match e with byte_constant _ => false | _ => true end.

Fixpoint calls (e : expression) : nat :=
  match e with
  | parameter_value | byte_constant _ => 0
  | helper_call argument => S (calls argument)
  | wrapping_add lhs rhs => calls lhs + calls rhs
  | range_branch _ _ yes no => calls yes + calls no
  end.

(* The names a caller may use: its import, the helper's function, its input. *)
Record scope := Scope { alias : string; callee : string; parameter : string }.

Definition parse_atom (s : scope)
    (parse_group : list string -> option (expression * list string))
    (tokens : list string) : option (expression * list string) :=
  match tokens with
  | [] => None
  | "(" :: rest =>
      match parse_group rest with
      | Some (inner, ")" :: tail) => Some (inner, tail)
      | _ => None
      end
  | word :: rest =>
      if String.eqb word (parameter s) then Some (parameter_value, rest) else
      if String.eqb word (alias s) then
        match rest with
        | "." :: name :: "(" :: argument :: ")" :: tail =>
            if String.eqb name (callee s) && String.eqb argument (parameter s)
            then Some (helper_call parameter_value, tail) else None
        | _ => None
        end
      else option_map (fun n => (byte_constant n, rest)) (U8Source.byte_literal word)
  end.

(* The bounds and associativity are those of U8Source. *)
Fixpoint parse_chain (fuel : nat)
    (atom : list string -> option (expression * list string))
    (lhs : expression) (tokens : list string) : option (expression * list string) :=
  match tokens with
  | "+%" :: rest =>
      match fuel, atom rest with
      | S fuel', Some (rhs, tail) =>
          if has_byte_operand lhs || has_byte_operand rhs
          then parse_chain fuel' atom (wrapping_add lhs rhs) tail else None
      | _, _ => None
      end
  | _ => Some (lhs, tokens)
  end.

Fixpoint parse_expression (depth : nat) (s : scope)
    (tokens : list string) : option (expression * list string) :=
  match depth with
  | 0 => None
  | S depth' =>
      let atom := parse_atom s (fun ts => parse_expression depth' s ts) in
      match atom tokens with
      | Some (first, rest) => parse_chain 32 atom first rest
      | None => None
      end
  end.

Definition parse_return (s : scope) (tokens : list string)
    : option (expression * list string) :=
  match tokens with
  | "if" :: "(" :: lhs :: ">=" :: lower :: "and" :: rhs :: "<" :: upper :: ")" :: rest =>
      if String.eqb (parameter s) lhs && String.eqb (parameter s) rhs
      then match U8Source.bounds lower upper, parse_expression 16 s rest with
           | Some (low, high), Some (yes, "else" :: other) =>
               match parse_expression 16 s other with
               | Some (no, tail) =>
                   if has_byte_operand yes && has_byte_operand no
                   then Some (range_branch low high yes no, tail) else None
               | _ => None
               end
           | _, _ => None
           end
      else None
  | _ => parse_expression 16 s tokens
  end.

Record program := Program
  { caller : expression; helper : U8Source.expression; post : U8Source.contract }.

Definition parse_caller (import function : string) (body : U8Source.expression)
    (line : list nat) (tokens : list string) : option (string * program) :=
  match tokens with
  | "export" :: "fn" :: name :: "(" :: input :: ":" :: "u8" :: ")" ::
    "callconv" :: "(" :: "." :: "c" :: ")" :: "u8" :: "{" :: "return" :: rest =>
      if U8Source.identifier name && U8Source.identifier input && negb (String.eqb name input) &&
         negb (String.eqb import name) && negb (String.eqb import input)
      then match parse_return (Scope import function input) rest,
                 U8Source.parse_contract input line with
           | Some (e, [";"; "}"]), Some n =>
               if calls e =? 1 then Some (name, Program e body n) else None
           | _, _ => None
           end
      else None
  | _ => None
  end.

Definition parse_named (source : list nat) (file : string) (bytes : list nat)
    : option (string * program) :=
  if well_formed source then
    match parse_import source, parse_helper bytes with
    | Some (import, imported, rest), Some (function, body) =>
        if String.eqb imported file then
          match U8Source.lex (List.length rest) rest with
          | Some (U8Source.documentation line :: tokens) =>
              match U8Source.symbols tokens with
              | Some ts => parse_caller import function body line ts
              | None => None
              end
          | _ => None
          end
        else None
    | _, _ => None
    end
  else None.

Definition parse (source : list nat) (file : string) (bytes : list nat) : option program :=
  option_map snd (parse_named source file bytes).

(* A call evaluates its argument and then the helper's own body. *)
Fixpoint evaluate (call : nat -> nat) (e : expression) (x : nat) : nat :=
  match e with
  | parameter_value => x
  | byte_constant n => n
  | helper_call argument => call (evaluate call argument x)
  | wrapping_add lhs rhs => (evaluate call lhs x + evaluate call rhs x) mod 256
  | range_branch low high yes no =>
      if (low <=? x) && (x <? high) then evaluate call yes x else evaluate call no x
  end.

Definition meaning (p : program) (x : nat) : nat :=
  evaluate (U8Source.evaluate (helper p)) (caller p) x.

Definition run (source : list nat) (file : string) (bytes : list nat) (x : nat)
    : option (nat * nat) :=
  match parse source file bytes with
  | Some p => Some (meaning p x, U8Source.expected (post p) x)
  | None => None
  end.

Definition check (source : list nat) (file : string) (bytes : list nat)
    (body spec : nat -> nat) : option (bool * bool) :=
  match parse source file bytes with
  | None => None
  | Some p =>
      let domain := seq 0 256 in
      Some (forallb (fun x => Nat.eqb (meaning p x) (body x)) domain,
            forallb (fun x => Nat.eqb (U8Source.expected (post p) x) (spec x)) domain)
  end.

Theorem check_agrees : forall source file bytes body spec,
  check source file bytes body spec = Some (true, true) ->
  forall x, x < 256 -> run source file bytes x = Some (body x, spec x).
Proof.
  intros source file bytes body spec H x Hx.
  unfold check in H. unfold run.
  destruct (parse source file bytes) as [p|]; [|discriminate].
  pose proof (f_equal (fun verdict =>
    match verdict with Some (b, _) => b | None => false end) H) as Hbody.
  pose proof (f_equal (fun verdict =>
    match verdict with Some (_, s) => s | None => false end) H) as Hspec.
  change (forallb (fun i => Nat.eqb (meaning p i) (body i)) (seq 0 256) = true) in Hbody.
  change (forallb (fun i => Nat.eqb (U8Source.expected (post p) i) (spec i)) (seq 0 256) = true) in Hspec.
  assert (Hin : In x (seq 0 256)).
  { apply in_seq. split; [apply Nat.le_0_l | exact Hx]. }
  rewrite forallb_forall in Hbody, Hspec.
  specialize (Hbody x Hin). specialize (Hspec x Hin).
  apply Nat.eqb_eq in Hbody. apply Nat.eqb_eq in Hspec.
  now rewrite Hbody, Hspec.
Qed.

(* An interpreted module names the supplied helper file in its own import. *)
Theorem run_binds_import : forall source file bytes x result,
  run source file bytes x = Some result ->
  exists import rest, parse_import source = Some (import, file, rest).
Proof.
  intros source file bytes x result H.
  unfold run, parse, parse_named in H.
  destruct (well_formed source); [|discriminate].
  destruct (parse_import source) as [[[import imported] rest]|]; [|discriminate].
  destruct (parse_helper bytes) as [[function body]|]; [|discriminate].
  destruct (String.eqb imported file) eqn:E; [|discriminate].
  apply String.eqb_eq in E. subst imported. now exists import, rest.
Qed.
