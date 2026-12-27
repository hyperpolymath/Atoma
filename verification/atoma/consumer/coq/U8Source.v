(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* An independent interpretation of the closed one-export byte profile. *)
From Coq Require Import List String Ascii Arith Bool.
Require ScalarSource.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(* Allow only printable ASCII, tab, LF and CRLF, including inside comments. *)
Fixpoint valid_bytes (bytes : list nat) : bool :=
  match bytes with
  | [] => true
  | 13 :: 10 :: rest => valid_bytes rest
  | c :: rest =>
      ((c =? 9) || (c =? 10) || ((32 <=? c) && (c <=? 126))) &&
      valid_bytes rest
  end.

Inductive token :=
| symbol (text : string)
| documentation (line : list nat).

Fixpoint comment_line (bytes : list nat) : list nat * list nat :=
  match bytes with
  | [] => ([], [])
  | 10 :: rest => ([], rest)
  | c :: rest =>
      let '(line, tail) := comment_line rest in (c :: line, tail)
  end.

Definition next_symbol (bytes : list nat) : option (string * list nat) :=
  match bytes with
  | [] => None
  | 43 :: 37 :: rest => Some ("+%", rest)
  | 62 :: 61 :: rest => Some (">=", rest)
  | 60 :: rest => Some ("<", rest)
  | c :: rest =>
      if ScalarSource.wordchar c then Some (ScalarSource.take_word bytes)
      else if existsb (Nat.eqb c) [40; 41; 46; 58; 59; 123; 125]
           then Some (String (ascii_of_nat c) EmptyString, rest)
           else None
  end.

Fixpoint lex (fuel : nat) (bytes : list nat) : option (list token) :=
  match fuel, bytes with
  | _, [] => Some []
  | 0, _ => None
  | S fuel', 47 :: 47 :: 47 :: rest =>
      let '(line, tail) := comment_line rest in
      option_map (cons (documentation line)) (lex fuel' tail)
  | S _, 47 :: 47 :: 33 :: _ => None
  | S fuel', 47 :: 47 :: rest =>
      lex fuel' (ScalarSource.after_comment rest)
  | S fuel', c :: rest =>
      if ScalarSource.white c then lex fuel' rest else
      match next_symbol bytes with
      | Some (text, tail) => option_map (cons (symbol text)) (lex fuel' tail)
      | None => None
      end
  end.

Fixpoint symbols (tokens : list token) : option (list string) :=
  match tokens with
  | [] => Some []
  | symbol text :: rest => option_map (cons text) (symbols rest)
  | documentation _ :: _ => None
  end.

Fixpoint letters (text : string) : bool :=
  match text with
  | EmptyString => true
  | String c rest => ScalarSource.letter (nat_of_ascii c) && letters rest
  end.

Definition identifier (text : string) : bool :=
  (* The restricted alphabet also excludes numeric primitive type names. *)
  let reserved :=
    ["_"; "addrspace"; "align"; "allowzero"; "and"; "anyerror"; "anyframe";
     "anyopaque"; "anytype"; "asm"; "async"; "await"; "bool"; "break";
     "c_char"; "c_int"; "c_long"; "c_longdouble"; "c_longlong"; "c_short";
     "c_uint"; "c_ulong"; "c_ulonglong"; "c_ushort"; "callconv"; "catch";
     "comptime"; "comptime_float"; "comptime_int"; "const"; "continue";
     "defer"; "else"; "enum"; "errdefer"; "error"; "export"; "extern";
     "false"; "fn"; "for"; "if"; "inline"; "isize"; "linksection"; "noalias";
     "noinline"; "noreturn"; "nosuspend"; "null"; "opaque"; "or"; "orelse";
     "packed"; "pub"; "resume"; "return"; "struct"; "suspend"; "switch";
     "test"; "threadlocal"; "true"; "try"; "type"; "undefined"; "union";
     "unreachable"; "usize"; "usingnamespace"; "var"; "void"; "volatile";
     "while"] in
  negb (String.eqb text EmptyString) && letters text &&
  negb (existsb (String.eqb text) reserved).

Definition byte_literal (text : string) : option nat :=
  let leading_zero := match text with
                      | String c (String _ _) => nat_of_ascii c =? 48
                      | _ => false
                      end in
  if leading_zero then None else
  match ScalarSource.decimal text with
  | Some n => if n <? 256 then Some n else None
  | None => None
  end.

Fixpoint contract_word (bytes : list nat) : string * list nat :=
  match bytes with
  | [] => (EmptyString, [])
  | c :: rest =>
      if ScalarSource.white c then (EmptyString, bytes) else
      let '(word, tail) := contract_word rest in
      (String (ascii_of_nat c) word, tail)
  end.

Fixpoint contract_words (fuel : nat) (bytes : list nat) : option (list string) :=
  match fuel, bytes with
  | _, [] => Some []
  | 0, _ => None
  | S fuel', c :: rest =>
      if ScalarSource.white c then contract_words fuel' rest else
      let '(word, tail) := contract_word bytes in
      option_map (cons word) (contract_words fuel' tail)
  end.

Inductive contract :=
| add_everywhere (amount : nat)
| add_in_range (low high amount : nat).

Definition bounds (lower upper : string) : option (nat * nat) :=
  match byte_literal lower, byte_literal upper with
  | Some low, Some high => if low <? high then Some (low, high) else None
  | _, _ => None
  end.

Definition parse_contract (parameter : string) (line : list nat) : option contract :=
  match contract_words (List.length line) line with
  | Some ["@ensures"; "result"; "=="; name; "+%"; literal] =>
      if String.eqb parameter name then option_map add_everywhere (byte_literal literal) else None
  | Some ["@ensures"; "result"; "=="; "if"; lower; "<="; name; "<"; upper;
          "then"; yes; "+%"; literal; "else"; no] =>
      if String.eqb parameter name && String.eqb parameter yes && String.eqb parameter no
      then match bounds lower upper, byte_literal literal with
           | Some (low, high), Some amount => Some (add_in_range low high amount)
           | _, _ => None
           end
      else None
  | _ => None
  end.

Inductive expression :=
| parameter_value
| byte_constant (value : nat)
| wrapping_add (lhs rhs : expression)
| range_branch (low high : nat) (yes no : expression).

Definition has_byte_operand (e : expression) : bool :=
  match e with byte_constant _ => false | _ => true end.

Definition parse_atom (parameter : string)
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
      if String.eqb word parameter then Some (parameter_value, rest) else
      option_map (fun n => (byte_constant n, rest)) (byte_literal word)
  end.

(* Fold successive additions to the left. A grouped expression is parsed
   separately as an atom. A plus requires an already typed byte operand. *)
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

Fixpoint parse_expression (depth : nat) (parameter : string)
    (tokens : list string) : option (expression * list string) :=
  match depth with
  | 0 => None
  | S depth' =>
      let atom := parse_atom parameter (fun ts => parse_expression depth' parameter ts) in
      match atom tokens with
      | Some (first, rest) => parse_chain 32 atom first rest
      | None => None
      end
  end.

(* A branch is the entire return expression. Neither arm may hide a call,
   a nested conditional, or an expression with no runtime byte operand. *)
Definition parse_return (parameter : string) (tokens : list string)
    : option (expression * list string) :=
  match tokens with
  | "if" :: "(" :: lhs :: ">=" :: lower :: "and" :: rhs :: "<" :: upper :: ")" :: rest =>
      if String.eqb parameter lhs && String.eqb parameter rhs
      then match bounds lower upper, parse_expression 16 parameter rest with
           | Some (low, high), Some (yes, "else" :: other) =>
               match parse_expression 16 parameter other with
               | Some (no, tail) =>
                   if has_byte_operand yes && has_byte_operand no
                   then Some (range_branch low high yes no, tail) else None
               | _ => None
               end
           | _, _ => None
           end
      else None
  | _ => parse_expression 16 parameter tokens
  end.

Definition parse_module (line : list nat) (tokens : list string)
    : option (string * (expression * contract)) :=
  match tokens with
  | "export" :: "fn" :: name :: "(" :: parameter :: ":" :: "u8" :: ")" ::
    "callconv" :: "(" :: "." :: "c" :: ")" :: "u8" :: "{" :: "return" :: rest =>
      if identifier name && identifier parameter && negb (String.eqb name parameter)
      then match parse_return parameter rest, parse_contract parameter line with
           | Some (e, [";"; "}"]), Some n => Some (name, (e, n))
           | _, _ => None
           end
      else None
  | _ => None
  end.

Definition parse_named (bytes : list nat) : option (string * (expression * contract)) :=
  if (List.length bytes <=? 2048) && valid_bytes bytes then
    match lex (List.length bytes) bytes with
    | Some (documentation line :: rest) =>
        match symbols rest with Some ts => parse_module line ts | None => None end
    | _ => None
    end
  else None.

Definition parse (bytes : list nat) : option (expression * contract) :=
  option_map snd (parse_named bytes).

Fixpoint evaluate (e : expression) (x : nat) : nat :=
  match e with
  | parameter_value => x
  | byte_constant n => n
  | wrapping_add lhs rhs => (evaluate lhs x + evaluate rhs x) mod 256
  | range_branch low high yes no =>
      if (low <=? x) && (x <? high) then evaluate yes x else evaluate no x
  end.

(* State the postcondition independently in terms of the outside intervals. *)
Definition expected (post : contract) (x : nat) : nat :=
  match post with
  | add_everywhere amount => (x + amount) mod 256
  | add_in_range low high amount =>
      if (x <? low) || (high <=? x) then x else (x + amount) mod 256
  end.

Lemma strict_flip (a b : nat) : (a <? b) = negb (b <=? a).
Proof.
  destruct (a <? b) eqn:H.
  - apply Nat.ltb_lt in H. now rewrite (proj2 (Nat.leb_gt b a) H).
  - apply Nat.ltb_ge in H. now rewrite (proj2 (Nat.leb_le b a) H).
Qed.

(* The compatible Agda guard theorem instantiated at the interpreter.
   The arm obligations remain explicit, including wrapping arithmetic. *)
Theorem range_refines : forall low high x amount yes no,
  evaluate yes x = (x + amount) mod 256 ->
  evaluate no x = x ->
  evaluate (range_branch low high yes no) x =
    expected (add_in_range low high amount) x.
Proof.
  intros low high x amount yes no Hyes Hno.
  cbn [evaluate expected].
  rewrite Hyes, Hno, (strict_flip x high), (strict_flip x low).
  destruct (low <=? x), (high <=? x); reflexivity.
Qed.

Definition run (bytes : list nat) (x : nat) : option (nat * nat) :=
  match parse bytes with
  | Some (e, post) => Some (evaluate e x, expected post x)
  | None => None
  end.

Definition check (bytes : list nat) (body spec : nat -> nat) : option (bool * bool) :=
  match parse bytes with
  | None => None
  | Some (e, post) =>
      let domain := seq 0 256 in
      Some (forallb (fun x => Nat.eqb (evaluate e x) (body x)) domain,
            forallb (fun x => Nat.eqb (expected post x) (spec x)) domain)
  end.

Theorem check_agrees : forall bytes body spec,
  check bytes body spec = Some (true, true) ->
  forall x, x < 256 -> run bytes x = Some (body x, spec x).
Proof.
  intros bytes body spec H x Hx.
  unfold check in H. unfold run.
  destruct (parse bytes) as [[e post]|]; [|discriminate].
  pose proof (f_equal (fun verdict =>
    match verdict with Some (b, _) => b | None => false end) H) as Hbody.
  pose proof (f_equal (fun verdict =>
    match verdict with Some (_, s) => s | None => false end) H) as Hspec.
  change (forallb (fun i => Nat.eqb (evaluate e i) (body i)) (seq 0 256) = true) in Hbody.
  change (forallb (fun i => Nat.eqb (expected post i) (spec i)) (seq 0 256) = true) in Hspec.
  assert (Hin : In x (seq 0 256)).
  { apply in_seq. split; [apply Nat.le_0_l | exact Hx]. }
  rewrite forallb_forall in Hbody, Hspec.
  specialize (Hbody x Hin). specialize (Hspec x Hin).
  apply Nat.eqb_eq in Hbody. apply Nat.eqb_eq in Hspec.
  now rewrite Hbody, Hspec.
Qed.
