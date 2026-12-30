(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
From Coq Require Import Arith.
Require AtomaProof SourceBytes HelperBytes U8Import.

Lemma evaluated_agreement :
  U8Import.check SourceBytes.bytes HelperBytes.file HelperBytes.bytes
    AtomaProof.body AtomaProof.specification = Some (true, true).
Proof. vm_compute. reflexivity. Qed.

Theorem byte_translation_agrees : forall x, x < 256 ->
  U8Import.run SourceBytes.bytes HelperBytes.file HelperBytes.bytes x =
    Some (AtomaProof.body x, AtomaProof.specification x).
Proof.
  exact (@U8Import.check_agrees SourceBytes.bytes HelperBytes.file HelperBytes.bytes
    AtomaProof.body AtomaProof.specification evaluated_agreement).
Qed.

Theorem interpreted_contract_holds : forall x, x < 256 ->
  exists result, U8Import.run SourceBytes.bytes HelperBytes.file HelperBytes.bytes x =
    Some (result, result).
Proof.
  intros x Hx.
  rewrite (byte_translation_agrees x Hx).
  exists (AtomaProof.specification x).
  now rewrite (AtomaProof.atoma_u8 x Hx).
Qed.

Theorem helper_file_is_imported : exists import rest,
  U8Import.parse_import SourceBytes.bytes = Some (import, HelperBytes.file, rest).
Proof.
  exact (@U8Import.run_binds_import SourceBytes.bytes HelperBytes.file HelperBytes.bytes 0 _
    (byte_translation_agrees 0 (Nat.lt_0_succ 255))).
Qed.

Print Assumptions byte_translation_agrees.
Print Assumptions interpreted_contract_holds.
Print Assumptions helper_file_is_imported.
