module

import all JsonProofs.Lemmas.GeneralNumberRoot
import all JsonProofs.Lemmas.CanonicalNumberReadiness
import all JsonProofs.Lemmas.InterfaceLexical
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
public import FictionetProtoJson.Groups.Document
public import FictionetProtoJson.Groups.Limits
public import FictionetProtoJson.Groups.decode

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private def exampleLimits : fictionet_proto_json.Limits :=
  fictionet_proto_json.Limits.mk 32#usize 0#usize 0#usize 0#usize

private def exponentText : List Char := ['-', '1', '2', '.', '5', '0', 'E', '+', '0', '1']

private def alternateExponent : Slice U8 :=
  Slice.from (charOctets exponentText) (by simp [charOctets, exponentText]; scalar_tac)

set_option exponentiation.threshold 1200 in
/-- An uppercase exponent marker, plus sign, and leading exponent zero
decode to the exact normalized decimal for minus one hundred twenty-five. -/
example : ∃ document : fictionet_proto_json.Document 1#usize,
    fictionet_proto_json.decode 1#usize alternateExponent exampleLimits = ok (.Ok document) ∧
    document.index.len.val = 1 ∧
    Runtime.IndexedValue alternateExponent document.index 0#usize (.number (.nonzero true 125 0)) := by
  apply Runtime.decode_general_number_root (lexeme := exponentText)
  · decide
  · decide
  · rfl
  · decide +kernel

private def zeroText : List Char := ['-', '0', '.', '0', '0', '0', 'E', '+', '9', '9', '9']

private def alternateZero : Slice U8 :=
  Slice.from (charOctets zeroText) (by simp [charOctets, zeroText]; scalar_tac)

/-- A signed zero with a large positive written exponent still decodes
as exact zero in general mode. -/
example : ∃ document : fictionet_proto_json.Document 1#usize,
    fictionet_proto_json.decode 1#usize alternateZero exampleLimits = ok (.Ok document) ∧
    document.index.len.val = 1 ∧
    Runtime.IndexedValue alternateZero document.index 0#usize (.number .zero) := by
  apply Runtime.decode_general_number_root (lexeme := zeroText)
  · decide
  · decide
  · rfl
  · decide +kernel

end JsonProtoSpec
