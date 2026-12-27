module

import all JsonProofs.Lemmas.Interface
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.InterfaceLexical

namespace JsonProtoSpec
set_option exponentiation.threshold 1200

private def limits : Limits := {
  inputBytesMax := 64
  depthMax := 2
  objectMembersMax := 1
  stringBytesMax := 4
  valueNodesMax := 3
}

private def payload := "{\"a\":[true]}"

private def tree : Value := .object [(['a'], .array [.boolean true])]

private def tokens : List Token :=
  [.leftBrace, .string ['a'], .colon, .leftBracket, .boolean true, .rightBracket, .rightBrace]

example : Canonical limits payload.toByteArray tree := by
  refine {
    size_le := by decide +kernel
    decoded := ⟨payload, tokens, {
      utf8 := by decide +kernel
      lexed := by rfl
      document := ⟨_, ReadsOf.object (.firstMember (.array (.firstItem .boolean .closeItems)) .closeMembers)⟩
    }⟩
    within := ⟨3, by decide, ?_⟩
  }
  apply Fits.object (by decide) (by decide) (by simp)
      (fun _ => by simp)
  apply FitsMembers.cons (count := 2) (rest := 0)
  · constructor
    · decide +kernel
    · simp [interoperableScalar, Rfc.InteroperableScalar]
  · exact .array (by decide) (.cons .boolean .nil)
  · exact .nil

example : generalTokens " \r\n -0.000E+01 ".toList = some [.number .zero] := by rfl
example : canonicalTokens "-0".toList = none := by rfl
example : canonicalTokens "1.03e-2".toList = some [.number (.nonzero false 103 (-4))] := by
  rfl
example : generalTokens "0.010300".toList = some [.number (.nonzero false 103 (-4))] := by
  rfl
example : canonicalTokens "1.0".toList = none := by rfl
example : canonicalTokens "1e0".toList = none := by rfl
example : canonicalTokens "1E+1".toList = none := by rfl
example : canonicalTokens "4e-324".toList = none := by rfl
example : canonicalTokens "5e-324".toList = some [.number (.nonzero false 5 (-324))] := by
  rfl
example : canonicalTokens "1.8e308".toList = none := by rfl
example : canonicalTokens "9.007199254740993e15".toList =
    some [.number (.nonzero false 9007199254740993 0)] := by rfl
example : canonicalTokens "\"\\u000f\"".toList = some [.string [Char.ofNat 15]] := by
  rfl
example : canonicalTokens "\"\\u000F\"".toList = none := by rfl
example : canonicalTokens "\"\\u000a\"".toList = none := by rfl
example : canonicalTokens "\"\\n\"".toList = some [.string ['\n']] := by rfl
example : generalTokens "\"\\uD83D\\uDE00\"".toList = some [.string ['😀']] := by
  rfl
example : generalTokens "\"\\uDE00\"".toList = none := by rfl
example : ¬ interoperableScalar (Char.ofNat 0x10ffff) := by
  unfold interoperableScalar Rfc.InteroperableScalar
  decide
example : ¬ interoperableScalar (Char.ofNat 0xfdd0) := by
  unfold interoperableScalar Rfc.InteroperableScalar
  decide
example : NameBefore [Char.ofNat 0xe000] [Char.ofNat 0x10000] :=
  List.Lex.rel (by decide)

example : ¬ Document [.leftBracket, .null, .comma, .rightBracket] (.array [.null]) := by
  intro doc
  unfold Document at doc
  obtain ⟨_, doc⟩ := doc
  cases doc with
  | array items =>
    cases items with
    | firstItem value rest =>
      cases value
      cases rest

example (accepted : Canonical limits wire (.object [(['a'], .null), (['a'], .null)])) : False := by
  have distinct := canonical_object_names_distinct accepted
  simp at distinct

end JsonProtoSpec
