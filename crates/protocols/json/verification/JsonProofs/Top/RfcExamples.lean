module

import all JsonProtoSpec.Decision
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.RfcRefinement

namespace JsonProtoSpec.Rfc

private def wideAndUnpaired := "{\"wide\":1e400,\"text\":\"\\uDEAD\"}"

private def wideAndUnpairedValue : RfcValue :=
  .object [([.scalar 'w', .scalar 'i', .scalar 'd', .scalar 'e'], .number (.nonzero false 1 400)),
    ([.scalar 't', .scalar 'e', .scalar 'x', .scalar 't'], .string [.codeUnit 0xdead])]

example : JsonText wideAndUnpaired.toByteArray wideAndUnpairedValue :=
  jsonText_of wideAndUnpaired _ (by decide +kernel) rfl (readDocument_iff.mp rfl)

example : generalTokens wideAndUnpaired.toList = none := by rfl

example : decodeAtoms [.codeUnit 0xd800, .codeUnit 0xdead] = some [Char.ofNat 0x102ad] := by rfl

example : ¬ RecommendedUniqueNames [([.scalar 'a'], .null), ([.codeUnit 97], .null)] := by
  unfold RecommendedUniqueNames
  decide +kernel

example : ¬ IJsonValue .element (.string [.codeUnit 0xdead]) := by
  intro allowed
  cases allowed with
  | elementString rule => simp [InteroperableText, decodeAtoms] at rule

example : IJsonValue .root (.string [.codeUnit 0xdead]) := .rootString

example : ¬ IJsonValue .root (.object [([.scalar 'a'], .null), ([.codeUnit 0x61], .null)]) := by
  intro allowed
  obtain ⟨_, members, distinct⟩ := ijson_names_distinct allowed
  cases members with
  | cons first _ remaining =>
    cases remaining with
    | cons second _ remaining =>
      cases remaining
      have firstName := first.1
      have secondName := second.1
      simp [decodeAtoms] at firstName secondName
      simp [← firstName, ← secondName] at distinct

example : (rfcTokens "[null,]".toList >>= readDocument) = none := by rfl

end JsonProtoSpec.Rfc
