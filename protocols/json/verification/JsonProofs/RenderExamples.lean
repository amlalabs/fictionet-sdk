module

public import JsonProofs.GrammarNames
import all JsonProtoSpec.Decision
import all JsonProtoSpec.Lexical
import all JsonProofs.InterfaceLexical
import all JsonProofs.Render
import all Init.Data.Repr

namespace JsonProtoSpec

set_option exponentiation.threshold 1200
set_option maxRecDepth 2500

private def sample : Value :=
  .object
    [(['z'], .array [.boolean false, .number (.nonzero true 103 (-4))]),
     (['a'], .string ['"', '\\', '\n', Char.ofNat 15, '/', '😀'])]

example : renderDecimal (.nonzero true 103 (-4)) = "-1.03e-2".toList := by rfl
example : renderString [Char.ofNat 15] = "\"\\u000f\"".toList := by rfl

private theorem sample_rendered : renderValue sample =
    "{\"a\":\"\\\"\\\\\\n\\u000f/😀\",\"z\":[false,-1.03e-2]}".toList := by
  simp only [sample, renderValue, renderItems, renderMembers]
  rfl

example :
    (generalTokens " {\"z\":[false,-0.010300],\"a\":\"\\u0061\"}".toList
      >>= readDocument).map renderValue =
      some "{\"a\":\"a\",\"z\":[false,-1.03e-2]}".toList := by
  have parsed :
      (generalTokens " {\"z\":[false,-0.010300],\"a\":\"\\u0061\"}".toList >>= readDocument) =
      some (.object [(['z'], .array [.boolean false, .number (.nonzero true 103 (-4))]),
        (['a'], .string ['a'])]) := by rfl
  rw [parsed]
  simp only [Option.map_some, renderValue, renderItems, renderMembers]
  rfl

example :
    (canonicalTokens (renderValue sample) >>= readDocument).map renderValue =
      some (renderValue sample) := by
  rw [sample_rendered]
  have parsed :
      (canonicalTokens "{\"a\":\"\\\"\\\\\\n\\u000f/😀\",\"z\":[false,-1.03e-2]}".toList >>=
        readDocument) =
        some (.object
          [(['a'], .string ['"', '\\', '\n', Char.ofNat 15, '/', '😀']),
           (['z'], .array [.boolean false, .number (.nonzero true 103 (-4))])]) := by rfl
  rw [parsed]
  simp only [Option.map_some, renderValue, renderItems, renderMembers]
  rfl

example : renderValue
    (.object [([Char.ofNat 0x10000], .null), ([Char.ofNat 0xe000], .null)]) =
      "{\"\":null,\"𐀀\":null}".toList := by
  simp only [renderValue, renderMembers]
  rfl

end JsonProtoSpec
