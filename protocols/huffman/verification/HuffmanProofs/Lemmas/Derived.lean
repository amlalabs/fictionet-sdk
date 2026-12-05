module

public import HuffmanProofs.Lemmas.Driver

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman

@[expose] public section

namespace HuffmanRefines

theorem decode_clone (d : huffman.Decode) :
    huffman.Decode.Insts.CoreCloneClone.clone d = ok d := rfl

theorem encode_clone (e : huffman.Encode) :
    huffman.Encode.Insts.CoreCloneClone.clone e = ok e := rfl

theorem body_clone (e : huffman.Body) :
    huffman.Body.Insts.CoreCloneClone.clone e = ok e := rfl

theorem decode_default :
    ∃ d, huffman.Decode.Insts.CoreDefaultDefault.default = ok d ∧ Streaming d := by
  unfold huffman.Decode.Insts.CoreDefaultDefault.default
  exact new_streaming

theorem error_clone (e : huffman.Error) :
    huffman.Error.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

theorem error_eq (a b : huffman.Error) :
    ∃ r, huffman.Error.Insts.CoreCmpPartialEqError.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [huffman.Error.read_discriminant]⟩

#print axioms decode_default
#print axioms error_eq

end HuffmanRefines
