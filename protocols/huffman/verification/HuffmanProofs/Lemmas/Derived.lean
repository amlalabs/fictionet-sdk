module

public import HuffmanProofs.Lemmas.Driver
import all FictionetProtoHuffman.Groups.huffman_Body_Insts_CoreCloneClone_clone
import all FictionetProtoHuffman.Groups.huffman_Decode_Insts_CoreCloneClone_clone
import all FictionetProtoHuffman.Groups.huffman_Encode_Insts_CoreCloneClone_clone
import all FictionetProtoHuffman.Groups.huffman_Error_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman
open HuffmanProofs.Effect

@[expose] public section

namespace HuffmanRefines

theorem decode_clone (d : huffman.Decode) :
    huffman.Decode.Insts.CoreCloneClone.clone d = ok d := by rfl

theorem encode_clone (e : huffman.Encode) :
    huffman.Encode.Insts.CoreCloneClone.clone e = ok e := by rfl

theorem body_clone (e : huffman.Body) :
    huffman.Body.Insts.CoreCloneClone.clone e = ok e := by rfl

theorem decode_default :
    ∃ d, huffman.Decode.Insts.CoreDefaultDefault.default = ok d ∧ Streaming d := by
  rw [decode_default_effect]
  exact new_streaming

theorem error_clone (e : huffman.Error) :
    huffman.Error.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

theorem error_eq (a b : huffman.Error) :
    ∃ r, huffman.Error.Insts.CoreCmpPartialEqError.eq a b = ok r ∧
      (r = true ↔ a = b) :=
  error_eq_effect a b

#print axioms decode_default
#print axioms error_eq

end HuffmanRefines
