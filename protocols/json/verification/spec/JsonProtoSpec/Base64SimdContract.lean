module

public import JsonProtoSpec.Base64
public import FictionetProtoJson.Groups.base64_repeated_word

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

/-- A block produces sixteen symbols from its first twelve bytes. -/
def EncodeBlockRefines : Prop :=
  ∀ block : fictionet_simd.plain.Bytes 16#usize,
    base64.encode_block block ⦃ result =>
      result.val.map UScalar.val = encode ((block.val.take 12).map UScalar.val) ⦄

/-- A block produces twelve bytes for a valid alphabet block. An invalid block
is left to the scalar decoder. -/
def DecodeBlockRefines : Prop :=
  ∀ block : fictionet_simd.plain.Bytes 16#usize,
    base64.decode_block block ⦃ result =>
      result.map (fun bytes => bytes.val.map UScalar.val) = decode (block.val.map UScalar.val) ⦄

end JsonProtoSpec.Base64
