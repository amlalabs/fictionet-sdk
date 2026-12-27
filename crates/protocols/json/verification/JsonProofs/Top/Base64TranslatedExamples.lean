module

import all JsonProtoSpec.Base64
import all JsonProofs.Lemmas.Base64Refines
public import FictionetProtoJson.Groups.base64_decode

namespace JsonProtoSpec.Base64

open Aeneas Aeneas.Std Result fictionet_proto_json

private def appendixC : Slice U8 :=
  Slice.from [65#u8, 45#u8, 122#u8, 95#u8, 52#u8, 77#u8, 69#u8] (by simp; scalar_tac)

private def outputBuffer : Slice U8 :=
  Slice.from [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 170#u8] (by simp; scalar_tac)

-- RFC 7515 Appendix C exercises a full group followed by a three-symbol tail.
example : WP.spec (base64.decode appendixC outputBuffer) (fun (status, output) =>
    status = .Ok 5#usize ∧ output.val.map (fun (b : U8) => b.val) = [3, 236, 255, 224, 193, 170]) := by
  have expected :
      decodeBuffer appendixC.val (outputBuffer.val.map (fun (b : U8) => b.val)) =
        (.Ok 5, [3, 236, 255, 224, 193, 170]) := by rfl
  apply WP.spec_mono (decode_buffer_refines appendixC outputBuffer)
  intro outcome checked
  obtain ⟨status, output⟩ := outcome
  change (decodeCount status, output.val.map (fun (b : U8) => b.val)) = _ at checked
  rw [expected] at checked
  have count := congrArg Prod.fst checked
  have bytes := congrArg Prod.snd checked
  cases status with
  | Err error => simp [decodeCount] at count
  | Ok length =>
    have lengthVal : length.val = 5 := by simpa [decodeCount] using count
    exact ⟨congrArg core.result.Result.Ok (UScalar.eq_of_val_eq lengthVal), bytes⟩

end JsonProtoSpec.Base64
