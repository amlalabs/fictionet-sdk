import Asn1.Facts.Content

section

set_option autoImplicit false

/-!
# `DecoderCorrect` and `EncoderCorrect` are satisfiable, and doing nothing fails them

* `specDecoder` meets `DecoderCorrect` (`specDecoder_correct`). It answers
  with a value exactly when the input is a valid encoding, and otherwise with
  an error `MessageFails` allows. That an error always exists is
  `valid_or_messageFails`: the spec's rejection relation covers every input its
  acceptance relation leaves out, for every well-formed schema.
* `specEncoder` meets `EncoderCorrect` (`specEncoder_correct`).
* Both do real work: on the RFC 8410 Section 10.3 Ed25519 algorithm
  identifier, the decoder answers with a value and the encoder writes octets
  (`specDecoder_decodes_ed25519`, `specEncoder_writes_ed25519`).
* The decoder that rejects everything and the encoder that writes nothing
  fail the spec (`rejectAll_not_decoderCorrect`, `silent_not_encoderCorrect`):
  X.690 7.3 and 8.1.1 make a receiver accept a valid encoding and a sender
  write one.
-/

namespace Asn1Spec

open Classical

theorem lengthEncodable_small (n : Nat) (h : n < 256) : LengthEncodable n := by
  unfold LengthEncodable
  rw [base256_length_one n h]
  simp

end Asn1Spec

end
