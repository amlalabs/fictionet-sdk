import Http1RfcSendBody
import Http1RfcEncodeWitness

/-! # Witnesses for the body theorems

An encoder from `Encoder::new` (with `Known` and 64-octet limits) put between
the chunks of a chunked body ends the body with `finish`, which writes
`0` CRLF CRLF into 64 octets of room. Nothing else imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- An encoder between the chunks of a chunked body, owing no content, with
the 64-octet limits. -/
theorem chunked_encoder :
    ∃ e : http1.encoder.Encoder http1.send.Known 4#usize, e.state = .Chunked ∧
      e.need_content = false ∧ e.limits = limits64 := by
  obtain ⟨e, -, -, hl, -, -, -, -, -, hn, -⟩ :=
    Http1Bridge.Encoder.new_spec (LINES := 4#usize) KnownInst () limits64
  exact ⟨{ e with state := .Chunked }, rfl, hn, hl⟩

/-- `finish` from between the chunks writes the last chunk and the empty line
and leaves the encoder between messages. -/
theorem chunked_finish :
    ∃ (e0 e' : http1.encoder.Encoder http1.send.Known 4#usize) (o : Slice U8) (w : Usize),
      e0.state = .Chunked ∧ e0.limits = limits64 ∧
      http1.encoder.Encoder.finish KnownInst e0 room64 = ok (.Ok w, e', o) ∧ e'.state = .Idle := by
  obtain ⟨e0, hst, hn, hl⟩ := chunked_encoder
  obtain ⟨w, rs, hw, -, -⟩ := Http1Bridge.Encoder.write_fit room64 0#usize
    (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8]))
    (by simp [room64, slice_val])
  exact ⟨e0, _, rs, w, hst, hl,
    Http1Bridge.Encoder.finish_eq_chunked_ok KnownInst e0 room64 (Or.inl hn) hst w rs hw, rfl⟩

#print axioms chunked_finish

end Http1Rfc.Witness
