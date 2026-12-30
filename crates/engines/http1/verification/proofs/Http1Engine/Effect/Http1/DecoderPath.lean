import Http1Engine.Effect.Http1.RetryOfferInit

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder

set_option autoImplicit false

namespace Http1EnginePorts

variable {H L : Usize}

/-- The decoder changes only when the reader opens a message, reads a
segment or reaches the end of the stream. The engine can reuse it for
later messages without resetting the connection. -/
inductive DecoderPath : Decoder H L → Prop where
  | initial {config d} {server : Bool}
      (made : (if server then Decoder.impl.server H L config else Decoder.client H L config) =
        ok (some d)) : DecoderPath d
  | begin {d next : Decoder H L} (before : DecoderPath d) (run : d.begin = ok next) : DecoderPath next
  | response {d next : Decoder H L} {asked} (before : DecoderPath d)
      (run : Decoder.impl.response d asked = ok next) : DecoderPath next
  | step {d next : Decoder H L} {seg st} (before : DecoderPath d)
      (run : d.step seg = ok (st, next)) : DecoderPath next
  | eof {d next : Decoder H L} {st} (before : DecoderPath d) (run : d.end = ok (st, next)) : DecoderPath next

theorem DecoderPath.offer {d : Decoder H L} (path : DecoderPath d) : Offer.Ready d := by
  induction path with
  | initial made => exact Offer.Ready.initial made
  | begin _ run ih => exact ih.begin run
  | response _ run ih => exact ih.response run
  | step _ run ih => exact (ih.step run).1
  | eof _ run ih => exact (ih.eof run).1

end Http1EnginePorts
