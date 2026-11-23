import Http1DecoderChunked

/-! # `Decoder::end` inside a chunked body

`Http1DecoderChunked.chunked_runs` says a run of a chunked body that does not
stop has taken all of the octets after the head, and the reference reads them
(`chunkedRun`) as a body that can still end. This file says what the stream
ending there means.

* `recvChunked_not_more`: octets the reference reads as a chunked body that
  can still end hold no chunked body the spec receives (`RecvChunked`, RFC 9112
  7.1): a received body is the chunks, the last-chunk line and a complete
  trailer section, and on those the reference has ended the body or found it
  broken.
* `readBody_not_more`: the same for the spec's `ReadBody` of a chunked body
  (RFC 9112 6.3 item 4).
* `chunked_end`: `Decoder::end` after such a run gives no event and closes the
  connection, and the spec reads no chunked body from the octets. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1BridgeDecoder (Decoder Step)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts

namespace Http1DecoderChunkedEnd

set_option autoImplicit false

/-- Octets the reference reads as a chunked body that can still end hold no
chunked body that the spec receives (RFC 9112 7.1, 7.1.2): a body the spec
receives is its chunks, its last-chunk line and its whole trailer section up
to the empty line, and on those the reference either ends the body or finds it
broken (over the content limit at a chunk-size line, or a trailer section it
refuses). -/
theorem recvChunked_not_more {ch : Choices} (hS : StrictLines ch) (server : Bool)
    (b : BodyLimits) {s c : Bytes} (hr : chunkedRun server b s = .more c)
    (f : Bool) (cb : ChunkedBody) (rest : Bytes) (tlen : Nat) :
    ¬ RecvChunked ch f s cb rest tlen := by
  intro hrc
  obtain ⟨sect, tl, hfr, hl, _, _⟩ := recv_framed hS hrc
  rw [chunkedRun_frame] at hr
  rcases trip_or hS b s.length s [] (le_refl _) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbr, _⟩ | heq
  · rw [hbr] at hr
    cases hr
  · rw [heq, framed_fr hS hfr []] at hr
    change trailerRun server b ([] ++ cb.content) (sect ++ bCR :: bLF :: rest) = .more c at hr
    cases server with
    | true =>
      rw [tr_complete_server hS hl] at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · split at hr <;> cases hr
    | false =>
      rw [tr_complete_client hS hl] at hr
      split at hr
      · split at hr <;> cases hr
      · cases hr

/-- The same for the spec's body by its framing: octets the reference reads as
a chunked body that can still end are no chunked body the spec reads (RFC 9112
6.3 item 4, 7.1). -/
theorem readBody_not_more {ch : Choices} (hS : StrictLines ch) (server : Bool)
    (b : BodyLimits) {s c : Bytes} (hr : chunkedRun server b s = .more c)
    (f : Bool) (conn : ConnEnd) (others : List TransferCoding) (c' : Bytes) (tr : List Field)
    (r : Option Bytes) (tl : Nat) :
    ¬ Http1Spec.ReadBody ch f conn (.chunked others) s c' tr r tl := by
  intro hb
  cases hb with
  | chunked hrc => exact recvChunked_not_more hS server b hr f _ _ _ hrc

variable {HEAD LINES : Usize}

/-- `Decoder::end` inside a chunked body, after a run that did not stop: no
event, and the connection closes. The octets taken are, for the reference, a
chunked body that can still end, so the spec reads no chunked body from them:
the stream ended before the body did (RFC 9112 7.1, 6.3 item 4, 8). -/
theorem chunked_end (d' : Decoder HEAD LINES)
    (hs : d'.state = .ChunkSize ∨ (∃ l, d'.state = .ChunkData l) ∨
      (∃ c, d'.state = .ChunkEnd c) ∨ d'.state = .Trailers)
    (server : Bool) (b : BodyLimits) (t : List U8) (c : Bytes)
    (hr : chunkedRun server b (specBytes t) = .more c) :
    http1.decoder.Decoder.end d' =
      ok ({ consumed := 0#usize, event := none, stop := some .Close },
        { d' with state := .Stopped .Close }) ∧
    ∀ ch, StrictLines ch → ∀ f conn others c tr r tl,
      ¬ Http1Spec.ReadBody ch f conn (.chunked others) (specBytes t) c tr r tl := by
  have hs' : (∃ l, d'.state = .Length l) ∨ d'.state = .ChunkSize ∨
      (∃ l, d'.state = .ChunkData l) ∨ (∃ c, d'.state = .ChunkEnd c) ∨ d'.state = .Trailers ∨
      d'.state = .UntilClose := by
    rcases hs with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  refine ⟨Http1DecoderRun.end_inside d' hs', fun ch hS f conn others c' tr r tl =>
    readBody_not_more hS server b hr f conn others c' tr r tl⟩

end Http1DecoderChunkedEnd

#print axioms Http1DecoderChunkedEnd.recvChunked_not_more
#print axioms Http1DecoderChunkedEnd.readBody_not_more
#print axioms Http1DecoderChunkedEnd.chunked_end
