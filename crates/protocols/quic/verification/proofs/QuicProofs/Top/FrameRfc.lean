import QuicProofs.Effect.FrameRead

/-! # QUIC frames against the QUIC RFC spec

The frame reader of `crates/protocols/quic` (`Frame::read_from`, `src/quic.rs`)
stated against the QUIC RFC spec (`rfc/quic`, `QuicProtoSpec`) directly.
A translated octet is the spec octet with the same bits (`octs`); the
octets of a span `sp` of the reader's octets `r.bytes` are written
`span r.bytes sp`. Both are notations and leave no constant behind.

* `frame_read_rfc`: every frame `Frame::read_from` reads from a reader's
  part is a frame on the wire as RFC 9000 sections 12.4 and 19 define it
  (`QuicSpec.FrameWire`), its Frame Type in the shortest encoding: the
  octets it passes encode a spec frame whose fields are the translated
  frame's, each integer the value of its field and each octet string the
  octets of its span. A STREAM frame without a Length runs to the end of
  the part (the `atEnd` of `FrameWire`). An ACK frame it accepts
  acknowledges no negative packet number (`QuicSpec.AckNegative`,
  section 19.3.1). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicFrameRfc

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- RFC 9000 sections 12.4 and 19: `Frame::read_from` reads a frame on the
wire, in the shortest type encoding, whose fields are the translated
frame's. -/
theorem frame_read_rfc (r : quic.wire.Reader) (h1 : r.at.val ≤ r.end.val)
    (h2 : r.end.val ≤ r.bytes.length) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok f => r'.bytes = r.bytes ∧ r'.end = r.end ∧ r.at.val ≤ r'.at.val ∧
          r'.at.val ≤ r.end.val ∧
          ∃ F : QuicSpec.Frame, QuicSpec.FrameWire (r'.at.val = r.end.val) F true
              (octs ((r.bytes.val.drop r.at.val).take (r'.at.val - r.at.val))) ∧
            match f with
            | .Padding => F = .padding
            | .Ping => F = .ping
            | .Ack a => ∃ rs : List QuicSpec.AckRange,
                F = .ack a.head.largest.value.val a.head.delay.value.val
                  a.head.first_range.value.val rs none ∧
                rs.length = a.head.count.value.val ∧
                QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (span r.bytes a.ranges.span) ∧
                ¬ QuicSpec.AckNegative a.head.largest.value.val a.head.first_range.value.val rs
            | .AckEcn a => ∃ rs : List QuicSpec.AckRange,
                F = .ack a.ack.head.largest.value.val a.ack.head.delay.value.val
                  a.ack.head.first_range.value.val rs
                  (some ⟨a.counts.ect0.value.val, a.counts.ect1.value.val, a.counts.ce.value.val⟩) ∧
                rs.length = a.ack.head.count.value.val ∧
                QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len])
                  (span r.bytes a.ack.ranges.span) ∧
                ¬ QuicSpec.AckNegative a.ack.head.largest.value.val
                  a.ack.head.first_range.value.val rs
            | .ResetStream x =>
                F = .resetStream x.stream.value.val x.error_code.value.val x.final_size.value.val
            | .StopSending x => F = .stopSending x.stream.value.val x.error_code.value.val
            | .Crypto x => F = .crypto x.offset.value.val (span r.bytes x.data.data)
            | .NewToken x => F = .newToken (span r.bytes x.token.data)
            | .Stream x => F = .stream x.id.value.val 0 (span r.bytes x.data) false
            | .StreamFin x => F = .stream x.id.value.val 0 (span r.bytes x.data) true
            | .StreamLength x => F = .stream x.id.value.val 0 (span r.bytes x.data.data) false
            | .StreamLengthFin x => F = .stream x.id.value.val 0 (span r.bytes x.data.data) true
            | .StreamOffset x =>
                F = .stream x.id.value.val x.offset.value.val (span r.bytes x.data) false
            | .StreamOffsetFin x =>
                F = .stream x.id.value.val x.offset.value.val (span r.bytes x.data) true
            | .StreamOffsetLength x =>
                F = .stream x.id.value.val x.offset.value.val (span r.bytes x.data.data) false
            | .StreamOffsetLengthFin x =>
                F = .stream x.id.value.val x.offset.value.val (span r.bytes x.data.data) true
            | .MaxData x => F = .maxData x.value.value.val
            | .MaxStreamData x => F = .maxStreamData x.stream.value.val x.value.value.val
            | .MaxStreamsBidi x => F = .maxStreams .bidi x.value.value.val
            | .MaxStreamsUni x => F = .maxStreams .uni x.value.value.val
            | .DataBlocked x => F = .dataBlocked x.value.value.val
            | .StreamDataBlocked x => F = .streamDataBlocked x.stream.value.val x.value.value.val
            | .StreamsBlockedBidi x => F = .streamsBlocked .bidi x.value.value.val
            | .StreamsBlockedUni x => F = .streamsBlocked .uni x.value.value.val
            | .NewConnectionId x => F = .newConnectionId x.sequence.value.val
                x.retire_prior_to.value.val (span r.bytes x.id) (octs x.reset_token.val)
            | .RetireConnectionId x => F = .retireConnectionId x.value.value.val
            | .PathChallenge x => F = .pathChallenge (octs x.data.val)
            | .PathResponse x => F = .pathResponse (octs x.data.val)
            | .ConnectionClose x => F = .connectionCloseQuic x.error_code.value.val
                x.frame_type.value.val (span r.bytes x.reason.data)
            | .ApplicationClose x =>
                F = .connectionCloseApp x.error_code.value.val (span r.bytes x.reason.data)
            | .HandshakeDone => F = .handshakeDone
      | .Err _ => True ⦄ := by
  have h : QuicReaderFacts.Ok' r := ⟨h1, h2⟩
  apply spec_mono (QuicFrameFacts.frame_took r h)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok f =>
    obtain ⟨c, F, hfo⟩ := hres
    have hc := QuicFrameFacts.took_bytes h hfo.took
    have hlen : r'.at.val - r.at.val = c.length := by have := hfo.took.at_eq; omega
    refine ⟨hfo.took.bytes, hfo.took.end_eq, by have := hfo.took.at_eq; omega, ?_⟩
    refine ⟨hfo.took.at_le, F, ?_, ?_⟩
    · rw [hlen, ← hc]
      exact hfo.wire
    · cases f <;> exact hfo.meaning

end QuicFrameRfc
