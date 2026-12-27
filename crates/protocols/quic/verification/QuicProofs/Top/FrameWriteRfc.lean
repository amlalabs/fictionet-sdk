import QuicProofs.Effect.FrameWrite

/-! # QUIC frames written against the QUIC RFC spec

The frame writer of `crates/protocols/quic` (`Frame::write_to`, `src/quic.rs`)
stated against the QUIC RFC spec (`rfc/quic`, `QuicProtoSpec`) directly.
A translated octet is the spec octet with the same bits (`octs`); the
octets of a span `sp` of the source octets `bytes` are written
`span bytes sp`. Both are notations and leave no constant behind.

* `frame_write_rfc`: every frame `Frame::write_to` writes is a frame as a
  sender must write it (`QuicSpec.FrameEnc`, RFC 9000 sections 12.4 and
  19: its Frame Type in the shortest encoding), written at the writer's
  position and nowhere else, whose fields are the translated frame's:
  each integer the value of its field and each octet string the octets of
  its span. A STREAM frame without a Length field is a frame when it is the
  last frame of its packet, as RFC 9000 19.8 requires; every other frame
  is one wherever it stands. An ACK frame it writes acknowledges no
  negative packet number (`QuicSpec.AckNegative`, 19.3.1). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts QuicWriteFacts QuicWriteBodies

namespace QuicFrameWriteRfc

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- The STREAM frames without a Length field, which RFC 9000 19.8 lets run
only to the end of the packet. -/
def NeedsEnd : quic.Frame → Prop
  | .Stream _ | .StreamFin _ | .StreamOffset _ | .StreamOffsetFin _ => True
  | _ => False

/-- RFC 9000 sections 12.4 and 19: `Frame::write_to` writes, at the writer's
position and nowhere else, a frame as a sender must write it, in the
shortest type encoding, whose fields are the translated frame's; a STREAM
frame without a Length field is one when it ends its packet. -/
theorem frame_write_rfc (f : quic.Frame) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : w.at.val ≤ w.out.length) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.write_to f bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => w'.out.length = w.out.length ∧ w.at.val ≤ w'.at.val ∧
          w'.out.val.take w.at.val = w.out.val.take w.at.val ∧
          w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val ∧
          ∃ F : QuicSpec.Frame,
            (∀ atEnd : Prop,
              (match f with
                | .Stream _ | .StreamFin _ | .StreamOffset _ | .StreamOffsetFin _ => atEnd
                | _ => True) →
              QuicSpec.FrameEnc atEnd F
                (octs ((w'.out.val.drop w.at.val).take (w'.at.val - w.at.val)))) ∧
            match f with
            | .Padding => F = .padding
            | .Ping => F = .ping
            | .Ack a => ∃ rs : List QuicSpec.AckRange,
                F = .ack a.head.largest.value.val a.head.delay.value.val
                  a.head.first_range.value.val rs none ∧
                rs.length = a.head.count.value.val ∧
                QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (span bytes a.ranges.span) ∧
                ¬ QuicSpec.AckNegative a.head.largest.value.val a.head.first_range.value.val rs
            | .AckEcn a => ∃ rs : List QuicSpec.AckRange,
                F = .ack a.ack.head.largest.value.val a.ack.head.delay.value.val
                  a.ack.head.first_range.value.val rs
                  (some ⟨a.counts.ect0.value.val, a.counts.ect1.value.val, a.counts.ce.value.val⟩) ∧
                rs.length = a.ack.head.count.value.val ∧
                QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len])
                  (span bytes a.ack.ranges.span) ∧
                ¬ QuicSpec.AckNegative a.ack.head.largest.value.val
                  a.ack.head.first_range.value.val rs
            | .ResetStream x =>
                F = .resetStream x.stream.value.val x.error_code.value.val x.final_size.value.val
            | .StopSending x => F = .stopSending x.stream.value.val x.error_code.value.val
            | .Crypto x => F = .crypto x.offset.value.val (span bytes x.data.data)
            | .NewToken x => F = .newToken (span bytes x.token.data)
            | .Stream x => F = .stream x.id.value.val 0 (span bytes x.data) false
            | .StreamFin x => F = .stream x.id.value.val 0 (span bytes x.data) true
            | .StreamLength x => F = .stream x.id.value.val 0 (span bytes x.data.data) false
            | .StreamLengthFin x => F = .stream x.id.value.val 0 (span bytes x.data.data) true
            | .StreamOffset x =>
                F = .stream x.id.value.val x.offset.value.val (span bytes x.data) false
            | .StreamOffsetFin x =>
                F = .stream x.id.value.val x.offset.value.val (span bytes x.data) true
            | .StreamOffsetLength x =>
                F = .stream x.id.value.val x.offset.value.val (span bytes x.data.data) false
            | .StreamOffsetLengthFin x =>
                F = .stream x.id.value.val x.offset.value.val (span bytes x.data.data) true
            | .MaxData x => F = .maxData x.value.value.val
            | .MaxStreamData x => F = .maxStreamData x.stream.value.val x.value.value.val
            | .MaxStreamsBidi x => F = .maxStreams .bidi x.value.value.val
            | .MaxStreamsUni x => F = .maxStreams .uni x.value.value.val
            | .DataBlocked x => F = .dataBlocked x.value.value.val
            | .StreamDataBlocked x => F = .streamDataBlocked x.stream.value.val x.value.value.val
            | .StreamsBlockedBidi x => F = .streamsBlocked .bidi x.value.value.val
            | .StreamsBlockedUni x => F = .streamsBlocked .uni x.value.value.val
            | .NewConnectionId x => F = .newConnectionId x.sequence.value.val
                x.retire_prior_to.value.val (span bytes x.id) (octs x.reset_token.val)
            | .RetireConnectionId x => F = .retireConnectionId x.value.value.val
            | .PathChallenge x => F = .pathChallenge (octs x.data.val)
            | .PathResponse x => F = .pathResponse (octs x.data.val)
            | .ConnectionClose x => F = .connectionCloseQuic x.error_code.value.val
                x.frame_type.value.val (span bytes x.reason.data)
            | .ApplicationClose x =>
                F = .connectionCloseApp x.error_code.value.val (span bytes x.reason.data)
            | .HandshakeDone => F = .handshakeDone
      | .Err _ => True ⦄ := by
  apply spec_mono (QuicFrameWriteEffect.frame_write_spec f bytes w (by simpa [WOk, Slice.length] using hw))
  rintro ⟨res, w', b⟩ hres
  cases res with
  | Err e => trivial
  | Ok u =>
    obtain ⟨d, F, hfw⟩ := hres
    have wf := wrote_facts hfw.wrote
    refine ⟨wf.len_eq, wf.at_le, wf.take_eq, ?_⟩
    refine ⟨wf.drop_eq, F, fun a ha => ?_, ?_⟩
    · rw [wf.written]
      apply hfw.wire a
      intro hn
      cases f <;> first | exact ha | exact absurd hn id
    · cases f <;> exact hfw.meaning

end QuicFrameWriteRfc
