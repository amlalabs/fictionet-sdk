import QuicProofs.Top.FrameRfc
import Quic.Facts.Wire

/-! # The fields of a frame read fit their formats

* `frame_fields_rfc`: every frame `Frame::read_from` reads has fields that
  fit the formats of RFC 9000 section 19 (`QuicSpec.WireProofs.FieldsOk`:
  each integer field at most 2^62-1, each length within its field, a
  connection ID of 1 to 20 octets, a reset token of 16, path data of 8),
  except a STREAM frame without a Length field that is the last frame of
  its part, whose data the encoding does not bound
  (`QuicSpec.WireProofs.LongLastStream`). The frame is the one
  `frame_read_rfc` names, with the translated frame's fields.

A translated octet is the spec octet with the same bits (`octs`); the octets
of a span `sp` of the reader's octets are `span r.bytes sp`. Both are
notations and leave no constant behind. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicFrameFields

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- RFC 9000 section 19: the fields of every frame `Frame::read_from` reads
fit their formats, but for a last STREAM frame without a Length field. -/
theorem frame_fields_rfc (r : quic.wire.Reader) (h1 : r.at.val ≤ r.end.val)
    (h2 : r.end.val ≤ r.bytes.length) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok f => ∃ F : QuicSpec.Frame, QuicSpec.FrameWire (r'.at.val = r.end.val) F true
              (octs ((r.bytes.val.drop r.at.val).take (r'.at.val - r.at.val))) ∧
            (QuicSpec.WireProofs.FieldsOk F ∨
              QuicSpec.WireProofs.LongLastStream (r'.at.val = r.end.val) F) ∧
            match f with
            | .Padding => F = .padding
            | .Ping => F = .ping
            | .Ack a => ∃ rs : List QuicSpec.AckRange,
                F = .ack a.head.largest.value.val a.head.delay.value.val
                  a.head.first_range.value.val rs none ∧
                rs.length = a.head.count.value.val ∧
                QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (span r.bytes a.ranges.span)
            | .AckEcn a => ∃ rs : List QuicSpec.AckRange,
                F = .ack a.ack.head.largest.value.val a.ack.head.delay.value.val
                  a.ack.head.first_range.value.val rs
                  (some ⟨a.counts.ect0.value.val, a.counts.ect1.value.val, a.counts.ce.value.val⟩) ∧
                rs.length = a.ack.head.count.value.val ∧
                QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len])
                  (span r.bytes a.ack.ranges.span)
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
    have fw : QuicSpec.FrameWire (r'.at.val = r.end.val) F true
        (octs ((r.bytes.val.drop r.at.val).take (r'.at.val - r.at.val))) := by
      rw [hlen, ← hc]; exact hfo.wire
    refine ⟨F, fw, QuicSpec.WireProofs.frame_wire_fields fw, ?_⟩
    cases f with
    | Ack a =>
      obtain ⟨rs, hm⟩ := hfo.meaning
      exact ⟨rs, hm.1, hm.2.1, hm.2.2.1⟩
    | AckEcn a =>
      obtain ⟨rs, hm⟩ := hfo.meaning
      exact ⟨rs, hm.1, hm.2.1, hm.2.2.1⟩
    | _ => exact hfo.meaning

end QuicFrameFields
