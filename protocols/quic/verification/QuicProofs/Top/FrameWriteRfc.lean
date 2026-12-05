import QuicProofs.Lemmas.WriteBodies

/-! # QUIC frames written against the QUIC RFC spec

The frame writer of `protocols/quic` (`Frame::write_to`, `src/quic.rs`)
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

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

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

/-- A one-octet Frame Type, then a body: the frame. -/
theorem frame_of {w w1 w' : quic.wire.Writer} {tag : U8} {body : List U8} {F : QuicSpec.Frame}
    {N : Prop} (ht : tag.val < 64) (t0 : Wrote w w1 [tag]) (t1 : Wrote w1 w' body)
    (hb : ∀ a : Prop, (N → a) → QuicSpec.BodyEnc a F tag.val (octs body)) :
    ∃ d, Wrote w w' d ∧ ∀ a : Prop, (N → a) → QuicSpec.FrameWire a F true (octs d) :=
  ⟨tag :: body, by simpa using wrote_trans t0 t1, fun a ha => frameWire_of tag body ht (hb a ha)⟩

/-- What a frame written at `w` meets. -/
abbrev WritePost (bytes : Slice U8) (f : quic.Frame) (w : quic.wire.Writer) :
    core.result.Result Unit quic.Error × quic.wire.Writer × (quic.wire.Writer → quic.wire.Writer) →
      Prop
  | (.Ok _, w', _) => ∃ d F, Wrote w w' d ∧
      (∀ a : Prop, (NeedsEnd f → a) → QuicSpec.FrameWire a F true (octs d)) ∧ Meaning bytes f F
  | (.Err _, _, _) => True

theorem post_of {bytes : Slice U8} {f : quic.Frame} {w w1 w' : quic.wire.Writer} {tag : U8}
    {body : List U8} {F : QuicSpec.Frame} {b : quic.wire.Writer → quic.wire.Writer}
    (ht : tag.val < 64) (t0 : Wrote w w1 [tag]) (t1 : Wrote w1 w' body) (hm : Meaning bytes f F)
    (hb : ∀ a : Prop, (NeedsEnd f → a) → QuicSpec.BodyEnc a F tag.val (octs body)) : WritePost bytes f w (.Ok (), w', b) := by
  obtain ⟨d, t, hf⟩ := frame_of ht t0 t1 hb
  exact ⟨d, F, t, hf, hm⟩

theorem map_app (a b : List U8) : octs (a ++ b) = octs a ++ octs b := List.map_append

/-- Closes the branch of a refused write. -/
macro "werr" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, WritePost])

/-- The frames from the limit tags on, after their type octet. -/
theorem control_spec (f : quic.Frame) (bytes : Slice U8) (w w1 : quic.wire.Writer) (tag : U8)
    (hw1 : WOk w1) (t0 : Wrote w w1 [tag])
    (htag : match f with
      | .MaxData _ => tag.val = 0x10 | .MaxStreamData _ => tag.val = 0x11
      | .MaxStreamsBidi _ => tag.val = 0x12 | .MaxStreamsUni _ => tag.val = 0x13
      | .DataBlocked _ => tag.val = 0x14 | .StreamDataBlocked _ => tag.val = 0x15
      | .StreamsBlockedBidi _ => tag.val = 0x16 | .StreamsBlockedUni _ => tag.val = 0x17
      | .NewConnectionId _ => tag.val = 0x18 | .RetireConnectionId _ => tag.val = 0x19
      | .PathChallenge _ => tag.val = 0x1a | .PathResponse _ => tag.val = 0x1b
      | .ConnectionClose _ => tag.val = 0x1c | .ApplicationClose _ => tag.val = 0x1d
      | _ => False) :
    quic.Frame.write_control f bytes w1 ⦃ res w' b => WritePost bytes f w (res, w', b) ⦄ := by
  unfold quic.Frame.write_control
  cases f <;> simp only at htag
  case MaxData x =>
    step with limit_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, e⟩)
  case DataBlocked x =>
    step with limit_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, e⟩)
  case RetireConnectionId x =>
    step with limit_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, e⟩)
  case MaxStreamData x =>
    step with streamLimit_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, e⟩)
  case StreamDataBlocked x =>
    step with streamLimit_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, e⟩)
  case MaxStreamsBidi x =>
    step with streamCount_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨by simp [htag], e⟩)
  case MaxStreamsUni x =>
    step with streamCount_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨by simp [htag], e⟩)
  case StreamsBlockedBidi x =>
    step with streamCount_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨by simp [htag], e⟩)
  case StreamsBlockedUni x =>
    step with streamCount_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨by simp [htag], e⟩)
  case NewConnectionId x =>
    step with ncid_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨h, b, t1, e, hb, h1, h20⟩ := h2
      refine post_of (by omega) t0 t1 rfl (fun a _ => ?_)
      have htk : (octs x.reset_token.val).length = 16 := by simp
      refine ⟨htag, by simpa using h1, by simpa using h20, htk, octs h, e, ?_⟩
      simp only [List.map_append, List.map_cons, oct_ofNat, hb, List.length_map,
        List.append_assoc, List.cons_append, List.singleton_append, spanBytes, List.nil_append]
  case PathChallenge x =>
    step with pathData_wrote x bytes w1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u => exact post_of (by omega) t0 h2 rfl (fun a _ => ⟨htag, by simp, rfl⟩)
  case PathResponse x =>
    step with pathData_wrote x bytes w1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u => exact post_of (by omega) t0 h2 rfl (fun a _ => ⟨htag, by simp, rfl⟩)
  case ConnectionClose x =>
    step with connectionClose_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨h, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, octs h, e, map_app _ _⟩)
  case ApplicationClose x =>
    step with applicationClose_wrote x bytes w1 hw1 as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨h, t1, e⟩ := h2
      exact post_of (by omega) t0 t1 rfl (fun a _ => ⟨htag, octs h, e, map_app _ _⟩)

/-- A STREAM frame body, with or without its Offset and Length fields. -/
theorem stream_body {a : Prop} {id off : Nat} {data : QuicSpec.Bytes} {fin offBit lenBit : Bool}
    {tag : Nat} {h : List U8}
    (ht : tag = 0x08 + 4 * offBit.toNat + 2 * lenBit.toNat + fin.toNat)
    (ho : offBit = false → off = 0) (hl : lenBit = false → a)
    (e : QuicSpec.VarintsEnc ([id] ++ (if offBit then [off] else []) ++
      (if lenBit then [data.length] else [])) (octs h)) :
    QuicSpec.BodyEnc a (.stream id off data fin) tag (octs h ++ data) :=
  ⟨offBit, lenBit, ht, ho, hl, octs h, e, rfl⟩

/-- `Frame::write_to`: the frame type octet, then the body. -/
theorem frame_write_spec (f : quic.Frame) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.write_to f bytes w ⦃ res w' b =>
      WritePost bytes f w (res, w', b) ⦄ := by
  unfold quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.write_to
  cases f
  all_goals simp only [quic.Frame.tag, bind_ok]
  all_goals step with byte_wrote w _ hw as ⟨res, w1, b1, t0⟩
  all_goals cases res
  all_goals try (werr; done)
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- PADDING
  · simp only [spec_ok]
    exact post_of (b := id) (by decide) t0 (wrote_nil w1 (wrote_ok t0)) rfl (fun a _ => ⟨by decide, rfl⟩)
  -- PING
  · simp only [spec_ok]
    exact post_of (b := id) (by decide) t0 (wrote_nil w1 (wrote_ok t0)) rfl (fun a _ => ⟨by decide, rfl⟩)
  -- ACK
  · rename_i x _
    step with ack_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d0, rs, t1, e0, hlen, enc, hneg⟩ := h2
      refine post_of (by decide) t0 t1 ⟨rs, rfl, hlen, enc, hneg⟩ (fun a _ => ⟨by decide, ?_⟩)
      rw [map_app, hlen]
      simpa using varints_append e0 enc
  -- ACK with ECN counts
  · rename_i x _
    step with ackEcn_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d0, d2, rs, t1, e0, hlen, enc, hneg, e2⟩ := h2
      refine post_of (by decide) t0 t1 ⟨rs, rfl, hlen, enc, hneg⟩ (fun a _ => ⟨by simp, ?_⟩)
      rw [map_app, map_app, hlen]
      exact varints_append (varints_append e0 enc) e2
  -- RESET_STREAM
  · rename_i x _
    step with resetStream_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by decide) t0 t1 rfl (fun a _ => ⟨by decide, e⟩)
  -- STOP_SENDING
  · rename_i x _
    step with stopSending_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d, t1, e⟩ := h2
      exact post_of (by decide) t0 t1 rfl (fun a _ => ⟨by decide, e⟩)
  -- CRYPTO
  · rename_i x _
    step with crypto_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨h, t1, e⟩ := h2
      exact post_of (by decide) t0 t1 rfl (fun a _ => ⟨by decide, octs h, e, map_app _ _⟩)
  -- NEW_TOKEN
  · rename_i x _
    step with newToken_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨h, t1, e⟩ := h2
      exact post_of (by decide) t0 t1 rfl (fun a _ => ⟨by decide, octs h, e, map_app _ _⟩)
  -- STREAM, no Offset, no Length
  all_goals try first
    | (rename_i x _
       step with stream_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
       cases res with
       | Err e => trivial
       | Ok u =>
         obtain ⟨h, t1, e⟩ := h2
         refine post_of (by decide) t0 t1 rfl (fun a ha => ?_)
         rw [map_app]
         exact stream_body (offBit := false) (lenBit := false) (by decide) (fun _ => rfl)
           (fun _ => ha trivial) (by simpa using e))
    | (rename_i x _
       step with streamLength_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
       cases res with
       | Err e => trivial
       | Ok u =>
         obtain ⟨h, t1, e⟩ := h2
         refine post_of (by decide) t0 t1 rfl (fun a ha => ?_)
         rw [map_app]
         exact stream_body (offBit := false) (lenBit := true) (by decide) (fun _ => rfl)
           (fun h => absurd h (by decide)) (by simpa using e))
    | (rename_i x _
       step with streamOffset_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
       cases res with
       | Err e => trivial
       | Ok u =>
         obtain ⟨h, t1, e⟩ := h2
         refine post_of (by decide) t0 t1 rfl (fun a ha => ?_)
         rw [map_app]
         exact stream_body (offBit := true) (lenBit := false) (by decide)
           (fun h => absurd h (by decide)) (fun _ => ha trivial) (by simpa using e))
    | (rename_i x _
       step with streamOffsetLength_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
       cases res with
       | Err e => trivial
       | Ok u =>
         obtain ⟨h, t1, e⟩ := h2
         refine post_of (by decide) t0 t1 rfl (fun a ha => ?_)
         rw [map_app]
         exact stream_body (offBit := true) (lenBit := true) (by decide)
           (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (by simpa using e))
    | (simp only [spec_ok]
       exact post_of (b := id) (by decide) t0 (wrote_nil w1 (wrote_ok t0)) rfl (fun a _ => ⟨by decide, rfl⟩))
  -- The frames from the limit tags on.
  · rename_i x _
    step with control_spec (.MaxData x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.MaxStreamData x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.MaxStreamsBidi x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.MaxStreamsUni x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.DataBlocked x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.StreamDataBlocked x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.StreamsBlockedBidi x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.StreamsBlockedUni x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.NewConnectionId x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.RetireConnectionId x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.PathChallenge x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.PathResponse x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.ConnectionClose x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2
  · rename_i x _
    step with control_spec (.ApplicationClose x) bytes w w1 _ (wrote_ok t0) t0 (by simp) as ⟨res, w2, b2, h2⟩
    cases res <;> simpa using h2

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
  apply spec_mono (frame_write_spec f bytes w (by simpa [WOk, Slice.length] using hw))
  rintro ⟨res, w', b⟩ hres
  cases res with
  | Err e => trivial
  | Ok u =>
    obtain ⟨d, F, t, hf, hm⟩ := hres
    obtain ⟨hl, hle, hp, hs, hd⟩ := wrote_facts t
    refine ⟨hl, hle, hp, hs, F, fun a ha => ?_, ?_⟩
    · rw [hd]
      apply hf a
      intro hn
      cases f <;> first | exact ha | exact absurd hn id
    · cases f <;> exact hm

end QuicFrameWriteRfc
