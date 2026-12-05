import QuicProofs.Effect.WriteBodies

/-! # Writing QUIC frames: dispatch effect lemmas -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts QuicWriteFacts QuicWriteBodies

namespace QuicFrameWriteEffect

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- The STREAM frames without a Length field, which RFC 9000 19.8 lets run
only to the end of the packet. -/
def NeedsEnd : quic.Frame → Prop
  | .Stream _ | .StreamFin _ | .StreamOffset _ | .StreamOffsetFin _ => True
  | _ => False

/-- Output facts of `Frame::write_to` on success. -/
structure FrameWriteOk (bytes : Slice U8) (f : quic.Frame) (w w' : quic.wire.Writer)
    (d : List U8) (F : QuicSpec.Frame) : Prop where
  wrote : Wrote w w' d
  wire : ∀ a : Prop, (NeedsEnd f → a) → QuicSpec.FrameWire a F true (octs d)
  meaning : Meaning bytes f F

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
  | (.Ok _, w', _) => ∃ d F, FrameWriteOk bytes f w w' d F
  | (.Err _, _, _) => True

theorem post_of {bytes : Slice U8} {f : quic.Frame} {w w1 w' : quic.wire.Writer} {tag : U8}
    {body : List U8} {F : QuicSpec.Frame} {b : quic.wire.Writer → quic.wire.Writer}
    (ht : tag.val < 64) (t0 : Wrote w w1 [tag]) (t1 : Wrote w1 w' body) (hm : Meaning bytes f F)
    (hb : ∀ a : Prop, (NeedsEnd f → a) → QuicSpec.BodyEnc a F tag.val (octs body)) :
    WritePost bytes f w (.Ok (), w', b) := by
  obtain ⟨d, t, hf⟩ := frame_of ht t0 t1 hb
  exact ⟨d, F, FrameWriteOk.mk t hf hm⟩

theorem map_app (a b : List U8) : octs (a ++ b) = octs a ++ octs b := List.map_append

private theorem bodyEnc_ncid {a : Prop} {seq rpt : Nat} {cid tok h body : QuicSpec.Bytes}
    {tag : Nat} (htag : tag = 0x18) (h1 : 1 ≤ cid.length) (h20 : cid.length ≤ 20)
    (htk : tok.length = 16) (henc : QuicSpec.VarintsEnc [seq, rpt] h)
    (hbody : body = h ++ [UInt8.ofNat cid.length] ++ cid ++ tok) :
    QuicSpec.BodyEnc a (.newConnectionId seq rpt cid tok) tag body := by
  refine ⟨htag, h1, h20, ?_⟩
  refine ⟨htk, ?_⟩
  exact ⟨h, henc, hbody⟩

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
      obtain ⟨h, b, hn⟩ := h2
      refine post_of (by omega) t0 hn.wrote rfl (fun a _ => ?_)
      have htk : (octs x.reset_token.val).length = 16 := by simp
      refine bodyEnc_ncid htag (by simpa using hn.len_ge) (by simpa using hn.len_le) htk hn.enc ?_
      simp only [List.map_append, List.map_cons, oct_ofNat, hn.byte_eq, List.length_map,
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
    QuicSpec.BodyEnc a (.stream id off data fin) tag (octs h ++ data) := by
  exists offBit, lenBit
  refine ⟨ht, ho, hl, ?_⟩
  exact ⟨octs h, e, rfl⟩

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
      obtain ⟨d0, rs, ha⟩ := h2
      refine post_of
        (F := .ack x.head.largest.value.val x.head.delay.value.val x.head.first_range.value.val rs none)
        (by decide) t0 ha.wrote
        (by exists rs; exact ⟨rfl, ha.len_eq, ha.ranges_enc, ha.not_neg⟩) (fun a _ => ⟨by decide, ?_⟩)
      rw [map_app, ha.len_eq]
      simpa using varints_append ha.head_enc ha.ranges_enc
  -- ACK with ECN counts
  · rename_i x _
    step with ackEcn_wrote x bytes w1 (wrote_ok t0) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d0, d2, rs, ha⟩ := h2
      refine post_of
        (F := .ack x.ack.head.largest.value.val x.ack.head.delay.value.val x.ack.head.first_range.value.val rs
          (some ⟨x.counts.ect0.value.val, x.counts.ect1.value.val, x.counts.ce.value.val⟩))
        (by decide) t0 ha.wrote
        (by exists rs; exact ⟨rfl, ha.len_eq, ha.ranges_enc, ha.not_neg⟩) (fun a _ => ⟨by simp, ?_⟩)
      rw [map_app, map_app, ha.len_eq]
      exact varints_append (varints_append ha.head_enc ha.ranges_enc) ha.ecn_enc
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

end QuicFrameWriteEffect
