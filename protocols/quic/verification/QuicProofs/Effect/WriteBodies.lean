import QuicProofs.Effect.WriteFacts

/-! # Writing QUIC frames: body effect lemmas

What each frame-body writer of `src/quic.rs` writes: the octets at the
writer's position (`Wrote`) and the fields of RFC 9000 section 19 they
encode. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts QuicWriteFacts

namespace QuicWriteBodies

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Output facts of `Ack::write_to`. -/
structure AckWrote (x : quic.Ack) (bytes : Slice U8) (w w' : quic.wire.Writer)
    (d0 : List U8) (rs : List QuicSpec.AckRange) : Prop where
  wrote : Wrote w w' (d0 ++ spanBytes bytes x.ranges.span)
  head_enc : QuicSpec.VarintsEnc [x.head.largest.value.val, x.head.delay.value.val,
    x.head.count.value.val, x.head.first_range.value.val] (octs d0)
  len_eq : rs.length = x.head.count.value.val
  ranges_enc : QuicSpec.VarintsEnc (rs.flatMap fun y => [y.gap, y.len])
    (octs (spanBytes bytes x.ranges.span))
  not_neg : ¬ QuicSpec.AckNegative x.head.largest.value.val x.head.first_range.value.val rs

/-- Output facts of `AckEcn::write_to`. -/
structure AckEcnWrote (x : quic.AckEcn) (bytes : Slice U8) (w w' : quic.wire.Writer)
    (d0 d2 : List U8) (rs : List QuicSpec.AckRange) : Prop where
  wrote : Wrote w w' (d0 ++ spanBytes bytes x.ack.ranges.span ++ d2)
  head_enc : QuicSpec.VarintsEnc [x.ack.head.largest.value.val, x.ack.head.delay.value.val,
    x.ack.head.count.value.val, x.ack.head.first_range.value.val] (octs d0)
  len_eq : rs.length = x.ack.head.count.value.val
  ranges_enc : QuicSpec.VarintsEnc (rs.flatMap fun y => [y.gap, y.len])
    (octs (spanBytes bytes x.ack.ranges.span))
  not_neg : ¬ QuicSpec.AckNegative x.ack.head.largest.value.val x.ack.head.first_range.value.val rs
  ecn_enc : QuicSpec.VarintsEnc [x.counts.ect0.value.val, x.counts.ect1.value.val,
    x.counts.ce.value.val] (octs d2)

/-- Output facts of `NewConnectionId::write_to`. -/
structure NcidWrote (x : quic.NewConnectionId) (bytes : Slice U8) (w w' : quic.wire.Writer)
    (h : List U8) (b : U8) : Prop where
  wrote : Wrote w w' (h ++ b :: (spanBytes bytes x.id ++ x.reset_token.val))
  enc : QuicSpec.VarintsEnc [x.sequence.value.val, x.retire_prior_to.value.val] (octs h)
  byte_eq : b.val = (spanBytes bytes x.id).length
  len_ge : 1 ≤ (spanBytes bytes x.id).length
  len_le : (spanBytes bytes x.id).length ≤ 20

/-- One integer. -/
theorem one_wrote {w w' : quic.wire.Writer} {v : quic.varint.VarInt}
    (h : ∃ d, Wrote w w' d ∧ QuicSpec.VarintEnc v.value.val (octs d) ∧ d.length = v.width.val) :
    ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc [v.value.val] (octs d) := by
  obtain ⟨d, t, e, -⟩ := h
  exact ⟨d, t, varints_one e⟩

theorem limit_wrote (x : quic.Limit) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.Limit.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc [x.value.value.val] (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.Limit.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with varint_wrote w x.value hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => trivial
  | Ok u => exact one_wrote h1

theorem streamCount_wrote (x : quic.StreamCount) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.StreamCount.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc [x.value.value.val] (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.StreamCount.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [max_stream_count_eq]
  step as ⟨m, hm, _⟩
  split
  · simp
  · step with varint_wrote w x.value hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => trivial
    | Ok u => exact one_wrote h1

/-- Two integers, as `writer.varint(a)?; writer.varint(b)` writes them. -/
theorem two_wrote (w : quic.wire.Writer) (hw : WOk w) (a b : quic.varint.VarInt) :
    (do
      let (r, writer1, varint_back) ← quic.wire.Writer.varint w a
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r1, writer2, varint_back1) ← quic.wire.Writer.varint writer1 b
        let back := fun writer3 =>
          ({ w with out := (varint_back { writer1 with out := (varint_back1 writer3).out }).out } :
            quic.wire.Writer)
        ok (r1, writer2, back)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame quic.Error) residual
        let back := fun writer2 => ({ w with out := (varint_back writer2).out } : quic.wire.Writer)
        ok (r1, writer1, back)) ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc [a.value.val, b.value.val] (octs d)
      | .Err _ => True ⦄ := by
  step with varint_wrote w a hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨d1, t1, e1, -⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w1 b (wrote_ok t1) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d2, t2, e2, -⟩ := h2
      exact ⟨d1 ++ d2, wrote_trans t1 t2, varints_cons e1 (varints_one e2)⟩

theorem streamLimit_wrote (x : quic.StreamLimit) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.StreamLimit.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧
          QuicSpec.VarintsEnc [x.stream.value.val, x.value.value.val] (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.StreamLimit.Insts.Fictionet_proto_quicQuicWireWire.write_to
  exact two_wrote w hw x.stream x.value

theorem stopSending_wrote (x : quic.StopSending) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.StopSending.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧
          QuicSpec.VarintsEnc [x.stream.value.val, x.error_code.value.val] (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.StopSending.Insts.Fictionet_proto_quicQuicWireWire.write_to
  exact two_wrote w hw x.stream x.error_code

theorem resetStream_wrote (x : quic.ResetStream) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.ResetStream.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc
          [x.stream.value.val, x.error_code.value.val, x.final_size.value.val] (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.ResetStream.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with varint_wrote w x.stream hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨d1, t1, e1, -⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w1 x.error_code (wrote_ok t1) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d2, t2, e2, -⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_wrote w2 x.final_size (wrote_ok t2) as ⟨res, w3, b3, h3⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        obtain ⟨d3, t3, e3, -⟩ := h3
        exact ⟨d1 ++ (d2 ++ d3), wrote_trans t1 (wrote_trans t2 t3),
          varints_cons e1 (varints_cons e2 (varints_one e3))⟩

theorem ecn_wrote (x : quic.EcnCounts) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.EcnCounts.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc
          [x.ect0.value.val, x.ect1.value.val, x.ce.value.val] (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.EcnCounts.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with varint_wrote w x.ect0 hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨d1, t1, e1, -⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w1 x.ect1 (wrote_ok t1) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d2, t2, e2, -⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_wrote w2 x.ce (wrote_ok t2) as ⟨res, w3, b3, h3⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        obtain ⟨d3, t3, e3, -⟩ := h3
        exact ⟨d1 ++ (d2 ++ d3), wrote_trans t1 (wrote_trans t2 t3),
          varints_cons e1 (varints_cons e2 (varints_one e3))⟩

theorem ackHead_wrote (x : quic.AckHead) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.AckHead.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintsEnc
          [x.largest.value.val, x.delay.value.val, x.count.value.val, x.first_range.value.val]
          (octs d)
      | .Err _ => True ⦄ := by
  unfold quic.AckHead.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with QuicFrameFacts.ackHead_low x as ⟨res0, h0⟩
  cases res0 with
  | Err e => err_case
  | Ok l =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w x.largest hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_wrote w1 x.delay (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => err_case
      | Ok u =>
        obtain ⟨d2, t2, e2, -⟩ := h2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with varint_wrote w2 x.count (wrote_ok t2) as ⟨res, w3, b3, h3⟩
        cases res with
        | Err e => err_case
        | Ok u =>
          obtain ⟨d3, t3, e3, -⟩ := h3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with varint_wrote w3 x.first_range (wrote_ok t3) as ⟨res, w4, b4, h4⟩
          cases res with
          | Err e => trivial
          | Ok u =>
            obtain ⟨d4, t4, e4, -⟩ := h4
            exact ⟨d1 ++ (d2 ++ (d3 ++ d4)), wrote_trans t1 (wrote_trans t2 (wrote_trans t3 t4)),
              varints_cons e1 (varints_cons e2 (varints_cons e3 (varints_one e4)))⟩

/-- The acknowledged ranges of an ACK frame, as `Ack::write_to` checks and
copies them. -/
theorem ack_wrote (x : quic.Ack) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.Ack.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ (d0 : List U8) (rs : List QuicSpec.AckRange), AckWrote x bytes w w' d0 rs
      | .Err _ => True ⦄ := by
  unfold quic.Ack.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [lift, bind_ok]
  split
  · simp
  · step with over_spec bytes x.ranges.span as ⟨res, hres⟩
    cases res with
    | Err e => err_case
    | Ok r1 =>
      obtain ⟨hr1, hse, hel⟩ := hres
      subst hr1
      have h1 : Ok' (quic.wire.Reader.mk bytes x.ranges.span.start x.ranges.span.end) :=
        ⟨hse, hel⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with QuicFrameFacts.ackHead_low x.head as ⟨res2, h2⟩
      cases res2 with
      | Err e => err_case
      | Ok low =>
        obtain ⟨hfl, hlow⟩ := h2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with read_ranges_spec _ x.head.count.value low h1 as ⟨res3, r2, h3⟩
        cases res3 with
        | Err e => err_case
        | Ok u =>
          obtain ⟨c, rs, hrt⟩ := h3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val]
          split
          · simp
          · rename_i hz
            have hz' : r2.end.val - r2.at.val = 0 := by
              have := sat_sub_val r2.end r2.at
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
              rw [hz] at this
              simpa using this.symm
            have hc : c = spanBytes bytes x.ranges.span := by
              have hw2 := hrt.took.window_eq
              have hw0 : window r2 = [] := by
                simp only [window]
                rw [hz', List.take_zero]
              rw [hw0, List.append_nil] at hw2
              rw [← hw2]
              rfl
            subst hc
            step with ackHead_wrote x.head bytes w hw as ⟨res4, w1, b1, h4⟩
            cases res4 with
            | Err e => err_case
            | Ok u =>
              obtain ⟨d0, t0, e0⟩ := h4
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              step with span_wrote w1 bytes x.ranges.span (wrote_ok t0) as ⟨res5, w2, b2, h5⟩
              cases res5 with
              | Err e => trivial
              | Ok u =>
                obtain ⟨t5, -, -⟩ := h5
                refine ⟨d0, rs, AckWrote.mk (wrote_trans t0 t5) e0 hrt.len_eq hrt.enc ?_⟩
                rintro ⟨iv, hiv, hlt⟩
                simp only [QuicSpec.ackIntervals, List.mem_cons] at hiv
                rcases hiv with rfl | hiv
                · simp only at hlt
                  omega
                · have hcast : ((x.head.largest.value.val : Int) -
                      (x.head.first_range.value.val : Int)) = (low.val : Int) := by omega
                  rw [hcast] at hiv
                  have := hrt.nonneg iv hiv
                  omega

theorem ackEcn_wrote (x : quic.AckEcn) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.AckEcn.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ (d0 d2 : List U8) (rs : List QuicSpec.AckRange),
          AckEcnWrote x bytes w w' d0 d2 rs
      | .Err _ => True ⦄ := by
  unfold quic.AckEcn.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with ack_wrote x.ack bytes w hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨d0, rs, ha⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with ecn_wrote x.counts bytes w1 (wrote_ok ha.wrote) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨d2, t2, e2⟩ := h2
      exact ⟨d0, d2, rs, AckEcnWrote.mk (wrote_trans ha.wrote t2) ha.head_enc ha.len_eq
        ha.ranges_enc ha.not_neg e2⟩

/-- An integer, then octets after their length. -/
theorem varint_octets {w w1 w2 : quic.wire.Writer} {vs : List Nat} {d1 hd : List U8}
    {data : List U8} (t1 : Wrote w w1 d1) (e1 : QuicSpec.VarintsEnc vs (octs d1))
    (t2 : Wrote w1 w2 (hd ++ data)) (e2 : QuicSpec.VarintEnc data.length (octs hd)) :
    ∃ h, Wrote w w2 (h ++ data) ∧ QuicSpec.VarintsEnc (vs ++ [(octs data).length]) (octs h) := by
  refine ⟨d1 ++ hd, by simpa [List.append_assoc] using wrote_trans t1 t2, ?_⟩
  rw [List.map_append, List.length_map]
  exact QuicFrameFacts.varints_append e1 (varints_one e2)

theorem crypto_wrote (x : quic.Crypto) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.Crypto.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.data.data) ∧ QuicSpec.VarintsEnc
          [x.offset.value.val, (octs (spanBytes bytes x.data.data)).length] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.Crypto.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with crypto_check_ok x as ⟨res0⟩
  cases res0 with
  | Err e => err_case
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w x.offset hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with octets_wrote w1 bytes x.data (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        obtain ⟨hd, t2, e2, -⟩ := h2
        exact varint_octets t1 (varints_one e1) t2 e2

theorem newToken_wrote (x : quic.NewToken) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.NewToken.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.token.data) ∧ QuicSpec.VarintsEnc
          [(octs (spanBytes bytes x.token.data)).length] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.NewToken.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
  split
  · simp
  · step with octets_wrote w bytes x.token hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨hd, t1, e1, -⟩ := h1
      refine ⟨hd, t1, ?_⟩
      rw [List.length_map]
      exact varints_one e1

theorem stream_wrote (x : quic.Stream) (bytes : Slice U8) (w : quic.wire.Writer) (hw : WOk w) :
    quic.Stream.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.data) ∧
          QuicSpec.VarintsEnc [x.id.value.val] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.Stream.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  step with end_fits_ok as ⟨b⟩
  split
  · step with varint_wrote w x.id hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with span_wrote w1 bytes x.data (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        obtain ⟨t2, -, -⟩ := h2
        exact ⟨d1, wrote_trans t1 t2, varints_one e1⟩
  · simp

theorem streamOffset_wrote (x : quic.StreamOffset) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.StreamOffset.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.data) ∧
          QuicSpec.VarintsEnc [x.id.value.val, x.offset.value.val] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.StreamOffset.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  step with end_fits_ok as ⟨b⟩
  split
  · step with varint_wrote w x.id hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_wrote w1 x.offset (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => err_case
      | Ok u =>
        obtain ⟨d2, t2, e2, -⟩ := h2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with span_wrote w2 bytes x.data (wrote_ok t2) as ⟨res, w3, b3, h3⟩
        cases res with
        | Err e => trivial
        | Ok u =>
          obtain ⟨t3, -, -⟩ := h3
          refine ⟨d1 ++ d2, by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3),
            varints_cons e1 (varints_one e2)⟩
  · simp

theorem streamLength_wrote (x : quic.StreamLength) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.StreamLength.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.data.data) ∧ QuicSpec.VarintsEnc
          [x.id.value.val, (octs (spanBytes bytes x.data.data)).length] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.StreamLength.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  step with end_fits_ok as ⟨b⟩
  split
  · step with varint_wrote w x.id hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with octets_wrote w1 bytes x.data (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        obtain ⟨hd, t2, e2, -⟩ := h2
        exact varint_octets t1 (varints_one e1) t2 e2
  · simp

theorem streamOffsetLength_wrote (x : quic.StreamOffsetLength) (bytes : Slice U8)
    (w : quic.wire.Writer) (hw : WOk w) :
    quic.StreamOffsetLength.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.data.data) ∧ QuicSpec.VarintsEnc
          [x.id.value.val, x.offset.value.val, (octs (spanBytes bytes x.data.data)).length] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.StreamOffsetLength.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  step with end_fits_ok as ⟨b⟩
  split
  · step with varint_wrote w x.id hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_wrote w1 x.offset (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => err_case
      | Ok u =>
        obtain ⟨d2, t2, e2, -⟩ := h2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with octets_wrote w2 bytes x.data (wrote_ok t2) as ⟨res, w3, b3, h3⟩
        cases res with
        | Err e => trivial
        | Ok u =>
          obtain ⟨hd, t3, e3, -⟩ := h3
          have := varint_octets (wrote_trans t1 t2) (vs := [x.id.value.val, x.offset.value.val])
            (varints_cons e1 (varints_one e2)) t3 e3
          simpa using this
  · simp

theorem connectionClose_wrote (x : quic.ConnectionClose) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.ConnectionClose.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.reason.data) ∧ QuicSpec.VarintsEnc
          [x.error_code.value.val, x.frame_type.value.val,
            (octs (spanBytes bytes x.reason.data)).length] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.ConnectionClose.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with varint_wrote w x.error_code hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨d1, t1, e1, -⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w1 x.frame_type (wrote_ok t1) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d2, t2, e2, -⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with octets_wrote w2 bytes x.reason (wrote_ok t2) as ⟨res, w3, b3, h3⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        obtain ⟨hd, t3, e3, -⟩ := h3
        have := varint_octets (wrote_trans t1 t2) (vs := [x.error_code.value.val,
          x.frame_type.value.val]) (varints_cons e1 (varints_one e2))
          t3 e3
        simpa using this

theorem applicationClose_wrote (x : quic.ApplicationClose) (bytes : Slice U8)
    (w : quic.wire.Writer) (hw : WOk w) :
    quic.ApplicationClose.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ h, Wrote w w' (h ++ spanBytes bytes x.reason.data) ∧ QuicSpec.VarintsEnc
          [x.error_code.value.val, (octs (spanBytes bytes x.reason.data)).length] (octs h)
      | .Err _ => True ⦄ := by
  unfold quic.ApplicationClose.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with varint_wrote w x.error_code hw as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨d1, t1, e1, -⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with octets_wrote w1 bytes x.reason (wrote_ok t1) as ⟨res, w2, b2, h2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨hd, t2, e2, -⟩ := h2
      exact varint_octets t1 (varints_one e1) t2 e2

theorem ncid_wrote (x : quic.NewConnectionId) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : WOk w) :
    quic.NewConnectionId.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ (h : List U8) (b : U8), NcidWrote x bytes w w' h b
      | .Err _ => True ⦄ := by
  unfold quic.NewConnectionId.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with ncid_check_spec x as ⟨res0, h0⟩
  cases res0 with
  | Err e => err_case
  | Ok u =>
    obtain ⟨-, hlt, h20⟩ := h0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_wrote w x.sequence hw as ⟨res, w1, b1, h1⟩
    cases res with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_wrote w1 x.retire_prior_to (wrote_ok t1) as ⟨res, w2, b2, h2⟩
      cases res with
      | Err e => err_case
      | Ok u =>
        obtain ⟨d2, t2, e2, -⟩ := h2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          fictionet_codec.parse.Span.len, lift]
        step with byte_wrote w2 _ (wrote_ok t2) as ⟨res, w3, b3, h3⟩
        cases res with
        | Err e => err_case
        | Ok u =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with span_wrote w3 bytes x.id (wrote_ok h3) as ⟨res, w4, b4, h4⟩
          cases res with
          | Err e => err_case
          | Ok u =>
            obtain ⟨t4, hse, hel⟩ := h4
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
            step with bytes_wrote w4 _ (wrote_ok t4) as ⟨res, w5, b5, h5⟩
            cases res with
            | Err e => trivial
            | Ok u =>
              have hsl : (spanBytes bytes x.id).length = x.id.end.val - x.id.start.val := by
                simp only [spanBytes, List.length_take, List.length_drop]
                omega
              have hb : (UScalar.cast .U8 (core.num.Usize.saturating_sub x.id.end x.id.start)).val =
                  (spanBytes bytes x.id).length := by
                rw [UScalar.cast_val_eq, sat_sub_val, hsl]
                simp only [UScalarTy.U8_numBits_eq]
                omega
              refine ⟨d1 ++ d2, UScalar.cast .U8 (core.num.Usize.saturating_sub x.id.end x.id.start),
                NcidWrote.mk ?_ (varints_cons e1 (varints_one e2)) hb (by omega) (by omega)⟩
              have := wrote_trans t1 (wrote_trans t2 (wrote_trans h3 (wrote_trans t4 h5)))
              simpa [Array.to_slice, List.append_assoc] using this

theorem pathData_wrote (x : quic.PathData) (bytes : Slice U8) (w : quic.wire.Writer) :
    quic.PathData.Insts.Fictionet_proto_quicQuicWireWire.write_to x bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' x.data.val
      | .Err _ => True ⦄ := by
  unfold quic.PathData.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with path_wrote w x as ⟨res, w1, b1, h1⟩
  cases res with
  | Err e => trivial
  | Ok u => exact h1

end QuicWriteBodies
