import QuicProofs.Effect.FrameBodies

/-! # Reading QUIC frames: stream, control, and top dispatch effect lemmas -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicFrameFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Output facts of `Reader::rest`. -/
structure RestTook (r r' : quic.wire.Reader) (sp : fictionet_codec.parse.Span) : Prop where
  took : Took r r' (spanBytes r.bytes sp)
  at_end : r'.at = r.end
  start_eq : sp.start = r.at
  end_eq : sp.end = r.end

/-- Output facts of a STREAM frame running to the end of the reader's part. -/
structure StreamEndTook (r r' : quic.wire.Reader) (vs : List Nat)
    (sp : fictionet_codec.parse.Span) (a d : List U8) : Prop where
  took : Took r r' (a ++ d)
  enc : QuicSpec.VarintsEnc vs (octs a)
  data_eq : d = spanBytes r.bytes sp
  at_end : r'.at = r.end

/-- Output facts of `NewConnectionId::read_from`. -/
structure NcidTook (r r' : quic.wire.Reader) (x : quic.NewConnectionId)
    (a : List U8) (lb : U8) (d : List U8) : Prop where
  took : Took r r' (a ++ [lb] ++ d ++ x.reset_token.val)
  enc : QuicSpec.VarintsEnc [x.sequence.value.val, x.retire_prior_to.value.val] (octs a)
  lb_eq : lb.val = d.length
  data_eq : d = spanBytes r.bytes x.id
  len_ge : 1 ≤ d.length
  len_le : d.length ≤ 20
  retire_le : x.retire_prior_to.value.val ≤ x.sequence.value.val

/-- Output facts of `Frame::read_from` on a decoded frame. -/
structure FrameReadOk (r0 r' : quic.wire.Reader) (f : quic.Frame) (c : List U8)
    (F : QuicSpec.Frame) (M : Slice U8 → quic.Frame → QuicSpec.Frame → Prop) : Prop where
  took : Took r0 r' c
  wire : QuicSpec.FrameWire (r'.at.val = r0.end.val) F true (octs c)
  meaning : M r0.bytes f F

theorem rest_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.rest r ⦃ sp r' => RestTook r r' sp ⦄ := by
  unfold quic.wire.Reader.rest
  simp only [spec_ok]
  obtain ⟨h1, h2⟩ := h
  refine RestTook.mk (Took.mk rfl rfl ?_ (le_refl _) ?_) rfl rfl rfl
  · simp only [spanBytes, List.length_take, List.length_drop]
    simp only [Slice.length] at h2
    omega
  · simp only [window, spanBytes, Nat.sub_self, List.take_zero, List.append_nil]

theorem stream_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Stream.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, StreamEndTook r r' [x.id.value.val] x.data a d
      | .Err _ => True ⦄ := by
  unfold quic.Stream.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with rest_took r1 (took_ok h t1) as ⟨sp, r2, hrest⟩
    simp only [fictionet_codec.parse.Span.len, bind_ok]
    step with end_fits_ok as ⟨b⟩
    split
    · simp only [spec_ok]
      refine ⟨c1, spanBytes r1.bytes sp, StreamEndTook.mk (took_trans t1 hrest.took)
        (varints_one e1) (by rw [spanBytes, spanBytes, t1.bytes]) (by rw [hrest.at_end, t1.end_eq])⟩
    · simp

theorem streamOffset_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamOffset.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, StreamEndTook r r' [x.id.value.val, x.offset.value.val] x.data a d
      | .Err _ => True ⦄ := by
  unfold quic.StreamOffset.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with rest_took r2 (took_ok (took_ok h t1) t2) as ⟨sp, r3, hrest⟩
      simp only [fictionet_codec.parse.Span.len, bind_ok]
      step with end_fits_ok as ⟨b⟩
      split
      · simp only [spec_ok]
        refine ⟨c1 ++ c2, spanBytes r2.bytes sp,
          StreamEndTook.mk ?_ (varints_cons e1 (varints_one e2)) ?_ ?_⟩
        · have := took_trans t1 (took_trans t2 hrest.took)
          simpa [List.append_assoc] using this
        · rw [spanBytes, spanBytes, t2.bytes, t1.bytes]
        · rw [hrest.at_end, t2.end_eq, t1.end_eq]
      · simp

theorem streamLength_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamLength.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, BytesBodyTook r r' [x.id.value.val] x.data.data a d
      | .Err _ => True ⦄ := by
  unfold quic.StreamLength.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with octets_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok o =>
      obtain ⟨hd, d, ho⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        fictionet_codec.parse.Span.len]
      step with end_fits_ok as ⟨b⟩
      split
      · simp only [spec_ok]
        refine ⟨c1 ++ hd, d, BytesBodyTook.mk ?_
          (varints_octets (vs := [_]) (varints_one e1) ho.enc) ?_⟩
        · have := took_trans t1 ho.took
          simpa [List.append_assoc] using this
        · rw [ho.data_eq, spanBytes, t1.bytes]
      · simp

theorem streamOffsetLength_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamOffsetLength.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, BytesBodyTook r r' [x.id.value.val, x.offset.value.val] x.data.data a d
      | .Err _ => True ⦄ := by
  unfold quic.StreamOffsetLength.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with octets_took r2 (took_ok (took_ok h t1) t2) as ⟨res, r3, hres⟩
      cases res with
      | Err e => err_case
      | Ok o =>
        obtain ⟨hd, d, ho⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          fictionet_codec.parse.Span.len]
        step with end_fits_ok as ⟨b⟩
        split
        · simp only [spec_ok]
          refine ⟨c1 ++ c2 ++ hd, d, BytesBodyTook.mk ?_
            (varints_octets (vs := [_, _]) (varints_cons e1 (varints_one e2)) ho.enc) ?_⟩
          · have := took_trans t1 (took_trans t2 ho.took)
            simpa [List.append_assoc] using this
          · rw [ho.data_eq, spanBytes, t2.bytes, t1.bytes]
        · simp


theorem take_window (r : quic.wire.Reader) (k : Nat) (hk : k ≤ r.end.val - r.at.val) :
    (window r).take k = (r.bytes.val.drop r.at.val).take k := by
  simp only [window, List.take_take]
  rw [Nat.min_eq_left hk]

theorem array_took (r : quic.wire.Reader) (h : Ok' r) (N : Usize) :
    quic.wire.Reader.array N r ⦃ res r' =>
      match res with
      | .Ok a => Took r r' a.val
      | .Err _ => True ⦄ := by
  unfold quic.wire.Reader.array
  step with span_spec r N h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok sp =>
    obtain ⟨hle, hadv, hs, hend⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have t := took_of_adv h hadv
    have hsp_le : sp.start.val ≤ sp.end.val := by rw [hs, hend, hadv.at_eq]; omega
    have hsp_end : sp.end.val ≤ r1.bytes.length := by
      rw [hend, hadv.bytes]; have := hadv.at_le; have := h.2; omega
    step as ⟨s, back, hs1, hback⟩
    step as ⟨s1, hs1v, hs1l⟩
    have hsl : s.length = s1.length := by
      rw [hs1l, hend, hs, hadv.at_eq]
      simp only [Slice.length, hs1, Array.repeat_val, List.length_replicate]
      omega
    step as ⟨s2, hs2⟩
    have : (back s2).val = (window r).take N.val := by
      have hl2 : s2.val.length = N.val := by
        rw [hs2]; simp only [Slice.length] at hs1l; rw [hs1l, hend, hs, hadv.at_eq]; omega
      rw [hback, Array.from_slice_val _ _ hl2, hs2, hs1v, hs, hend, hadv.bytes, take_window r _ hle]
      simp only [List.slice, hadv.at_eq]
      congr 1
      omega
    rw [this]
    exact t

theorem path_data_pz_size :
    (quic.PathData.Insts.Fictionet_pzFromBytes : fictionet_pz.FromBytes quic.PathData).SIZE =
      ok 8#usize := by
  unfold quic.PathData.Insts.Fictionet_pzFromBytes quic.PathData.Insts.Fictionet_pzFromBytes.SIZE
  rfl

theorem pathData_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.PathData.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => Took r r' x.data.val
      | .Err _ => True ⦄ := by
  unfold quic.PathData.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (reader_read_spec quic.PathData.Insts.Fictionet_pzFromBytes 8#usize
    path_data_pz_size r h (fun x bs => x.data.val = bs) (by
      intro s hsl
      show quic.PathData.Insts.Fictionet_pzFromBytes.read_from_prefix s ⦃ _ => _ ⦄
      rw [quic.PathData.read_from_prefix_eq]
      have hlen : ¬ s.length < (8#usize).val := by rw [hsl]; decide
      simp only [Pz.readOf, hlen, ↓reduceDIte, spec_ok]
      have hw := quic.PathData.read_write (Pz.headOf 8#usize s hlen)
      simp only [quic.PathData.bytes] at hw
      rw [hw, Pz.headOf_val]
      have : (8#usize).val = s.val.length := by simpa [Slice.length] using hsl.symm
      rw [this, List.take_length]))
  rintro ⟨res, r'⟩ hres
  dsimp only [Std.WP.uncurry'] at hres ⊢
  cases res with
  | Err _ => trivial
  | Ok x =>
    dsimp only
    obtain ⟨_, hadv, hx⟩ := hres
    rw [hx]
    exact took_of_adv h hadv

theorem max_cid_len_eq : quic.MAX_CID_LEN = 20#usize := by
  unfold quic.MAX_CID_LEN
  rfl

theorem ncid_check_spec (x : quic.NewConnectionId) :
    quic.NewConnectionId.check x ⦃ res =>
      match res with
      | .Ok _ => x.retire_prior_to.value.val ≤ x.sequence.value.val ∧
          x.id.start.val < x.id.end.val ∧ x.id.end.val - x.id.start.val ≤ 20
      | .Err _ => True ⦄ := by
  unfold quic.NewConnectionId.check
  split
  · simp
  · rename_i h1
    simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
    split
    · simp
    · rename_i h2
      simp only [fictionet_codec.parse.Span.len, bind_ok]
      have hs := sat_sub_val x.id.end x.id.start
      split
      · simp
      · rename_i h3
        simp only [spec_ok]
        simp only [max_cid_len_eq] at h3
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem byte_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.byte r ⦃ res r' =>
      match res with
      | .Ok b => Took r r' [b]
      | .Err _ => True ⦄ := by
  apply spec_mono (byte_spec r h)
  rintro ⟨res, r'⟩ hres
  dsimp only [Std.WP.uncurry'] at hres ⊢
  cases res with
  | Err e => trivial
  | Ok b =>
    obtain ⟨hw, hadv⟩ := hres
    exact Took.mk hadv.bytes hadv.end_eq (by simpa using hadv.at_eq) hadv.at_le (by simpa using hw)

theorem ncid_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.NewConnectionId.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a lb d, NcidTook r r' x a lb d
      | .Err _ => True ⦄ := by
  unfold quic.NewConnectionId.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have h1 := took_ok h t1
    step with varint_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have h2 := took_ok h1 t2
      split
      · simp
      · step with byte_took r2 h2 as ⟨res, r3, hres⟩
        cases res with
        | Err e => err_case
        | Ok lb =>
          have t3 := hres
          have h3 := took_ok h2 t3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
          step with span_spec r3 (core.convert.num.FromUsizeU8.from lb) h3 as ⟨res, r4, hres⟩
          cases res with
          | Err e => err_case
          | Ok sp =>
            obtain ⟨hle, hadv, hs, hend⟩ := hres
            have t4 := took_of_adv h3 hadv
            have h4 := took_ok h3 t4
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with array_took r4 h4 16#usize as ⟨res, r5, hres⟩
            cases res with
            | Err e => err_case
            | Ok tk =>
              have t5 := hres
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              step with ncid_check_spec as ⟨res6, h6⟩
              cases res6 with
              | Err e => err_case
              | Ok u =>
                obtain ⟨hrpt, hne, h20⟩ := h6
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
                have hlb : (core.convert.num.FromUsizeU8.from lb).val = lb.val :=
                  core.convert.num.FromUsizeU8.from_val_eq lb
                have hd : (window r3).take (core.convert.num.FromUsizeU8.from lb).val =
                    spanBytes r.bytes sp := by
                  simp only [window, spanBytes, hs, hend, hadv.at_eq, List.take_take,
                    t3.bytes, t2.bytes, t1.bytes]
                  rw [Nat.min_eq_left hle]
                  congr 1
                  omega
                have hdl : ((window r3).take (core.convert.num.FromUsizeU8.from lb).val).length =
                    lb.val := by
                  rw [List.length_take, window_length r3 h3, hlb]; omega
                have hspan : sp.end.val - sp.start.val = lb.val := by
                  rw [hend, hs, hadv.at_eq, hlb]; omega
                refine ⟨c1 ++ c2, lb, (window r3).take (core.convert.num.FromUsizeU8.from lb).val,
                  NcidTook.mk ?_ (varints_cons e1 (varints_one e2)) hdl.symm hd
                    (by rw [hdl]; omega) (by rw [hdl]; omega) hrpt⟩
                have := took_trans t1 (took_trans t2 (took_trans t3 (took_trans t4 t5)))
                simpa [List.append_assoc] using this


/-- A one-octet Frame Type below 64, then a body the spec's `BodyEnc` gives:
a frame on the wire with its type in the shortest encoding (RFC 9000
section 12.4). -/
theorem frameWire_of {atEnd : Prop} {F : QuicSpec.Frame} (tag : U8) (body : List U8)
    (ht : tag.val < 64) (hb : QuicSpec.BodyEnc atEnd F tag.val (octs body)) :
    QuicSpec.FrameWire atEnd F true (octs (tag :: body)) := by
  exists tag.val, [⟨tag.bv⟩], octs body
  refine ⟨rfl, ?_, ?_, hb⟩
  · refine ⟨0, rfl, by simpa using ht, ?_⟩
    simp [Wire.Varint.value, Wire.beNat]
    rfl
  · simp [QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, ht]


/-- The spec's frame for a translated one, read from the octets `bs`. -/
def Meaning (bs : Slice U8) : quic.Frame → QuicSpec.Frame → Prop
  | .Padding, F => F = .padding
  | .Ping, F => F = .ping
  | .Ack a, F => ∃ rs : List QuicSpec.AckRange,
      F = .ack a.head.largest.value.val a.head.delay.value.val a.head.first_range.value.val rs none ∧
      rs.length = a.head.count.value.val ∧
      QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs (spanBytes bs a.ranges.span)) ∧
      ¬ QuicSpec.AckNegative a.head.largest.value.val a.head.first_range.value.val rs
  | .AckEcn a, F => ∃ rs : List QuicSpec.AckRange,
      F = .ack a.ack.head.largest.value.val a.ack.head.delay.value.val
        a.ack.head.first_range.value.val rs
        (some ⟨a.counts.ect0.value.val, a.counts.ect1.value.val, a.counts.ce.value.val⟩) ∧
      rs.length = a.ack.head.count.value.val ∧
      QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs (spanBytes bs a.ack.ranges.span)) ∧
      ¬ QuicSpec.AckNegative a.ack.head.largest.value.val a.ack.head.first_range.value.val rs
  | .ResetStream x, F =>
      F = .resetStream x.stream.value.val x.error_code.value.val x.final_size.value.val
  | .StopSending x, F => F = .stopSending x.stream.value.val x.error_code.value.val
  | .Crypto x, F => F = .crypto x.offset.value.val (octs (spanBytes bs x.data.data))
  | .NewToken x, F => F = .newToken (octs (spanBytes bs x.token.data))
  | .Stream x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data)) false
  | .StreamFin x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data)) true
  | .StreamLength x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data.data)) false
  | .StreamLengthFin x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data.data)) true
  | .StreamOffset x, F => F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data)) false
  | .StreamOffsetFin x, F => F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data)) true
  | .StreamOffsetLength x, F =>
      F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data.data)) false
  | .StreamOffsetLengthFin x, F =>
      F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data.data)) true
  | .MaxData x, F => F = .maxData x.value.value.val
  | .MaxStreamData x, F => F = .maxStreamData x.stream.value.val x.value.value.val
  | .MaxStreamsBidi x, F => F = .maxStreams .bidi x.value.value.val
  | .MaxStreamsUni x, F => F = .maxStreams .uni x.value.value.val
  | .DataBlocked x, F => F = .dataBlocked x.value.value.val
  | .StreamDataBlocked x, F => F = .streamDataBlocked x.stream.value.val x.value.value.val
  | .StreamsBlockedBidi x, F => F = .streamsBlocked .bidi x.value.value.val
  | .StreamsBlockedUni x, F => F = .streamsBlocked .uni x.value.value.val
  | .NewConnectionId x, F => F = .newConnectionId x.sequence.value.val
      x.retire_prior_to.value.val (octs (spanBytes bs x.id)) (octs x.reset_token.val)
  | .RetireConnectionId x, F => F = .retireConnectionId x.value.value.val
  | .PathChallenge x, F => F = .pathChallenge (octs x.data.val)
  | .PathResponse x, F => F = .pathResponse (octs x.data.val)
  | .ConnectionClose x, F => F = .connectionCloseQuic x.error_code.value.val
      x.frame_type.value.val (octs (spanBytes bs x.reason.data))
  | .ApplicationClose x, F => F = .connectionCloseApp x.error_code.value.val (octs (spanBytes bs x.reason.data))
  | .HandshakeDone, F => F = .handshakeDone

/-- What a frame read from `r0` with its type octet already taken (`r1`)
must meet. -/
abbrev FramePost (r0 : quic.wire.Reader) :
    core.result.Result quic.Frame quic.Error × quic.wire.Reader → Prop
  | (.Ok f, r') => ∃ c F, FrameReadOk r0 r' f c F Meaning
  | (.Err _, _) => True

theorem framePost_ok {r0 r' : quic.wire.Reader} {f : quic.Frame}
    (c : List U8) (F : QuicSpec.Frame) (ht : Took r0 r' c)
    (hw : QuicSpec.FrameWire (r'.at.val = r0.end.val) F true (octs c))
    (hm : Meaning r0.bytes f F) : FramePost r0 (.Ok f, r') :=
  ⟨c, F, FrameReadOk.mk ht hw hm⟩

private theorem bodyEnc_ncid {atEnd : Prop} {seq rpt : Nat} {cid tok a body : QuicSpec.Bytes}
    (h1 : 1 ≤ cid.length) (h20 : cid.length ≤ 20) (htk : tok.length = 16)
    (henc : QuicSpec.VarintsEnc [seq, rpt] a)
    (hbody : body = a ++ [UInt8.ofNat cid.length] ++ cid ++ tok) :
    QuicSpec.BodyEnc atEnd (.newConnectionId seq rpt cid tok) 0x18 body := by
  refine ⟨rfl, h1, h20, ?_⟩
  refine ⟨htk, ?_⟩
  exists a

private theorem bodyEnc_stream {atEnd : Prop} {id off : Nat} {data a body : QuicSpec.Bytes}
    {fin : Bool} {ft : Nat} (hasOff hasLen : Bool)
    (hft : ft = 0x08 + 4 * hasOff.toNat + 2 * hasLen.toNat + fin.toNat)
    (hoff : hasOff = false → off = 0)
    (hend : hasLen = false → atEnd)
    (henc : QuicSpec.VarintsEnc
      ([id] ++ (if hasOff then [off] else []) ++ (if hasLen then [data.length] else [])) a)
    (hbody : body = a ++ data) :
    QuicSpec.BodyEnc atEnd (.stream id off data fin) ft body := by
  exists hasOff, hasLen
  refine ⟨hft, hoff, hend, ?_⟩
  exists a

theorem oct_ofNat (b : U8) : (⟨b.bv⟩ : UInt8) = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have : b.val < 256 := by have := b.hBounds; simpa using this
  show b.val = (UInt8.ofNat b.val).toNat
  rw [UInt8.toNat_ofNat']
  omega

theorem took_cons {r0 r1 r2 : quic.wire.Reader} {tag : U8} {c : List U8}
    (t0 : Took r0 r1 [tag]) (t2 : Took r1 r2 c) : Took r0 r2 (tag :: c) := by
  simpa using took_trans t0 t2

theorem took_bytes_eq {r0 r1 : quic.wire.Reader} {c : List U8} (t : Took r0 r1 c) :
    r1.bytes = r0.bytes := t.bytes

theorem took_end_eq {r0 r1 : quic.wire.Reader} {c : List U8} (t : Took r0 r1 c) :
    r1.end = r0.end := t.end_eq

/-- Closes the branch of a refused frame read. -/
macro "ferr" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, FramePost])

/-- Frames from the limit tags on. -/
theorem read_control_spec (r0 r1 : quic.wire.Reader) (tag : U8) (h0 : Ok' r0)
    (t0 : Took r0 r1 [tag]) :
    quic.Frame.read_control tag r1 ⦃ res r' => FramePost r0 (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  unfold quic.Frame.read_control
  split
  · step with limit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.maxData x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with streamLimit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.maxStreamData x.stream.value.val x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.maxStreams .bidi x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.maxStreams .uni x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with limit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.dataBlocked x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with streamLimit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.streamDataBlocked x.stream.value.val x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.streamsBlocked .bidi x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.streamsBlocked .uni x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · -- NEW_CONNECTION_ID
    step with ncid_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, lb, d, hn⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.newConnectionId x.sequence.value.val x.retire_prior_to.value.val
        (octs (spanBytes r0.bytes x.id)) (octs x.reset_token.val))
        (took_cons t0 hn.took) (frameWire_of _ _ (by decide) ?_) rfl
      have htk : (octs x.reset_token.val).length = 16 := by simp
      refine bodyEnc_ncid (by simpa [hn.data_eq, hb1] using hn.len_ge)
        (by simpa [hn.data_eq, hb1] using hn.len_le) htk hn.enc ?_
      simp only [List.map_append, List.map_cons, List.map_nil, oct_ofNat, hn.lb_eq, hn.data_eq,
        hb1, List.length_map]
  · step with limit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.retireConnectionId x.value.value.val) (took_cons t0 t2)
        (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
  · step with pathData_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.pathChallenge (octs x.data.val)) (took_cons t0 hres)
        (frameWire_of _ _ (by decide) ⟨by decide, by simp, rfl⟩) rfl
  · step with pathData_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact framePost_ok _ (.pathResponse (octs x.data.val)) (took_cons t0 hres)
        (frameWire_of _ _ (by decide) ⟨by decide, by simp, rfl⟩) rfl
  · step with connectionClose_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hbb⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.connectionCloseQuic x.error_code.value.val x.frame_type.value.val
        (octs (spanBytes r0.bytes x.reason.data))) (took_cons t0 hbb.took)
        (frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩) rfl
      · simpa [hbb.data_eq, hb1] using hbb.enc
      · simp [hbb.data_eq, hb1]
  · step with applicationClose_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hbb⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.connectionCloseApp x.error_code.value.val
        (octs (spanBytes r0.bytes x.reason.data))) (took_cons t0 hbb.took)
        (frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩) rfl
      · simpa [hbb.data_eq, hb1] using hbb.enc
      · simp [hbb.data_eq, hb1]
  · simp only [spec_ok]
    exact framePost_ok _ .handshakeDone (took_cons t0 (took_nil r1 h1))
      (frameWire_of _ _ (by decide) ⟨by decide, rfl⟩) rfl
  · simp [FramePost]

/-- Frames from the stream-data tags on. -/
theorem read_stream_spec (r0 r1 : quic.wire.Reader) (tag : U8) (h0 : Ok' r0)
    (t0 : Took r0 r1 [tag]) :
    quic.Frame.read_stream tag r1 ⦃ res r' => FramePost r0 (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  have he1 := took_end_eq t0
  unfold quic.Frame.read_stream
  split
  · step with stream_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hs⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data)) false)
        (took_cons t0 hs.took) (frameWire_of _ _ (by decide)
          (bodyEnc_stream false false (by decide) (fun _ => rfl) (fun _ => ?_)
            (by simpa using hs.enc) ?_)) rfl
      · rw [hs.at_end, he1]
      · simp [hs.data_eq, hb1]
  · step with stream_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hs⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data)) true)
        (took_cons t0 hs.took) (frameWire_of _ _ (by decide)
          (bodyEnc_stream false false (by decide) (fun _ => rfl) (fun _ => ?_)
            (by simpa using hs.enc) ?_)) rfl
      · rw [hs.at_end, he1]
      · simp [hs.data_eq, hb1]
  · step with streamLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hbb⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data.data)) false)
        (took_cons t0 hbb.took) (frameWire_of _ _ (by decide)
          (bodyEnc_stream (a := octs a) false true (by decide) (fun _ => rfl) (fun h => absurd h (by decide))
            ?_ ?_)) rfl
      · simpa [hbb.data_eq, hb1] using hbb.enc
      · simp [hbb.data_eq, hb1]
  · step with streamLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hbb⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data.data)) true)
        (took_cons t0 hbb.took) (frameWire_of _ _ (by decide)
          (bodyEnc_stream (a := octs a) false true (by decide) (fun _ => rfl) (fun h => absurd h (by decide))
            ?_ ?_)) rfl
      · simpa [hbb.data_eq, hb1] using hbb.enc
      · simp [hbb.data_eq, hb1]
  · step with streamOffset_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hs⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val x.offset.value.val
        (octs (spanBytes r0.bytes x.data)) false) (took_cons t0 hs.took)
        (frameWire_of _ _ (by decide) (bodyEnc_stream true false (by decide)
          (fun h => absurd h (by decide)) (fun _ => ?_) (by simpa using hs.enc) ?_)) rfl
      · rw [hs.at_end, he1]
      · simp [hs.data_eq, hb1]
  · step with streamOffset_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hs⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val x.offset.value.val
        (octs (spanBytes r0.bytes x.data)) true) (took_cons t0 hs.took)
        (frameWire_of _ _ (by decide) (bodyEnc_stream true false (by decide)
          (fun h => absurd h (by decide)) (fun _ => ?_) (by simpa using hs.enc) ?_)) rfl
      · rw [hs.at_end, he1]
      · simp [hs.data_eq, hb1]
  · step with streamOffsetLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hbb⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val x.offset.value.val
        (octs (spanBytes r0.bytes x.data.data)) false) (took_cons t0 hbb.took)
        (frameWire_of _ _ (by decide) (bodyEnc_stream (a := octs a) true true (by decide)
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) ?_ ?_)) rfl
      · simpa [hbb.data_eq, hb1] using hbb.enc
      · simp [hbb.data_eq, hb1]
  · step with streamOffsetLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, hbb⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine framePost_ok _ (.stream x.id.value.val x.offset.value.val
        (octs (spanBytes r0.bytes x.data.data)) true) (took_cons t0 hbb.took)
        (frameWire_of _ _ (by decide) (bodyEnc_stream (a := octs a) true true (by decide)
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) ?_ ?_)) rfl
      · simpa [hbb.data_eq, hb1] using hbb.enc
      · simp [hbb.data_eq, hb1]
  · exact read_control_spec r0 r1 tag h0 t0

/-- `Frame::read_from`: a frame read is a frame on the wire, in the
shortest type encoding, whose meaning is the translated frame. -/
theorem frame_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      FramePost r (res, r') ⦄ := by
  unfold quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with byte_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => ferr
  | Ok tag =>
    have t0 := hres
    have h1 := took_ok h t0
    have hb1 := took_bytes_eq t0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    · simp only [spec_ok]
      exact framePost_ok _ .padding (took_cons t0 (took_nil r1 h1))
        (frameWire_of _ _ (by decide) ⟨by decide, rfl⟩) rfl
    · simp only [spec_ok]
      exact framePost_ok _ .ping (took_cons t0 (took_nil r1 h1))
        (frameWire_of _ _ (by decide) ⟨by decide, rfl⟩) rfl
    · step with ack_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c0, c, rs, ha⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine framePost_ok _ (.ack x.head.largest.value.val x.head.delay.value.val
            x.head.first_range.value.val rs none) (took_cons t0 ha.took)
            (frameWire_of _ _ (by decide) ⟨by decide, ?_⟩) ?_
        · rw [ha.len_eq]
          have := varints_append ha.head_enc ha.ranges_enc
          simpa [List.map_append] using this
        · exists rs
          refine ⟨rfl, ha.len_eq, ?_, ha.not_neg⟩
          rw [← hb1, ← ha.span_eq]
          exact ha.ranges_enc
    · step with ackEcn_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨s, rs, ha⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine framePost_ok _ (.ack x.ack.head.largest.value.val x.ack.head.delay.value.val
            x.ack.head.first_range.value.val rs
            (some ⟨x.counts.ect0.value.val, x.counts.ect1.value.val, x.counts.ce.value.val⟩))
            (took_cons t0 ha.took) (frameWire_of _ _ (by decide) ⟨by simp; decide, ?_⟩) ?_
        · rw [ha.len_eq]
          have := varints_append (varints_append ha.head_enc ha.ranges_enc) ha.ecn_enc
          simpa [List.map_append, List.append_assoc] using this
        · exists rs
          refine ⟨rfl, ha.len_eq, ?_, ha.not_neg⟩
          rw [← hb1, ← ha.span_eq]
          exact ha.ranges_enc
    · step with resetStream_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c, t2, enc⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        exact framePost_ok _ (.resetStream x.stream.value.val x.error_code.value.val
          x.final_size.value.val) (took_cons t0 t2)
          (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
    · step with stopSending_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c, t2, enc⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        exact framePost_ok _ (.stopSending x.stream.value.val x.error_code.value.val)
          (took_cons t0 t2) (frameWire_of _ _ (by decide) ⟨by decide, enc⟩) rfl
    · step with crypto_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨a, d, hbb⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine framePost_ok _ (.crypto x.offset.value.val (octs (spanBytes r.bytes x.data.data)))
          (took_cons t0 hbb.took) (frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩) rfl
        · simpa [hbb.data_eq, hb1] using hbb.enc
        · simp [hbb.data_eq, hb1]
    · step with newToken_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨a, d, hbb⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine framePost_ok _ (.newToken (octs (spanBytes r.bytes x.token.data)))
          (took_cons t0 hbb.took) (frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩) rfl
        · simpa [hbb.data_eq, hb1] using hbb.enc
        · simp [hbb.data_eq, hb1]
    · exact read_stream_spec r r1 _ h t0

end QuicFrameFacts
