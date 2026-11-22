import ProtoHttp2Write

/-! # The frame writer against RFC 9113

`writeN`, what the translated `Frame::emitter` accepts and lays out
(`emitter_spec`), set against the spec's sender: it accepts exactly the
frames whose meaning (`meaning`, from the storage the spans name) a sender
may write (`Sendable`: the header `sendValid` allows, the fields in their
widths, `Http2.Properties.WellFormed`, and the send rules of §6), and the
octets it lays out are the spec's `Http2.encode` of that meaning. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-! ## What a sender may write -/

/-- The spans of a frame lie in the storage, and a SETTINGS list counts
its settings. -/
def SpansIn (st : List U8) (f : http2.Frame) : Prop :=
  match f.payload with
  | .Data d pad => Inside d st ∧ ∀ p, pad = some p → Inside p st
  | .Headers frag _ pad => Inside frag st ∧ ∀ p, pad = some p → Inside p st
  | .Settings l => Inside l.span st ∧ l.count.val * 6 = l.span.end.val - l.span.start.val
  | .PushPromise _ frag pad => Inside frag st ∧ ∀ p, pad = some p → Inside p st
  | .GoAway _ _ dbg => Inside dbg st
  | .Continuation frag => Inside frag st
  | .Unknown _ b => Inside b st
  | _ => True

/-- The send rules of §5.1.1, §6.1 to §6.10 that a frame shows by itself:
a frame of a stream on a stream other than 0, padding that fits and is
zero, priority fields in their widths, the settings a client may send, a
promised stream other than 0, an increment other than 0. -/
def SendRules : Http2.Frame → Prop
  | .data s _ pad _ => s ≠ 0 ∧ Http2.padSendViolations pad = []
  | .headers s _ _ pad pri _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧
      (match pri with | some p => Http2.prioritySendViolations p | none => []) = []
  | .priority s p => s ≠ 0 ∧ Http2.prioritySendViolations p = []
  | .rstStream s _ => s ≠ 0
  | .settings _ ps => ps.flatMap (Http2.settingSendViolations .client) = []
  | .pushPromise s _ pad promised _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧ promised ≠ 0
  | .ping _ _ => True
  | .goaway _ _ _ => True
  | .windowUpdate _ inc => inc ≠ 0
  | .continuation s _ _ => s ≠ 0
  | .unknown _ _ _ _ => True

/-- A frame a sender may write, as `Frame::emitter` is given it: its spans
in the storage, its flags and stream the ones the spec writes for its
meaning, a header `sendValid` allows at the largest
SETTINGS_MAX_FRAME_SIZE, fields in their widths, and the send rules. -/
def Sendable (st : List U8) (f : http2.Frame) : Prop :=
  SpansIn st f ∧ f.flags.val = (meaning st f).flagBits ∧ f.stream.val = (meaning st f).streamId ∧
    (meaning st f).header.sendValid Http2.maxMaxFrameSize = true ∧
    Http2.Properties.WellFormed (meaning st f) ∧ SendRules (meaning st f)

/-! ## Octets and numbers -/

theorem octs_u8 (n : Nat) : octs [u8 n] = [UInt8.ofNat n] := rfl

theorem oct_u8 (n : Nat) : (⟨(u8 n).bv⟩ : UInt8) = UInt8.ofNat n := rfl

theorem spanOf_eq (st : List U8) (s : fictionet_codec.parse.Span) :
    spanOf st s = octs (bytesOf s st) := rfl

theorem any_ne_iff (bs : List U8) : bs.any (fun b => b != 0#u8) = false ↔ ∀ b ∈ bs, b.val = 0 := by
  rw [List.any_eq_false]
  constructor
  · intro h b hb
    have h1 := h b hb
    by_contra hne
    apply h1
    apply bne_iff_ne.mpr
    intro e
    apply hne
    rw [e]
    rfl
  · intro h b hb hbne
    have h2 := bne_iff_ne.mp hbne
    apply h2
    apply UScalar.eq_of_val_eq
    rw [h b hb]
    rfl

theorem octs_all_zero (bs : List U8) : ((octs bs).all (· == 0)) = true ↔ ∀ b ∈ bs, b.val = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h b hb
    have h1 := h _ (List.mem_map_of_mem hb)
    have h2 := congrArg UInt8.toNat (beq_iff_eq.mp h1)
    exact h2
  · intro h x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    apply beq_iff_eq.mpr
    apply UInt8.toNat_inj.mp
    exact h b hb

theorem padSend_iff (bs : List U8) :
    Http2.padSendViolations (some (octs bs)) = [] ↔ bs.length ≤ 255 ∧ ∀ b ∈ bs, b.val = 0 := by
  unfold Http2.padSendViolations
  dsimp only
  rw [← octs_all_zero, List.length_map]
  constructor
  · intro h
    by_cases h1 : bs.length > 255
    · rw [ite_t _ _ h1] at h; cases h
    · rw [ite_f _ _ h1, List.nil_append] at h
      refine ⟨by omega, ?_⟩
      by_contra h2
      rw [ite_f _ _ h2] at h
      cases h
  · rintro ⟨h1, h2⟩
    rw [ite_f _ _ (by omega), ite_t _ _ h2]
    rfl

theorem octs_be32 (x : U32) : octs (core.num.U32.to_be_bytes x).val = Http2.beBytes x.val 4 := by
  rw [CodecMeaning.u32_to_be_bytes]
  exact wire_beBytes 4 x.val

theorem errorCode_toNat_ofNat (n : Nat) : (Http2.ErrorCode.ofNat n).toNat = n := by
  unfold Http2.ErrorCode.ofNat
  split <;> rfl

theorem errorCode_ofNat_big (n : Nat) (h : 13 < n) : Http2.ErrorCode.ofNat n = .unknown n := by
  unfold Http2.ErrorCode.ofNat
  split <;> first | rfl | omega

theorem errorCode_valid_ofNat (n : Nat) (h : n < 2 ^ 32) : (Http2.ErrorCode.ofNat n).valid = true := by
  by_cases hn : n ≤ 13
  · interval_cases n <;> rfl
  · rw [errorCode_ofNat_big n (by omega)]
    simp only [Http2.ErrorCode.valid, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! ## Flags -/

theorem flags_data (fl : Nat) (h : fl < 256) (p : Bool) :
    (fl &&& (255 - 9) = 0 ∧ bitN fl 3 = p) ↔ fl = (if p then 8 else 0) + (if bitN fl 0 then 1 else 0) := by
  interval_cases fl <;> cases p <;> decide

/-! ## The header -/

theorem hdrOk_iff (l k fl s : Nat) (hk : k < 256) (hf : fl < 256) :
    HdrOk l k fl s ↔ (s ≤ 2147483647 ∧ streamOkN k s = true ∧ lengthOkN k fl l = true ∧ l ≤ 16777215 ∧
      ¬ l < (if paddedN k fl then 1 else fixedN k fl)) ∧ fl &&& (255 - definedN k) = 0 := by
  unfold HdrOk
  rw [sendValid_eq l k fl s hk hf]
  unfold fieldsN
  constructor
  · rintro ⟨⟨w, hw⟩, hv⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hv.2⟩
    · by_contra hc; rw [ite_t _ _ (by omega)] at hw; cases hw
    · by_contra hc; rw [ite_f _ _ (by omega), ite_t _ _ (by simpa using hc)] at hw; cases hw
    · by_contra hc
      rw [ite_f _ _ (by omega), ite_f _ _ (by by_contra h'; simp at h'; exact absurd h' (by
        intro e; rw [e] at hw; simp at hw)), ite_t _ _ (by simpa using hc)] at hw
      cases hw
    · omega
    · intro hc
      rw [ite_f _ _ (by omega)] at hw
      split_ifs at hw <;> first | cases hw | contradiction
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨⟨fixedN k fl, ?_⟩, ?_⟩
    · simp [show ¬ 2147483647 < s by omega, h2, h3, show ¬ 16777215 < l by omega, h5]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨h4, h1⟩, h6⟩

/-! ## DATA -/

theorem write_data (stream : U32) (flags : U8) (d : fictionet_codec.parse.Span)
    (pad : Option fictionet_codec.parse.Span) (st : List U8) :
    match writeN ⟨stream, flags, .Data d pad⟩ st with
    | some (kind, fb, c, padb) => Sendable st ⟨stream, flags, .Data d pad⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Data d pad⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Data d pad⟩).header
    | none => ¬ Sendable st ⟨stream, flags, .Data d pad⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq]
  rcases pad with _ | sp
  · simp only [Option.isSome_none, Option.map_none, Http2.padSendViolations, Http2.padPrefix,
      Http2.padSuffix, Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndStream]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      rintro ⟨-, hf, -⟩
      have := (flags_data flags.val hfl false).mpr (by simpa using hf)
      rw [hb] at this
      exact absurd this.2 (by simp)
    · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
      have hb3 : bitN flags.val 3 = false := by simpa using hb
      simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
        List.length_map, Bool.false_eq_true, true_and, and_true]
      by_cases hin : Inside d st
      · simp only [hin, ↓reduceIte, true_and]
        have hsv := sendValid_eq (bytesOf d st).length 0 (if bitN flags.val 0 = true then 1 else 0)
          stream.val (by omega) (by split <;> omega)
        by_cases hh : HdrOk (bytesOf d st).length 0 flags.val stream.val
        · simp only [hh, ↓reduceIte]
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
          have hfe := (flags_data flags.val hfl false).mp ⟨by simpa [definedN] using h6, hb3⟩
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hfe
          refine ⟨⟨by simp, hfe, ?_, by omega, by simpa [streamOkN] using h2⟩, by simp, ?_⟩
          · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine ⟨⟨h4, h1⟩, ?_⟩
            rw [← hfe]; simpa [definedN] using h6
          · simp only [← hfe, List.length_append, List.length_map, List.length_nil, zero_add, add_zero]
        · simp only [hh, ↓reduceIte]
          rintro ⟨-, hfe, hv, hlt, hne⟩
          apply hh
          rw [hsv] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
          have hf6 := ((flags_data flags.val hfl false).mpr (by simpa using hfe)).1
          refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne], by simp [lengthOkN],
            hv.1.1, ?_⟩, by simpa [definedN] using hf6⟩
          simp [paddedN, hb3, fixedN]
      · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
  · simp only [Option.isSome_some, Option.map_some, Http2.padPrefix, Http2.padSuffix,
      Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndStream, Option.some.injEq,
      forall_eq', ↓reduceIte, spanOf_eq]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (true = bitN flags.val 3) = True := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      by_cases hip : Inside sp st
      · simp only [hip, ↓reduceIte]
        by_cases hl : 255 < (bytesOf sp st).length
        · simp only [hl, ↓reduceIte]
          intro hS
          have hps := (padSend_iff _).mp hS.2.2.2.2.2.2
          omega
        · simp only [hl, ↓reduceIte]
          by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
          · simp only [hz, ↓reduceIte]
            intro hS
            have hps := (padSend_iff _).mp hS.2.2.2.2.2.2
            have := (any_ne_iff _).mpr hps.2
            rw [hz] at this
            cases this
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            have hzs := (any_ne_iff _).mp (by simpa using hz)
            by_cases hin : Inside d st
            · simp only [hin, ↓reduceIte, true_and]
              have hL : ([u8 (bytesOf sp st).length]).length + (bytesOf d st).length +
                  (bytesOf sp st).length =
                  ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ octs (bytesOf d st) ++
                    octs (bytesOf sp st)).length := by simp; omega
              have hsv := sendValid_eq ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ octs (bytesOf d st) ++
                  octs (bytesOf sp st)).length 0 (8 + if bitN flags.val 0 = true then 1 else 0)
                stream.val (by omega) (by split <;> omega)
              by_cases hh : HdrOk ([u8 (bytesOf sp st).length].length + (bytesOf d st).length +
                  (bytesOf sp st).length) 0 flags.val stream.val
              · simp only [hh, ↓reduceIte]
                obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                have hfe := (flags_data flags.val hfl true).mp ⟨by simpa [definedN] using h6, hb⟩
                simp only [↓reduceIte] at hfe
                refine ⟨⟨hfe, ?_, ⟨by omega, by simp; omega⟩, by simpa [streamOkN] using h2,
                  (padSend_iff _).mpr ⟨by omega, hzs⟩⟩, by simp [octs_u8, oct_u8], ?_⟩
                · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                  refine ⟨⟨by rw [← hL]; exact h4, h1⟩, ?_⟩
                  rw [← hfe]; simpa [definedN] using h6
                · rw [hL, ← hfe]
              · simp only [hh, ↓reduceIte]
                rintro ⟨hfe, hv, -, hne, -⟩
                apply hh
                rw [hsv] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                have hf6 := ((flags_data flags.val hfl true).mpr (by simpa using hfe)).1
                refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
                  by simp [lengthOkN], by rw [hL]; exact hv.1.1, ?_⟩, by simpa [definedN] using hf6⟩
                simp [paddedN, hb]
            · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
      · simp only [hip, ↓reduceIte]
        intro hS
        simpa using hS.1.2
    · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
      simp only [hb', ↓reduceIte]
      rintro ⟨-, hf, -⟩
      have := (flags_data flags.val hfl true).mpr (by simpa using hf)
      exact hb this.2

end ProtoHttp2
