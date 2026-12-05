import Http2Proofs.Lemmas.Write

/-! # Sender predicates and basic frame types against RFC 9113

Defines `SpansIn`, `SendRules`, `Sendable`, `HdrOkParts`, flag/byte helpers,
and proves `write_data`, `write_cont`, `write_unknown`, `write_ping`,
`write_reset`, `write_window`, `write_priority`, and `write_goaway`. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

variable {role : http2.Role}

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

/-- The send rules of §5.1.1, §6.1 to §6.10 that a frame shows by itself. -/
def SendRules (role : http2.Role) : Http2.Frame → Prop
  | .data s _ pad _ => s ≠ 0 ∧ Http2.padSendViolations pad = []
  | .headers s _ _ pad pri _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧
      (match pri with | some p => Http2.prioritySendViolations p | none => []) = []
  | .priority s p => s ≠ 0 ∧ Http2.prioritySendViolations p = []
  | .rstStream s _ => s ≠ 0
  | .settings _ ps => ps.flatMap (Http2.settingSendViolations (roleOf role)) = []
  | .pushPromise s _ pad promised _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧ promised ≠ 0
  | .ping _ _ => True
  | .goaway _ _ _ => True
  | .windowUpdate _ inc => inc ≠ 0
  | .continuation s _ _ => s ≠ 0
  | .unknown _ _ _ _ => True

/-- A frame a `role` sender may write, as `Frame::emitter` is given it: its
spans in the storage, its flags and stream the ones the spec writes for its
meaning, a header `sendValid` allows at the largest
SETTINGS_MAX_FRAME_SIZE, fields in their widths, and the send rules. -/
structure Sendable (role : http2.Role) (st : List U8) (f : http2.Frame) : Prop where
  spansIn : SpansIn st f
  flagsEq : f.flags.val = (meaning st f).flagBits
  streamEq : f.stream.val = (meaning st f).streamId
  headerValid : (meaning st f).header.sendValid Http2.maxMaxFrameSize = true
  wellFormed : Http2.Properties.WellFormed (meaning st f)
  sendRules : SendRules role (meaning st f)

/-! ## Octets and numbers -/

theorem oct_val (b : U8) : (⟨b.bv⟩ : UInt8) = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have := u8_lt b
  show b.val = (UInt8.ofNat b.val).toNat
  simp only [UInt8.toNat_ofNat']
  omega

theorem be_wire4 (l : List U8) (h : l.length = 4) : Http2.beBytes (Wire.beNat l) 4 = octs l := by
  rw [← wire_beBytes 4 (Wire.beNat l)]
  have := Wire.beBytes_beNat l
  rw [h] at this
  rw [this]

theorem dep_bytes (d : http2.Dependency) :
    octs (http2.Dependency.bytes d) = Http2.encodePriority (depMeaning d) := by
  have hn : d.node.val.length = 4 := by simp
  have hlt := Wire.beNat_lt d.node.val
  rw [hn] at hlt
  have h : (if decide (2 ^ 31 ≤ Wire.beNat d.node.val) = true then 2 ^ 31 else 0) +
      Wire.beNat d.node.val % 2 ^ 31 = Wire.beNat d.node.val := by
    split <;> rename_i h <;> simp at h <;> omega
  rw [dep_bytes_eq]
  unfold depMeaning Http2.encodePriority
  rw [List.map_append, List.map_cons, List.map_nil]
  dsimp only
  rw [h, be_wire4 _ hn, oct_val]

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

theorem flags_cont (fl : Nat) (h : fl < 256) :
    fl &&& (255 - 4) = 0 ↔ fl = (if bitN fl 2 then 4 else 0) := by
  interval_cases fl <;> decide

theorem flags_one (fl : Nat) (h : fl < 256) :
    fl &&& (255 - 1) = 0 ↔ fl = (if bitN fl 0 then 1 else 0) := by
  interval_cases fl <;> decide

theorem flags_zero (fl : Nat) (h : fl < 256) : fl &&& (255 - 0) = 0 ↔ fl = 0 := by
  interval_cases fl <;> decide

theorem flags_push (fl : Nat) (h : fl < 256) (p : Bool) :
    (fl &&& (255 - 12) = 0 ∧ bitN fl 3 = p) ↔ fl = (if p then 8 else 0) + (if bitN fl 2 then 4 else 0) := by
  interval_cases fl <;> cases p <;> decide

theorem flags_headers (fl : Nat) (h : fl < 256) (p q : Bool) :
    (fl &&& (255 - 45) = 0 ∧ bitN fl 3 = p ∧ bitN fl 5 = q) ↔
      fl = (if q then 32 else 0) + (if p then 8 else 0) + (if bitN fl 2 then 4 else 0) +
        (if bitN fl 0 then 1 else 0) := by
  interval_cases fl <;> cases p <;> cases q <;> decide

/-! ## The header -/

/-- Decomposed conditions equivalent to `HdrOk l k fl s`. -/
structure HdrOkParts (l k fl s : Nat) : Prop where
  streamLe : s ≤ 2147483647
  streamOk : streamOkN k s = true
  lengthOk : lengthOkN k fl l = true
  lenLe : l ≤ 16777215
  minLen : ¬ l < (if paddedN k fl then 1 else fixedN k fl)
  flagsMask : fl &&& (255 - definedN k) = 0

theorem hdrOk_iff (l k fl s : Nat) (hk : k < 256) (hf : fl < 256) :
    HdrOk l k fl s ↔ HdrOkParts l k fl s := by
  unfold HdrOk
  rw [sendValid_eq l k fl s hk hf]
  unfold fieldsN hdrEmitOk
  constructor
  · rintro ⟨⟨w, hw⟩, hv⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    refine { streamLe := ?_, streamOk := ?_, lengthOk := ?_, lenLe := ?_, minLen := ?_, flagsMask := hv.2 }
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
  · intro hp
    refine ⟨⟨fixedN k fl, ?_⟩, ?_⟩
    · simp [show ¬ 2147483647 < s by have := hp.streamLe; omega, hp.streamOk, hp.lengthOk,
        show ¬ 16777215 < l by have := hp.lenLe; omega, hp.minLen]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨hp.lenLe, hp.streamLe⟩, hp.flagsMask⟩

/-! ## DATA -/

theorem write_data (stream : U32) (flags : U8) (d : fictionet_codec.parse.Span)
    (pad : Option fictionet_codec.parse.Span) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.Data d pad)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Data d pad)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Data d pad))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Data d pad))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Data d pad)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  simp only [writeN, padN, payN, contentN, padSpanOf]
  rcases pad with _ | sp
  · simp only [Option.isSome_none]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      intro hS
      have hf := hS.flagsEq
      simp only [meaning, Http2.Frame.flagBits, Option.map_none, Http2.flagIf, Http2.flagPadded,
        Http2.flagEndStream] at hf
      have := (flags_data flags.val hfl false).mpr (by simpa using hf)
      rw [hb] at this
      exact absurd this.2 (by simp)
    · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
      have hb3 : bitN flags.val 3 = false := by simpa using hb
      simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
      by_cases hin : Inside d st
      · simp only [hin, ↓reduceIte]
        have hsv := sendValid_eq (bytesOf d st).length 0 (if bitN flags.val 0 = true then 1 else 0)
          stream.val (by omega) (by split <;> omega)
        by_cases hh : HdrOk (bytesOf d st).length 0 flags.val stream.val
        · simp only [hh, ↓reduceIte]
          have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
          have hfe := (flags_data flags.val hfl false).mp ⟨by simpa [definedN] using hp.flagsMask, hb3⟩
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hfe
          refine ⟨{ spansIn := by simp [SpansIn, hin],
                    flagsEq := by
                      simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPadded,
                        Http2.flagEndStream, Option.map_none, Option.isSome_none,
                        Bool.false_eq_true, ↓reduceIte, zero_add]
                      exact hfe,
                    streamEq := rfl,
                    headerValid := by
                      simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                        Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                        Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagEndStream,
                        Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add,
                        List.nil_append, List.append_nil, spanOf_eq, List.length_map]
                      change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                      rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                      exact ⟨⟨hp.lenLe, hp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                    wellFormed := by simp [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk]; have := hp.streamLe; omega,
                    sendRules := by simp [meaning, SendRules, Http2.padSendViolations]; have := hp.streamOk; simpa [streamOkN] using this },
            by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, spanOf_eq],
            by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagEndStream, spanOf_eq, ← hfe]⟩
        · simp only [hh, ↓reduceIte]
          intro hS
          apply hh
          have hfe := hS.flagsEq
          have hv := hS.headerValid
          have hwf := hS.wellFormed
          have hsr := hS.sendRules
          simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
            Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
            Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagEndStream,
            Http2.Properties.WellFormed, SendRules, Option.map_none, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, zero_add, List.nil_append, List.append_nil,
            spanOf_eq, List.length_map] at hfe hv hwf hsr
          change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
          rw [hsv] at hv
          simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
          have hf6 := ((flags_data flags.val hfl false).mpr (by simpa using hfe)).1
          refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
            { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
              lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
              minLen := by simp [paddedN, hb3, fixedN], flagsMask := by simpa [definedN] using hf6 }
      · simp only [hin, ↓reduceIte]
        intro hS
        exact hin hS.spansIn.1
  · simp only [Option.isSome_some]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (true = bitN flags.val 3) = True := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      by_cases hip : Inside sp st
      · simp only [hip, ↓reduceIte]
        by_cases hl : 255 < (bytesOf sp st).length
        · simp only [hl, ↓reduceIte]
          intro hS
          have hsr := hS.sendRules
          simp only [meaning, SendRules, Option.map_some, spanOf_eq] at hsr
          have hps := (padSend_iff _).mp hsr.2
          omega
        · simp only [hl, ↓reduceIte]
          by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
          · simp only [hz, ↓reduceIte]
            intro hS
            have hsr := hS.sendRules
            simp only [meaning, SendRules, Option.map_some, spanOf_eq] at hsr
            have hps := (padSend_iff _).mp hsr.2
            have := (any_ne_iff _).mpr hps.2
            rw [hz] at this
            cases this
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            have hzs := (any_ne_iff _).mp (by simpa using hz)
            by_cases hin : Inside d st
            · simp only [hin, ↓reduceIte]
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
                have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                have hfe := (flags_data flags.val hfl true).mp ⟨by simpa [definedN] using hp.flagsMask, hb⟩
                simp only [↓reduceIte] at hfe
                refine ⟨{ spansIn := by simp [SpansIn, hin, hip],
                          flagsEq := by
                            simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPadded,
                              Http2.flagEndStream, Option.map_some, Option.isSome_some, ↓reduceIte]
                            exact hfe,
                          streamEq := rfl,
                          headerValid := by
                            simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                              Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                              Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndStream,
                              Option.map_some, Option.isSome_some, ↓reduceIte, spanOf_eq]
                            change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                            rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                            exact ⟨⟨by rw [← hL]; exact hp.lenLe, hp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                          wellFormed := by
                            simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_some, spanOf_eq]
                            exact ⟨by have := hp.streamLe; omega, by simp; omega⟩,
                          sendRules := by
                            simp only [meaning, SendRules, Option.map_some, spanOf_eq]
                            exact ⟨by have := hp.streamOk; simpa [streamOkN] using this, (padSend_iff _).mpr ⟨by omega, hzs⟩⟩ },
                  by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, spanOf_eq, octs_u8, oct_u8],
                  by simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                      Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                      Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndStream,
                      Option.map_some, Option.isSome_some, ↓reduceIte, spanOf_eq, mkFrameHeader, hL, ← hfe]⟩
              · simp only [hh, ↓reduceIte]
                intro hS
                apply hh
                have hfe := hS.flagsEq
                have hv := hS.headerValid
                have hwf := hS.wellFormed
                have hsr := hS.sendRules
                simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
                  Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
                  Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndStream,
                  Http2.Properties.WellFormed, SendRules, Option.map_some, Option.isSome_some,
                  ↓reduceIte, spanOf_eq] at hfe hv hwf hsr
                change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
                rw [hsv] at hv
                simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                have hf6 := ((flags_data flags.val hfl true).mpr (by simpa using hfe)).1
                refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
                  { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                    lengthOk := by simp [lengthOkN], lenLe := by rw [hL]; exact hv.1.1,
                    minLen := by simp [paddedN, hb], flagsMask := by simpa [definedN] using hf6 }
            · simp only [hin, ↓reduceIte]
              intro hS
              exact hin hS.spansIn.1
      · simp only [hip, ↓reduceIte]
        intro hS
        exact hip (hS.spansIn.2 sp rfl)
    · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
      simp only [hb', ↓reduceIte]
      intro hS
      have hf := hS.flagsEq
      simp only [meaning, Http2.Frame.flagBits, Option.map_some, Http2.flagIf, Http2.flagPadded,
        Http2.flagEndStream] at hf
      have := (flags_data flags.val hfl true).mpr (by simpa using hf)
      exact hb this.2

/-! ## CONTINUATION -/

theorem write_cont (stream : U32) (flags : U8) (frag : fictionet_codec.parse.Span) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.Continuation frag)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Continuation frag)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Continuation frag))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Continuation frag))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Continuation frag)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil]
  by_cases hin : Inside frag st
  · simp only [hin, ↓reduceIte]
    have hsv := sendValid_eq (bytesOf frag st).length 9 (if bitN flags.val 2 = true then 4 else 0)
      stream.val (by omega) (by split <;> omega)
    by_cases hh : HdrOk (bytesOf frag st).length 9 flags.val stream.val
    · simp only [hh, ↓reduceIte]
      have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
      have hfe := (flags_cont flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
      refine ⟨{ spansIn := hin,
                flagsEq := by
                  simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagEndHeaders]
                  exact hfe,
                streamEq := rfl,
                headerValid := by
                  simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                    Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                    Http2.flagIf, Http2.flagEndHeaders, spanOf_eq, List.length_map]
                  change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                  rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                  exact ⟨⟨hp.lenLe, hp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                wellFormed := by simp [meaning, Http2.Properties.WellFormed]; have := hp.streamLe; omega,
                sendRules := by simp [meaning, SendRules]; have := hp.streamOk; simpa [streamOkN] using this },
        by simp [meaning, Http2.Frame.payload, spanOf_eq],
        by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
            Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
            Http2.flagIf, Http2.flagEndHeaders, spanOf_eq, ← hfe]⟩
    · simp only [hh, ↓reduceIte]
      intro hS
      apply hh
      have hfe := hS.flagsEq
      have hv := hS.headerValid
      have hwf := hS.wellFormed
      have hsr := hS.sendRules
      simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
        Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
        Http2.flagIf, Http2.flagEndHeaders, Http2.Properties.WellFormed, SendRules,
        spanOf_eq, List.length_map] at hfe hv hwf hsr
      change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
      rw [hsv] at hv
      simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      have hf6 := (flags_cont flags.val hfl).mpr hfe
      refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
        { streamLe := by omega, streamOk := by simp [streamOkN, hsr],
          lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
          minLen := by simp [paddedN, fixedN], flagsMask := by simpa [definedN] using hf6 }
  · simp only [hin, ↓reduceIte]
    intro hS
    exact hin hS.spansIn

/-! ## Frames of an unknown type -/

theorem definedN_big {k : Nat} (h : 10 ≤ k) : definedN k = 255 := by
  unfold definedN; split_ifs <;> omega

theorem write_unknown (stream : U32) (flags : U8) (k : U8) (b : fictionet_codec.parse.Span) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.Unknown k b)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Unknown k b)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Unknown k b))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Unknown k b))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Unknown k b)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hk := u8_lt k
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil]
  by_cases h9 : k.val ≤ 9
  · simp only [h9, ↓reduceIte]
    intro hS
    have hwf := hS.wellFormed
    simp only [meaning, Http2.Properties.WellFormed] at hwf
    omega
  · simp only [h9, ↓reduceIte]
    by_cases hin : Inside b st
    · simp only [hin, ↓reduceIte, List.length_nil, zero_add, add_zero]
      have hsv := sendValid_eq (bytesOf b st).length k.val flags.val stream.val hk hfl
      by_cases hh : HdrOk (bytesOf b st).length k.val flags.val stream.val
      · simp only [hh, ↓reduceIte]
        have hp := (hdrOk_iff _ _ _ _ hk hfl).mp hh
        refine ⟨{ spansIn := hin, flagsEq := rfl, streamEq := rfl,
                  headerValid := by
                    simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                      Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                      spanOf_eq, List.length_map]
                    change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                    rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                    exact ⟨⟨hp.lenLe, hp.streamLe⟩, hp.flagsMask⟩,
                  wellFormed := by
                    simp only [meaning, Http2.Properties.WellFormed]
                    exact ⟨by omega, hk, hfl, by have := hp.streamLe; omega⟩,
                  sendRules := trivial },
          by simp [meaning, Http2.Frame.payload, spanOf_eq],
          by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
              Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId, spanOf_eq]⟩
      · simp only [hh, ↓reduceIte]
        intro hS
        apply hh
        have hv := hS.headerValid
        have hwf := hS.wellFormed
        simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
          Http2.Properties.WellFormed, spanOf_eq, List.length_map] at hv hwf
        change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
        rw [hsv] at hv
        simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        refine (hdrOk_iff _ _ _ _ hk hfl).mpr
          { streamLe := by omega,
            streamOk := by simp only [streamOkN]; split_ifs <;> first | rfl | omega,
            lengthOk := by simp only [lengthOkN]; split_ifs <;> first | rfl | omega,
            lenLe := hv.1.1,
            minLen := by
              have hp : paddedN k.val flags.val = false := by
                unfold paddedN; simp only [decide_eq_false_iff_not, not_and]; intro h; omega
              have hf0 : fixedN k.val flags.val = 0 := by
                unfold fixedN; split_ifs <;> omega
              rw [hp, hf0]; simp,
            flagsMask := hv.2 }
    · simp only [hin, ↓reduceIte]
      intro hS
      exact hin hS.spansIn

/-! ## PING -/

theorem write_ping (stream : U32) (flags : U8) (a : Std.Array U8 8#usize) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.Ping a)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Ping a)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Ping a))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Ping a))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Ping a)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have ha : a.val.length = 8 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil, ha]
  have hsv := sendValid_eq 8 6 (if bitN flags.val 0 = true then 1 else 0) 0 (by omega) (by split <;> omega)
  by_cases hh : HdrOk 8 6 flags.val stream.val
  · simp only [hh, ↓reduceIte]
    have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
    have hfe := (flags_one flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
    have hs0 : stream.val = 0 := by have := hp.streamOk; simpa [streamOkN] using this
    refine ⟨{ spansIn := trivial,
              flagsEq := by
                simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagAck]
                exact hfe,
              streamEq := hs0,
              headerValid := by
                simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                  Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                  Http2.flagIf, Http2.flagAck, List.length_map, ha]
                change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                exact ⟨⟨by omega, by omega⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
              wellFormed := by simp [meaning, Http2.Properties.WellFormed, ha],
              sendRules := trivial },
      by simp [meaning, Http2.Frame.payload],
      by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
          Http2.flagIf, Http2.flagAck, ha, ← hfe, hs0]⟩
  · simp only [hh, ↓reduceIte]
    intro hS
    apply hh
    have hfe := hS.flagsEq
    have hs0 := hS.streamEq
    simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.flagIf, Http2.flagAck] at hfe hs0
    have hf6 := (flags_one flags.val hfl).mpr hfe
    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
      { streamLe := by omega, streamOk := by simp [streamOkN, hs0],
        lengthOk := by simp [lengthOkN], lenLe := by omega,
        minLen := by simp [paddedN, fixedN], flagsMask := by simpa [definedN] using hf6 }

/-! ## RST_STREAM -/

theorem write_reset (stream : U32) (flags : U8) (code : U32) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.Reset code)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Reset code)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Reset code))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Reset code))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Reset code)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hc := u32_lt code
  have h4 : (core.num.U32.to_be_bytes code).val.length = 4 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil, h4]
  have hsv := sendValid_eq 4 3 0 stream.val (by omega) (by omega)
  by_cases hh : HdrOk 4 3 flags.val stream.val
  · simp only [hh, ↓reduceIte]
    have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
    have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
    refine ⟨{ spansIn := trivial,
              flagsEq := by simp [meaning, Http2.Frame.flagBits, hfe],
              streamEq := rfl,
              headerValid := by
                simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                  Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                  errorCode_toNat_ofNat, Http2.Properties.length_beBytes]
                change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                exact ⟨⟨by omega, hp.streamLe⟩, by decide⟩,
              wellFormed := by
                simp only [meaning, Http2.Properties.WellFormed, errorCode_valid_ofNat _ hc, and_true]
                have := hp.streamLe; omega,
              sendRules := by simp [meaning, SendRules]; have := hp.streamOk; simpa [streamOkN] using this },
      by simp [meaning, Http2.Frame.payload, errorCode_toNat_ofNat, octs_be32],
      by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
          errorCode_toNat_ofNat, Http2.Properties.length_beBytes, hfe, h4]⟩
  · simp only [hh, ↓reduceIte]
    intro hS
    apply hh
    have hfe := hS.flagsEq
    have hwf := hS.wellFormed
    have hsr := hS.sendRules
    simp only [meaning, Http2.Frame.flagBits, Http2.Properties.WellFormed, SendRules] at hfe hwf hsr
    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
      { streamLe := by omega, streamOk := by simp [streamOkN, hsr],
        lengthOk := by simp [lengthOkN], lenLe := by omega,
        minLen := by simp [paddedN, fixedN], flagsMask := by rw [hfe]; decide }

/-! ## WINDOW_UPDATE -/

theorem write_window (stream : U32) (flags : U8) (n : U32) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.WindowUpdate n)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.WindowUpdate n)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.WindowUpdate n))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.WindowUpdate n))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.WindowUpdate n)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hn := u32_lt n
  have h4 : (core.num.U32.to_be_bytes n).val.length = 4 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil]
  by_cases h0 : n.val = 0 ∨ 2147483647 < n.val
  · simp only [h0, ↓reduceIte]
    intro hS
    have hwf := hS.wellFormed
    have hsr := hS.sendRules
    simp only [meaning, Http2.Properties.WellFormed, SendRules] at hwf hsr
    omega
  · simp only [eq_false h0, ↓reduceIte, h4, List.length_nil, add_zero]
    have hsv := sendValid_eq 4 8 0 stream.val (by omega) (by omega)
    by_cases hh : HdrOk 4 8 flags.val stream.val
    · simp only [hh, ↓reduceIte]
      have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
      have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
      refine ⟨{ spansIn := trivial,
                flagsEq := by simp [meaning, Http2.Frame.flagBits, hfe],
                streamEq := rfl,
                headerValid := by
                  simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                    Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                    Http2.Properties.length_beBytes]
                  change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                  rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                  exact ⟨⟨by omega, hp.streamLe⟩, by decide⟩,
                wellFormed := by
                  simp only [meaning, Http2.Properties.WellFormed]
                  exact ⟨by have := hp.streamLe; omega, by omega⟩,
                sendRules := by simp [meaning, SendRules]; omega },
        by simp [meaning, Http2.Frame.payload, octs_be32],
        by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
            Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
            Http2.Properties.length_beBytes, hfe, h4]⟩
    · simp only [hh, ↓reduceIte]
      intro hS
      apply hh
      have hfe := hS.flagsEq
      have hwf := hS.wellFormed
      simp only [meaning, Http2.Frame.flagBits, Http2.Properties.WellFormed] at hfe hwf
      refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
        { streamLe := by omega, streamOk := by simp [streamOkN],
          lengthOk := by simp [lengthOkN], lenLe := by omega,
          minLen := by simp [paddedN, fixedN], flagsMask := by rw [hfe]; decide }

/-! ## PRIORITY -/

theorem dep_rules (d : http2.Dependency) : Http2.prioritySendViolations (depMeaning d) = [] := by
  have hw := u8_lt d.weight
  unfold Http2.prioritySendViolations
  have a : ¬ (depMeaning d).dependency > Http2.maxStreamId := by
    simp only [depMeaning, Http2.maxStreamId]; omega
  have b : ¬ (depMeaning d).weight > 255 := by simp only [depMeaning]; omega
  rw [ite_f _ _ a, ite_f _ _ b]; rfl

theorem dep_ok (d : http2.Dependency) : Http2.Properties.PriOk (depMeaning d) := by
  have hw := u8_lt d.weight
  exact ⟨by simp only [depMeaning]; omega, by simpa [depMeaning]⟩

theorem write_priority (stream : U32) (flags : U8) (d : http2.Dependency) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.Priority d)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Priority d)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Priority d))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Priority d))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Priority d)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have h5 : (http2.Dependency.bytes d).length = 5 := by simp
  have hp5 : (Http2.encodePriority (depMeaning d)).length = 5 := by simp [Http2.encodePriority]
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil, h5]
  have hsv := sendValid_eq 5 2 0 stream.val (by omega) (by omega)
  by_cases hh : HdrOk 5 2 flags.val stream.val
  · simp only [hh, ↓reduceIte]
    have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
    have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
    refine ⟨{ spansIn := trivial,
              flagsEq := by simp [meaning, Http2.Frame.flagBits, hfe],
              streamEq := rfl,
              headerValid := by
                simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                  Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId, hp5]
                change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                exact ⟨⟨by omega, hp.streamLe⟩, by decide⟩,
              wellFormed := by
                simp only [meaning, Http2.Properties.WellFormed, dep_ok d, and_true]
                have := hp.streamLe; omega,
              sendRules := by
                simp only [meaning, SendRules, dep_rules d, and_true]
                have := hp.streamOk; simpa [streamOkN] using this },
      by simp [meaning, Http2.Frame.payload, dep_bytes],
      by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId, hfe, h5, hp5]⟩
  · simp only [hh, ↓reduceIte]
    intro hS
    apply hh
    have hfe := hS.flagsEq
    have hwf := hS.wellFormed
    have hsr := hS.sendRules
    simp only [meaning, Http2.Frame.flagBits, Http2.Properties.WellFormed, SendRules] at hfe hwf hsr
    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
      { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
        lengthOk := by simp [lengthOkN], lenLe := by omega,
        minLen := by simp [paddedN, fixedN], flagsMask := by rw [hfe]; decide }

/-! ## GOAWAY -/

theorem write_goaway (stream : U32) (flags : U8) (last code : U32) (dbg : fictionet_codec.parse.Span)
    (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.GoAway last code dbg)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.GoAway last code dbg)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.GoAway last code dbg))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.GoAway last code dbg))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.GoAway last code dbg)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hl := u32_lt last
  have hc := u32_lt code
  have h4 : ∀ x : U32, (core.num.U32.to_be_bytes x).val.length = 4 := by intro x; simp
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil]
  by_cases h0 : 2147483647 < last.val
  · simp only [h0, ↓reduceIte]
    intro hS
    have hwf := hS.wellFormed
    simp only [meaning, Http2.Properties.WellFormed] at hwf
    omega
  · simp only [h0, ↓reduceIte]
    by_cases hin : Inside dbg st
    · simp only [hin, ↓reduceIte, List.length_append, h4]
      have hsv := sendValid_eq (4 + 4 + (bytesOf dbg st).length) 7 0 0 (by omega) (by omega)
      by_cases hh : HdrOk (4 + 4 + (bytesOf dbg st).length) 7 flags.val stream.val
      · simp only [hh, ↓reduceIte]
        have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
        have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
        have hs0 : stream.val = 0 := by have := hp.streamOk; simpa [streamOkN] using this
        refine ⟨{ spansIn := hin,
                  flagsEq := by simp [meaning, Http2.Frame.flagBits, hfe],
                  streamEq := hs0,
                  headerValid := by
                    simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                      Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                      errorCode_toNat_ofNat, Http2.Properties.length_beBytes, List.length_append,
                      spanOf_eq, List.length_map]
                    change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                    rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                    exact ⟨⟨hp.lenLe, by omega⟩, by decide⟩,
                  wellFormed := by
                    simp only [meaning, Http2.Properties.WellFormed, errorCode_valid_ofNat _ hc, and_true]
                    omega,
                  sendRules := trivial },
          by simp [meaning, Http2.Frame.payload, errorCode_toNat_ofNat, octs_be32, spanOf_eq],
          by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
              Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
              errorCode_toNat_ofNat, Http2.Properties.length_beBytes, List.length_append,
              spanOf_eq, hfe, hs0, h4]; omega⟩
      · simp only [hh, ↓reduceIte]
        intro hS
        apply hh
        have hfe := hS.flagsEq
        have hs0 := hS.streamEq
        have hv := hS.headerValid
        simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
          Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
          errorCode_toNat_ofNat, Http2.Properties.length_beBytes, List.length_append,
          spanOf_eq, List.length_map] at hfe hs0 hv
        change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
        rw [hsv] at hv
        simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
          { streamLe := by omega, streamOk := by simp [streamOkN, hs0],
            lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
            minLen := by simp [paddedN, fixedN], flagsMask := by rw [hfe]; decide }
    · simp only [hin, ↓reduceIte]
      intro hS
      exact hin hS.spansIn

end ProtoHttp2
