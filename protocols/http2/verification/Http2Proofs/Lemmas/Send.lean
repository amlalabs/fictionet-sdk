import Http2Proofs.Lemmas.Write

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

/-- The send rules of §5.1.1, §6.1 to §6.10 that a frame shows by itself:
a frame of a stream on a stream other than 0, padding that fits and is
zero, priority fields in their widths, the settings a `role` endpoint may
send, a promised stream other than 0, an increment other than 0. -/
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
def Sendable (role : http2.Role) (st : List U8) (f : http2.Frame) : Prop :=
  SpansIn st f ∧ f.flags.val = (meaning st f).flagBits ∧ f.stream.val = (meaning st f).streamId ∧
    (meaning st f).header.sendValid Http2.maxMaxFrameSize = true ∧
    Http2.Properties.WellFormed (meaning st f) ∧ SendRules role (meaning st f)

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
  unfold http2.Dependency.bytes depMeaning Http2.encodePriority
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
    match writeN role ⟨stream, flags, .Data d pad⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Data d pad⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Data d pad⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Data d pad⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Data d pad⟩ := by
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

/-! ## CONTINUATION -/

theorem write_cont (stream : U32) (flags : U8) (frag : fictionet_codec.parse.Span) (st : List U8) :
    match writeN role ⟨stream, flags, .Continuation frag⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Continuation frag⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Continuation frag⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Continuation frag⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Continuation frag⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq, Http2.flagIf,
    Http2.flagEndHeaders, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true]
  by_cases hin : Inside frag st
  · simp only [hin, ↓reduceIte, true_and]
    have hsv := sendValid_eq (bytesOf frag st).length 9 (if bitN flags.val 2 = true then 4 else 0)
      stream.val (by omega) (by split <;> omega)
    by_cases hh : HdrOk (bytesOf frag st).length 9 flags.val stream.val
    · simp only [hh, ↓reduceIte]
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
      have hfe := (flags_cont flags.val hfl).mp (by simpa [definedN] using h6)
      refine ⟨⟨hfe, ?_, by omega, by simpa [streamOkN] using h2⟩, by simp, ?_⟩
      · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨h4, h1⟩, ?_⟩
        rw [← hfe]; simpa [definedN] using h6
      · simp only [← hfe, List.length_nil, zero_add, add_zero]
    · simp only [hh, ↓reduceIte]
      rintro ⟨hfe, hv, hlt, hne⟩
      apply hh
      rw [hsv] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      have hf6 := (flags_cont flags.val hfl).mpr hfe
      refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne], by simp [lengthOkN],
        hv.1.1, ?_⟩, by simpa [definedN] using hf6⟩
      simp [paddedN, fixedN]
  · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]

/-! ## Frames of an unknown type -/

theorem definedN_big {k : Nat} (h : 10 ≤ k) : definedN k = 255 := by
  unfold definedN; split_ifs <;> omega

theorem write_unknown (stream : U32) (flags : U8) (k : U8) (b : fictionet_codec.parse.Span) (st : List U8) :
    match writeN role ⟨stream, flags, .Unknown k b⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Unknown k b⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Unknown k b⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Unknown k b⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Unknown k b⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hk := u8_lt k
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true]
  by_cases h9 : k.val ≤ 9
  · simp only [h9, ↓reduceIte]
    intro hS
    omega
  · simp only [h9, ↓reduceIte]
    by_cases hin : Inside b st
    · simp only [hin, ↓reduceIte, true_and, List.length_nil, zero_add, add_zero]
      have hsv := sendValid_eq (bytesOf b st).length k.val flags.val stream.val hk hfl
      by_cases hh : HdrOk (bytesOf b st).length k.val flags.val stream.val
      · simp only [hh, ↓reduceIte]
        obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := (hdrOk_iff _ _ _ _ hk hfl).mp hh
        refine ⟨⟨?_, by omega, hk, hfl, by omega⟩, by simp, by simp⟩
        rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨h4, h1⟩, h6⟩
      · simp only [hh, ↓reduceIte]
        rintro ⟨hv, -, -, -, hlt⟩
        apply hh
        rw [hsv] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        refine (hdrOk_iff _ _ _ _ hk hfl).mpr ⟨⟨by omega, ?_, ?_, hv.1.1, ?_⟩, hv.2⟩
        · simp only [streamOkN]; split_ifs <;> first | rfl | omega
        · simp only [lengthOkN]; split_ifs <;> first | rfl | omega
        · have hp : paddedN k.val flags.val = false := by
            unfold paddedN; simp only [decide_eq_false_iff_not, not_and]; intro h; omega
          have hf0 : fixedN k.val flags.val = 0 := by
            unfold fixedN; split_ifs <;> omega
          rw [hp, hf0]; simp
    · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]

/-! ## PING -/

theorem write_ping (stream : U32) (flags : U8) (a : Std.Array U8 8#usize) (st : List U8) :
    match writeN role ⟨stream, flags, .Ping a⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Ping a⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Ping a⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Ping a⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Ping a⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have ha : a.val.length = 8 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, Http2.flagIf, Http2.flagAck,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true, ha]
  have hsv := sendValid_eq 8 6 (if bitN flags.val 0 = true then 1 else 0) 0 (by omega) (by split <;> omega)
  by_cases hh : HdrOk 8 6 flags.val stream.val
  · simp only [hh, ↓reduceIte]
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
    have hfe := (flags_one flags.val hfl).mp (by simpa [definedN] using h6)
    have hs0 : stream.val = 0 := by simpa [streamOkN] using h2
    refine ⟨⟨hfe, hs0, ?_⟩, by simp, ?_⟩
    · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← hfe]; simpa [definedN] using h6
    · simp only [← hfe, hs0, ha, List.length_nil, add_zero]
  · simp only [hh, ↓reduceIte]
    rintro ⟨hfe, hs0, hv⟩
    apply hh
    rw [hsv] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have hf6 := (flags_one flags.val hfl).mpr hfe
    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hs0], by simp [lengthOkN],
      by omega, by simp [paddedN, fixedN]⟩, by simpa [definedN] using hf6⟩

/-! ## RST_STREAM -/

theorem write_reset (stream : U32) (flags : U8) (code : U32) (st : List U8) :
    match writeN role ⟨stream, flags, .Reset code⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Reset code⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Reset code⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Reset code⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Reset code⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hc := u32_lt code
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true, errorCode_toNat_ofNat, errorCode_valid_ofNat _ hc,
    Array.length, List.length_append, Http2.Properties.length_beBytes]
  have h4 : (core.num.U32.to_be_bytes code).val.length = 4 := by simp
  simp only [h4, List.length_nil, add_zero]
  have hsv := sendValid_eq 4 3 0 stream.val (by omega) (by omega)
  by_cases hh : HdrOk 4 3 flags.val stream.val
  · simp only [hh, ↓reduceIte]
    obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
    have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using h6)
    refine ⟨⟨hfe, ?_, by omega, by simpa [streamOkN] using h2⟩, by simp [octs_be32], ?_⟩
    · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by omega, h1⟩, by decide⟩
    · simp only [hfe, h4, List.length_nil, add_zero]
  · simp only [hh, ↓reduceIte]
    rintro ⟨hfe, hv, hlt, hne⟩
    apply hh
    rw [hsv] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne], by simp [lengthOkN],
      by omega, by simp [paddedN, fixedN]⟩, by rw [hfe]; decide⟩

/-! ## WINDOW_UPDATE -/

theorem write_window (stream : U32) (flags : U8) (n : U32) (st : List U8) :
    match writeN role ⟨stream, flags, .WindowUpdate n⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .WindowUpdate n⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .WindowUpdate n⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .WindowUpdate n⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .WindowUpdate n⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hn := u32_lt n
  have h4 : (core.num.U32.to_be_bytes n).val.length = 4 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true, Http2.Properties.length_beBytes, h4]
  by_cases h0 : n.val = 0 ∨ 2147483647 < n.val
  · simp only [h0, ↓reduceIte]
    rintro ⟨-, -, ⟨-, hlt⟩, hne⟩
    omega
  · simp only [eq_false h0, ↓reduceIte, h4, List.length_nil, add_zero]
    have hsv := sendValid_eq 4 8 0 stream.val (by omega) (by omega)
    by_cases hh : HdrOk 4 8 flags.val stream.val
    · simp only [hh, ↓reduceIte]
      obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
      have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using h6)
      refine ⟨⟨hfe, ?_, ⟨by omega, by omega⟩, by omega⟩, by simp [octs_be32], ?_⟩
      · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨by omega, h1⟩, by decide⟩
      · simp only [hfe, h4, List.length_nil, add_zero]
    · simp only [hh, ↓reduceIte]
      rintro ⟨hfe, hv, ⟨hlt, -⟩, -⟩
      apply hh
      rw [hsv] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN], by simp [lengthOkN],
        by omega, by simp [paddedN, fixedN]⟩, by rw [hfe]; decide⟩

/-! ## PRIORITY -/

theorem write_priority (stream : U32) (flags : U8) (d : http2.Dependency) (st : List U8) :
    match writeN role ⟨stream, flags, .Priority d⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Priority d⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Priority d⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Priority d⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Priority d⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hw := u8_lt d.weight
  have h5 : (http2.Dependency.bytes d).length = 5 := by simp
  have hp5 : (Http2.encodePriority (depMeaning d)).length = 5 := by simp [Http2.encodePriority]
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true, h5, hp5]
  have hpri : Http2.prioritySendViolations (depMeaning d) = [] := by
    unfold Http2.prioritySendViolations
    have a : ¬ (depMeaning d).dependency > Http2.maxStreamId := by
      simp only [depMeaning, Http2.maxStreamId]; omega
    have b : ¬ (depMeaning d).weight > 255 := by simp only [depMeaning]; omega
    rw [ite_f _ _ a, ite_f _ _ b]; rfl
  have hpo : Http2.Properties.PriOk (depMeaning d) := ⟨by simp only [depMeaning]; omega, by simpa [depMeaning]⟩
  simp only [hpri, hpo, and_true, true_and]
  have hsv := sendValid_eq 5 2 0 stream.val (by omega) (by omega)
  by_cases hh : HdrOk 5 2 flags.val stream.val
  · simp only [hh, ↓reduceIte]
    obtain ⟨⟨h1, h2, h3, h7, h8⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
    have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using h6)
    refine ⟨⟨hfe, ?_, by omega, by simpa [streamOkN] using h2⟩, by simp [dep_bytes], ?_⟩
    · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by omega, h1⟩, by decide⟩
    · simp only [hfe, h5, List.length_nil, add_zero]
  · simp only [hh, ↓reduceIte]
    rintro ⟨hfe, hv, hlt, hne⟩
    apply hh
    rw [hsv] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne], by simp [lengthOkN],
      by omega, by simp [paddedN, fixedN]⟩, by rw [hfe]; decide⟩

/-! ## GOAWAY -/

theorem write_goaway (stream : U32) (flags : U8) (last code : U32) (dbg : fictionet_codec.parse.Span)
    (st : List U8) :
    match writeN role ⟨stream, flags, .GoAway last code dbg⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .GoAway last code dbg⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .GoAway last code dbg⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .GoAway last code dbg⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .GoAway last code dbg⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hl := u32_lt last
  have hc := u32_lt code
  have h4 : ∀ x : U32, (core.num.U32.to_be_bytes x).val.length = 4 := by intro x; simp
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true, Http2.Properties.length_beBytes, h4, List.length_append,
    errorCode_toNat_ofNat, errorCode_valid_ofNat _ hc]
  by_cases h0 : 2147483647 < last.val
  · simp only [h0, ↓reduceIte]
    intro hS
    have := hS.2.2.2.1
    omega
  · simp only [h0, ↓reduceIte]
    by_cases hin : Inside dbg st
    · simp only [hin, ↓reduceIte, true_and, List.length_append, h4]
      have hsv := sendValid_eq (4 + 4 + (bytesOf dbg st).length) 7 0 0 (by omega) (by omega)
      by_cases hh : HdrOk (4 + 4 + (bytesOf dbg st).length) 7 flags.val stream.val
      · simp only [hh, ↓reduceIte]
        obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
        have hfe := (flags_zero flags.val hfl).mp (by simpa [definedN] using h6)
        have hs0 : stream.val = 0 := by simpa [streamOkN] using h2
        refine ⟨⟨hfe, hs0, ?_, by omega⟩, by simp [octs_be32], ?_⟩
        · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨h5, by omega⟩, by decide⟩
        · simp only [hfe, hs0, List.length_append, h4, List.length_nil, add_zero]
      · simp only [hh, ↓reduceIte]
        rintro ⟨hfe, hs0, hv, hlt⟩
        apply hh
        rw [hsv] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hs0],
          by simp [lengthOkN], hv.1.1, by simp [paddedN, fixedN]⟩, by rw [hfe]; decide⟩
    · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]

/-! ## SETTINGS -/

theorem value_send_iff (p : Http2.Setting) (hi : p.id < 2 ^ 16) (hv : p.value < 2 ^ 32) :
    Http2.settingValueViolations .server p = [] ↔ Http2.settingSendViolations .client p = [] := by
  have hi' : p.id < 65536 := hi
  have hv' : p.value < 4294967296 := hv
  unfold Http2.settingValueViolations Http2.settingSendViolations
  cases Http2.SettingId.ofNat p.id <;> simp [hi', hv']

theorem decode_bounds : ∀ (bs : Http2.Bytes), ∀ p ∈ Http2.decodeSettings bs, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32
  | i0 :: i1 :: v0 :: v1 :: v2 :: v3 :: rest, p, hp => by
    simp only [Http2.decodeSettings, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨by have := Http2.Properties.beNat_lt [i0, i1]; simpa using this,
        by have := Http2.Properties.beNat_lt [v0, v1, v2, v3]; simpa using this⟩
    · exact decode_bounds rest p hp
  | [], p, hp | [_], p, hp | [_, _], p, hp | [_, _, _], p, hp | [_, _, _, _], p, hp
  | [_, _, _, _, _], p, hp => by simp [Http2.decodeSettings] at hp

theorem be_wire2 (a b : U8) : Http2.beBytes (Http2.beNat (octs [a, b])) 2 = octs [a, b] := by
  rw [wire_beNat, ← wire_beBytes 2]
  have := Wire.beBytes_beNat [a, b]
  simp only [List.length_cons, List.length_nil] at this
  rw [this]

theorem be_wire4' (l : List U8) (h : l.length = 4) :
    Http2.beBytes (Http2.beNat (octs l)) 4 = octs l := by
  rw [wire_beNat]; exact be_wire4 l h

theorem settings_payload : ∀ (n : Nat) (b : List U8), b.length = n → b.length % 6 = 0 →
    (Http2.decodeSettings (octs b)).flatMap (fun p => Http2.beBytes p.id 2 ++ Http2.beBytes p.value 4) = octs b
  | n, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, hn, h => by
    have ih := settings_payload (n - 6) r (by simp at hn; omega) (by simp at h; omega)
    simp only [List.map_cons, Http2.decodeSettings, List.flatMap_cons, ih]
    have e2 := be_wire2 a0 a1
    have e4 := be_wire4' [a2, a3, a4, a5] rfl
    simp only [List.map_cons, List.map_nil] at e2 e4
    rw [e2, e4]
    rfl
  | _, [], _, _ => rfl
  | _, [_], _, h | _, [_, _], _, h | _, [_, _, _], _, h | _, [_, _, _, _], _, h
  | _, [_, _, _, _, _], _, h => by simp at h

theorem decode_nil_iff (b : List U8) (h : b.length % 6 = 0) :
    Http2.decodeSettings (octs b) = [] ↔ b.length = 0 := by
  constructor
  · intro h0
    match b, h with
    | [], _ => rfl
    | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, _ => simp [Http2.decodeSettings] at h0
    | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h => simp at h
  · intro h0
    rw [List.length_eq_zero_iff.mp h0]
    rfl

theorem sendRules_settings_iff (r : Http2.Role) (b : List U8) :
    (Http2.decodeSettings (octs b)).flatMap (Http2.settingSendViolations r) = [] ↔
      ∀ p ∈ Http2.decodeSettings (octs b), Http2.settingSendViolations r p = [] :=
  List.flatMap_eq_nil_iff

theorem write_settings (stream : U32) (flags : U8) (l : http2.SettingList) (st : List U8) :
    match writeN role ⟨stream, flags, .Settings l⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Settings l⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Settings l⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Settings l⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Settings l⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq, Http2.flagIf, Http2.flagAck,
    List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
    List.length_map, true_and, and_true]
  by_cases hok : Inside l.span st ∧ SettingsOk (roleOf role) (bytesOf l.span st) l.count.val
  · obtain ⟨hin, hb6, hval, hcnt⟩ := hok
    have hpay := settings_payload _ (bytesOf l.span st) rfl hb6
    have hbl := bytesOf_length l.span st hin
    simp only [hin, show SettingsOk (roleOf role) (bytesOf l.span st) l.count.val from ⟨hb6, hval, hcnt⟩, and_self,
      ↓reduceIte, hpay, List.length_map, true_and, List.length_nil, zero_add, add_zero]
    have hsv := sendValid_eq (bytesOf l.span st).length 4 (if bitN flags.val 0 = true then 1 else 0) 0
      (by omega) (by split <;> omega)
    by_cases hh : HdrOk (bytesOf l.span st).length 4 flags.val stream.val
    · simp only [hh, ↓reduceIte]
      obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
      have hfe := (flags_one flags.val hfl).mp (by simpa [definedN] using h6)
      have hs0 : stream.val = 0 := by simpa [streamOkN] using h2
      refine ⟨⟨by omega, hfe, hs0, ?_, ⟨?_, decode_bounds _⟩, (sendRules_settings_iff _ _).mpr hval⟩, by simp, ?_⟩
      · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨h5, by omega⟩, ?_⟩
        rw [← hfe]; simpa [definedN] using h6
      · intro hack
        apply (decode_nil_iff _ hb6).mpr
        simpa [lengthOkN, hack] using h3
      · simp only [List.length_nil, zero_add, add_zero, Http2.FrameHeader.mk.injEq, true_and, and_true]
        exact ⟨hfe, hs0⟩
    · simp only [hh, ↓reduceIte]
      rintro ⟨-, hfe, hs0, hv, ⟨hack, -⟩, -⟩
      apply hh
      rw [hsv] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      have hf6 := (flags_one flags.val hfl).mpr hfe
      refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hs0], ?_, hv.1.1,
        by simp [paddedN, fixedN]⟩, by simpa [definedN] using hf6⟩
      simp only [lengthOkN]
      by_cases hb0 : bitN flags.val 0 = true
      · simp only [hb0, ↓reduceIte]
        simpa using (decode_nil_iff _ hb6).mp (hack hb0)
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        simpa using hb6
  · simp only [hok, ↓reduceIte]
    rintro ⟨⟨hin, hc6⟩, -, -, -, -, hsr⟩
    apply hok
    have hbl := bytesOf_length l.span st hin
    exact ⟨hin, by omega, (sendRules_settings_iff _ _).mp hsr, by omega⟩

/-! ## PUSH_PROMISE -/

theorem write_push (stream : U32) (flags : U8) (pr : U32) (frag : fictionet_codec.parse.Span)
    (pad : Option fictionet_codec.parse.Span) (st : List U8) :
    match writeN role ⟨stream, flags, .PushPromise pr frag pad⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .PushPromise pr frag pad⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .PushPromise pr frag pad⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .PushPromise pr frag pad⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .PushPromise pr frag pad⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hp := u32_lt pr
  have h4 : (core.num.U32.to_be_bytes pr).val.length = 4 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq]
  rcases pad with _ | sp
  · simp only [Option.isSome_none, Option.map_none, Http2.padSendViolations, Http2.padPrefix,
      Http2.padSuffix, Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      intro hS
      have := (flags_push flags.val hfl false).mpr (by simpa using hS.2.1)
      rw [hb] at this
      exact absurd this.2 (by simp)
    · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
      have hb3 : bitN flags.val 3 = false := by simpa using hb
      simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
        List.length_map, Bool.false_eq_true, true_and, and_true, List.length_append, h4,
        Http2.Properties.length_beBytes]
      by_cases h0 : pr.val = 0 ∨ 2147483647 < pr.val
      · simp only [h0, ↓reduceIte]
        intro hS
        omega
      · simp only [eq_false h0, ↓reduceIte]
        by_cases hin : Inside frag st
        · simp only [hin, ↓reduceIte, true_and, List.length_append, h4, List.length_nil, zero_add]
          have hsv := sendValid_eq (4 + (bytesOf frag st).length) 5 (if bitN flags.val 2 = true then 4 else 0)
            stream.val (by omega) (by split <;> omega)
          by_cases hh : HdrOk (4 + (bytesOf frag st).length) 5 flags.val stream.val
          · simp only [hh, ↓reduceIte]
            obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
            have hfe := (flags_push flags.val hfl false).mp ⟨by simpa [definedN] using h6, hb3⟩
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hfe
            refine ⟨⟨by simp, hfe, ?_, ⟨by omega, by omega⟩, by simpa [streamOkN] using h2, by omega⟩,
              by simp [octs_be32], ?_⟩
            · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              refine ⟨⟨h5, h1⟩, ?_⟩
              rw [← hfe]; simpa [definedN] using h6
            · simp only [h4, List.length_nil, add_zero, Http2.FrameHeader.mk.injEq, true_and, and_true]
              exact hfe
          · simp only [hh, ↓reduceIte]
            rintro ⟨-, hfe, hv, ⟨hlt, -⟩, hne, -⟩
            apply hh
            rw [hsv] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
            have hf6 := ((flags_push flags.val hfl false).mpr (by simpa using hfe)).1
            refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
              by simp [lengthOkN], hv.1.1, by simp [paddedN, fixedN, hb3]⟩, by simpa [definedN] using hf6⟩
        · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
  · simp only [Option.isSome_some, Option.map_some, Http2.padPrefix, Http2.padSuffix,
      Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders, Option.some.injEq,
      forall_eq', ↓reduceIte, spanOf_eq]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (true = bitN flags.val 3) = True := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      by_cases hip : Inside sp st
      · simp only [hip, ↓reduceIte]
        by_cases hl : 255 < (bytesOf sp st).length
        · simp only [hl, ↓reduceIte]
          intro hS
          have hps := (padSend_iff _).mp hS.2.2.2.2.2.2.1
          omega
        · simp only [hl, ↓reduceIte]
          by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
          · simp only [hz, ↓reduceIte]
            intro hS
            have hps := (padSend_iff _).mp hS.2.2.2.2.2.2.1
            have := (any_ne_iff _).mpr hps.2
            rw [hz] at this
            cases this
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            have hzs := (any_ne_iff _).mp (by simpa using hz)
            by_cases h0 : pr.val = 0 ∨ 2147483647 < pr.val
            · simp only [h0, ↓reduceIte]
              intro hS
              have := hS.2.2.2.2.1.2.2
              have := hS.2.2.2.2.2.2.2
              omega
            · simp only [eq_false h0, ↓reduceIte]
              by_cases hin : Inside frag st
              · simp only [hin, ↓reduceIte, true_and]
                have hLe : ([u8 (bytesOf sp st).length] ++ (core.num.U32.to_be_bytes pr).val).length +
                    (bytesOf frag st).length + (bytesOf sp st).length =
                    ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ Http2.beBytes pr.val 4 ++
                      octs (bytesOf frag st) ++ octs (bytesOf sp st)).length := by
                  simp only [List.length_append, List.length_cons, List.length_nil, h4, List.length_map,
                    Http2.Properties.length_beBytes]
                have hsv := sendValid_eq ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ Http2.beBytes pr.val 4 ++
                      octs (bytesOf frag st) ++ octs (bytesOf sp st)).length 5
                    (8 + if bitN flags.val 2 = true then 4 else 0) stream.val (by omega) (by split <;> omega)
                rw [hLe]
                by_cases hh : HdrOk ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ Http2.beBytes pr.val 4 ++
                      octs (bytesOf frag st) ++ octs (bytesOf sp st)).length 5 flags.val stream.val
                · simp only [hh, ↓reduceIte]
                  obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                  have hfe := (flags_push flags.val hfl true).mp ⟨by simpa [definedN] using h6, hb⟩
                  simp only [↓reduceIte] at hfe
                  refine ⟨⟨hfe, ?_, ⟨by omega, by simp; omega, by omega⟩, by simpa [streamOkN] using h2,
                    (padSend_iff _).mpr ⟨by omega, hzs⟩, by omega⟩, by simp [octs_u8, oct_u8, octs_be32], ?_⟩
                  · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                    refine ⟨⟨h5, h1⟩, ?_⟩
                    rw [← hfe]; simpa [definedN] using h6
                  · rw [← hLe, ← hfe]
                · simp only [hh, ↓reduceIte]
                  rintro ⟨hfe, hv, -, hne, -, -⟩
                  apply hh
                  rw [hsv] at hv
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                  have hf6 := ((flags_push flags.val hfl true).mpr (by simpa using hfe)).1
                  refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
                    by simp [lengthOkN], hv.1.1, ?_⟩, by simpa [definedN] using hf6⟩
                  simp [paddedN, hb]
              · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
      · simp only [hip, ↓reduceIte]
        intro hS
        simpa using hS.1.2
    · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
      simp only [hb', ↓reduceIte]
      intro hS
      have := (flags_push flags.val hfl true).mpr (by simpa using hS.2.1)
      exact hb this.2

/-! ## HEADERS -/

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

theorem pri_bytes (pri : Option http2.Dependency) :
    octs (match pri with | some d => http2.Dependency.bytes d | none => []) =
      (match pri.map depMeaning with | some p => Http2.encodePriority p | none => []) := by
  cases pri <;> simp [dep_bytes]

theorem pri_len (pri : Option http2.Dependency) :
    (match pri with | some d => http2.Dependency.bytes d | none => []).length =
      if pri.isSome then 5 else 0 := by
  cases pri <;> simp

theorem pri_rules (pri : Option http2.Dependency) :
    (match pri.map depMeaning with | some p => Http2.prioritySendViolations p | none => []) = [] := by
  cases pri <;> simp [dep_rules]

theorem pri_ok (pri : Option http2.Dependency) :
    ∀ p, pri.map depMeaning = some p → Http2.Properties.PriOk p := by
  intro p hp
  cases pri with
  | none => cases hp
  | some d => simp only [Option.map_some, Option.some.injEq] at hp; subst hp; exact dep_ok d

theorem write_headers (stream : U32) (flags : U8) (frag : fictionet_codec.parse.Span)
    (pri : Option http2.Dependency) (pad : Option fictionet_codec.parse.Span) (st : List U8) :
    match writeN role ⟨stream, flags, .Headers frag pri pad⟩ st with
    | some (kind, fb, c, padb) => Sendable role st ⟨stream, flags, .Headers frag pri pad⟩ ∧
        octs (fb ++ c ++ padb) = (meaning st ⟨stream, flags, .Headers frag pri pad⟩).payload ∧
        (⟨fb.length + c.length + padb.length, kind, flags.val, false, stream.val⟩ : Http2.FrameHeader) =
          (meaning st ⟨stream, flags, .Headers frag pri pad⟩).header
    | none => ¬ Sendable role st ⟨stream, flags, .Headers frag pri pad⟩ := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  rcases pri with _ | d <;>
  simp only [writeN, padN, payN, contentN, padSpanOf, Sendable, SpansIn, meaning, SendRules,
    Http2.Properties.WellFormed, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat, spanOf_eq,
    Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some, dep_rules, dep_ok,
    and_true, true_and, reduceCtorEq, Option.some.injEq, forall_eq', false_implies, implies_true,
    List.append_nil]
  · -- no priority fields
    rcases pad with _ | sp
    · simp only [Option.isSome_none, Option.map_none, Http2.padSendViolations, Http2.padPrefix,
        Http2.padSuffix, Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders,
        Http2.flagPriority, Http2.flagEndStream, Bool.false_eq_true, ↓reduceIte, zero_add]
      by_cases hb : bitN flags.val 3 = true
      · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have := (flags_headers flags.val hfl false false).mpr (by simpa using hS.2.1)
        rw [hb] at this
        exact absurd this.2.1 (by simp)
      · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
        have hb3 : bitN flags.val 3 = false := by simpa using hb
        simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
          List.length_map, true_and, and_true, reduceCtorEq, false_implies, implies_true]
        by_cases hq : bitN flags.val 5 = true
        · have hq' : (false = bitN flags.val 5) = False := by rw [hq]; simp
          simp only [hq', ↓reduceIte]
          intro hS
          have := (flags_headers flags.val hfl false false).mpr (by simpa using hS.2.1)
          rw [hq] at this
          exact absurd this.2.2 (by simp)
        · have hq' : (false = bitN flags.val 5) = True := by simp at hq; rw [hq]; simp
          have hq5 : bitN flags.val 5 = false := by simpa using hq
          simp only [hq', ↓reduceIte]
          by_cases hin : Inside frag st
          · simp only [hin, ↓reduceIte, true_and, List.length_nil, zero_add, add_zero]
            have hsv := sendValid_eq (bytesOf frag st).length 1
              ((if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0))
              stream.val (by omega) (by split <;> split <;> omega)
            by_cases hh : HdrOk (bytesOf frag st).length 1 flags.val stream.val
            · simp only [hh, ↓reduceIte]
              obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
              have hfe := (flags_headers flags.val hfl false false).mp ⟨by simpa [definedN] using h6, hb3, hq5⟩
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hfe
              refine ⟨⟨hfe, ?_, by omega, by simpa [streamOkN] using h2⟩, by simp, ?_⟩
              · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                refine ⟨⟨h5, h1⟩, ?_⟩
                rw [← hfe]; simpa [definedN] using h6
              · simp only [List.length_nil, add_zero, zero_add, Http2.FrameHeader.mk.injEq, true_and,
                  and_true, List.length_map]
                exact hfe
            · simp only [hh, ↓reduceIte]
              rintro ⟨hfe, hv, hlt, hne⟩
              apply hh
              rw [hsv] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
              have hf6 := ((flags_headers flags.val hfl false false).mpr (by simpa using hfe)).1
              refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
                by simp [lengthOkN], hv.1.1, by simp [paddedN, fixedN, hb3, hq5]⟩, by simpa [definedN] using hf6⟩
          · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
    · simp only [Option.isSome_some, Option.map_some, Http2.padPrefix, Http2.padSuffix,
        Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders, Http2.flagPriority,
        Http2.flagEndStream, Option.some.injEq, forall_eq', ↓reduceIte, spanOf_eq, Bool.false_eq_true, zero_add]
      by_cases hb : bitN flags.val 3 = true
      · have hb' : (true = bitN flags.val 3) = True := by rw [hb]; simp
        simp only [hb', ↓reduceIte]
        by_cases hip : Inside sp st
        · simp only [hip, ↓reduceIte]
          by_cases hl : 255 < (bytesOf sp st).length
          · simp only [hl, ↓reduceIte]
            intro hS
            have hps := (padSend_iff _).mp hS.2.2.2.2.2
            omega
          · simp only [hl, ↓reduceIte]
            by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
            · simp only [hz, ↓reduceIte]
              intro hS
              have hps := (padSend_iff _).mp hS.2.2.2.2.2
              have := (any_ne_iff _).mpr hps.2
              rw [hz] at this
              cases this
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              have hzs := (any_ne_iff _).mp (by simpa using hz)
              by_cases hq : bitN flags.val 5 = false
              · have hq' : (false = bitN flags.val 5) = True := by rw [hq]; simp
                simp only [hq', ↓reduceIte]
                by_cases hin : Inside frag st
                · simp only [hin, ↓reduceIte, true_and]
                  have hLe : [u8 (bytesOf sp st).length].length + (bytesOf frag st).length +
                      (bytesOf sp st).length =
                      ([UInt8.ofNat (octs (bytesOf sp st)).length] ++
                        octs (bytesOf frag st) ++ octs (bytesOf sp st)).length := by
                    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, zero_add]
                  have hsv := sendValid_eq ([UInt8.ofNat (octs (bytesOf sp st)).length] ++
                        octs (bytesOf frag st) ++ octs (bytesOf sp st)).length 1
                      (0 + 8 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0))
                      stream.val (by omega) (by split <;> split <;> omega)
                  rw [hLe]
                  by_cases hh : HdrOk ([UInt8.ofNat (octs (bytesOf sp st)).length] ++
                        octs (bytesOf frag st) ++ octs (bytesOf sp st)).length 1 flags.val stream.val
                  · simp only [hh, ↓reduceIte]
                    obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                    have hfe := (flags_headers flags.val hfl true false).mp ⟨by simpa [definedN] using h6, hb, hq⟩
                    simp only [↓reduceIte, Bool.false_eq_true, zero_add] at hfe
                    refine ⟨⟨hfe, ?_, ⟨by omega, by simp; omega⟩, by simpa [streamOkN] using h2,
                      (padSend_iff _).mpr ⟨by omega, hzs⟩⟩, by simp [octs_u8, oct_u8, List.append_nil], ?_⟩
                    · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                      refine ⟨⟨h5, h1⟩, ?_⟩
                      rw [← hfe]; simpa [definedN] using h6
                    · rw [← hLe, ← hfe]
                  · simp only [hh, ↓reduceIte]
                    rintro ⟨hfe, hv, -, hne, -⟩
                    apply hh
                    rw [hsv] at hv
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                    have hf6 := ((flags_headers flags.val hfl true false).mpr (by simpa using hfe)).1
                    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
                      by simp [lengthOkN], hv.1.1, ?_⟩, by simpa [definedN] using hf6⟩
                    simp [paddedN, hb]
                · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
              · have hq' : (false = bitN flags.val 5) = False := by
                  cases h5 : bitN flags.val 5 <;> simp_all
                simp only [hq', ↓reduceIte]
                intro hS
                have := (flags_headers flags.val hfl true false).mpr (by simpa using hS.2.1)
                exact hq this.2.2
        · simp only [hip, ↓reduceIte]
          intro hS
          simpa using hS.1.2
      · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have := (flags_headers flags.val hfl true false).mpr (by simpa using hS.2.1)
        exact hb this.2.1
  · -- priority fields
    have h5 : (http2.Dependency.bytes d).length = 5 := by simp
    have hp5 : (Http2.encodePriority (depMeaning d)).length = 5 := by simp [Http2.encodePriority]
    rcases pad with _ | sp
    · simp only [Option.isSome_none, Option.map_none, Http2.padSendViolations, Http2.padPrefix,
        Http2.padSuffix, Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders,
        Http2.flagPriority, Http2.flagEndStream, Bool.false_eq_true, ↓reduceIte, zero_add, List.nil_append]
      by_cases hb : bitN flags.val 3 = true
      · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have := (flags_headers flags.val hfl false true).mpr (by simpa using hS.2.1)
        rw [hb] at this
        exact absurd this.2.1 (by simp)
      · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
        have hb3 : bitN flags.val 3 = false := by simpa using hb
        simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil,
          List.length_map, true_and, and_true, reduceCtorEq, false_implies, implies_true]
        by_cases hq : bitN flags.val 5 = true
        · have hq' : (true = bitN flags.val 5) = True := by rw [hq]; simp
          simp only [hq', ↓reduceIte]
          by_cases hin : Inside frag st
          · simp only [hin, ↓reduceIte, true_and, List.length_append, h5, hp5, List.length_map,
              List.length_nil, add_zero]
            have hsv := sendValid_eq (5 + (bytesOf frag st).length) 1
              (32 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0))
              stream.val (by omega) (by split <;> split <;> omega)
            by_cases hh : HdrOk (5 + (bytesOf frag st).length) 1 flags.val stream.val
            · simp only [hh, ↓reduceIte]
              obtain ⟨⟨h1, h2, h3, h7, h8⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
              have hfe := (flags_headers flags.val hfl false true).mp ⟨by simpa [definedN] using h6, hb3, hq⟩
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfe
              refine ⟨⟨hfe, ?_, by omega, by simpa [streamOkN] using h2⟩, by simp [dep_bytes], ?_⟩
              · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                refine ⟨⟨h7, h1⟩, ?_⟩
                rw [← hfe]; simpa [definedN] using h6
              · simp only [List.length_append, h5, hp5, List.length_nil, add_zero, List.length_map,
                  Http2.FrameHeader.mk.injEq, true_and, and_true]
                exact hfe
            · simp only [hh, ↓reduceIte]
              rintro ⟨hfe, hv, hlt, hne⟩
              apply hh
              rw [hsv] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
              have hf6 := ((flags_headers flags.val hfl false true).mpr (by simpa using hfe)).1
              refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
                by simp [lengthOkN], hv.1.1, by simp [paddedN, fixedN, hb3, hq]⟩, by simpa [definedN] using hf6⟩
          · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
        · have hq' : (true = bitN flags.val 5) = False := by simp at hq; rw [hq]; simp
          simp only [hq', ↓reduceIte]
          intro hS
          have := (flags_headers flags.val hfl false true).mpr (by simpa using hS.2.1)
          exact hq this.2.2
    · simp only [Option.isSome_some, Option.map_some, Http2.padPrefix, Http2.padSuffix,
        Http2.Properties.PadOk, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders, Http2.flagPriority,
        Http2.flagEndStream, Option.some.injEq, forall_eq', ↓reduceIte, spanOf_eq, Bool.false_eq_true, zero_add]
      by_cases hb : bitN flags.val 3 = true
      · have hb' : (true = bitN flags.val 3) = True := by rw [hb]; simp
        simp only [hb', ↓reduceIte]
        by_cases hip : Inside sp st
        · simp only [hip, ↓reduceIte]
          by_cases hl : 255 < (bytesOf sp st).length
          · simp only [hl, ↓reduceIte]
            intro hS
            have hps := (padSend_iff _).mp hS.2.2.2.2.2
            omega
          · simp only [hl, ↓reduceIte]
            by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
            · simp only [hz, ↓reduceIte]
              intro hS
              have hps := (padSend_iff _).mp hS.2.2.2.2.2
              have := (any_ne_iff _).mpr hps.2
              rw [hz] at this
              cases this
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              have hzs := (any_ne_iff _).mp (by simpa using hz)
              by_cases hq : bitN flags.val 5 = true
              · have hq' : (true = bitN flags.val 5) = True := by rw [hq]; simp
                simp only [hq', ↓reduceIte]
                by_cases hin : Inside frag st
                · simp only [hin, ↓reduceIte, true_and]
                  have hLe : ([u8 (bytesOf sp st).length] ++ http2.Dependency.bytes d).length + (bytesOf frag st).length +
                      (bytesOf sp st).length =
                      ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ Http2.encodePriority (depMeaning d) ++
                        octs (bytesOf frag st) ++ octs (bytesOf sp st)).length := by
                    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, h5, hp5]
                  have hsv := sendValid_eq ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ Http2.encodePriority (depMeaning d) ++
                        octs (bytesOf frag st) ++ octs (bytesOf sp st)).length 1
                      (32 + 8 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0))
                      stream.val (by omega) (by split <;> split <;> omega)
                  rw [hLe]
                  by_cases hh : HdrOk ([UInt8.ofNat (octs (bytesOf sp st)).length] ++ Http2.encodePriority (depMeaning d) ++
                        octs (bytesOf frag st) ++ octs (bytesOf sp st)).length 1 flags.val stream.val
                  · simp only [hh, ↓reduceIte]
                    obtain ⟨⟨h1, h2, h3, h5, h7⟩, h6⟩ := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                    have hfe := (flags_headers flags.val hfl true true).mp ⟨by simpa [definedN] using h6, hb, hq⟩
                    simp only [↓reduceIte, Bool.false_eq_true, zero_add] at hfe
                    refine ⟨⟨hfe, ?_, ⟨by omega, by simp; omega⟩, by simpa [streamOkN] using h2,
                      (padSend_iff _).mpr ⟨by omega, hzs⟩⟩, by simp [octs_u8, oct_u8, dep_bytes], ?_⟩
                    · rw [hsv]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                      refine ⟨⟨h5, h1⟩, ?_⟩
                      rw [← hfe]; simpa [definedN] using h6
                    · rw [← hLe, ← hfe]
                  · simp only [hh, ↓reduceIte]
                    rintro ⟨hfe, hv, -, hne, -⟩
                    apply hh
                    rw [hsv] at hv
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                    have hf6 := ((flags_headers flags.val hfl true true).mpr (by simpa using hfe)).1
                    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr ⟨⟨by omega, by simp [streamOkN, hne],
                      by simp [lengthOkN], hv.1.1, ?_⟩, by simpa [definedN] using hf6⟩
                    simp [paddedN, hb]
                · simp only [hin, ↓reduceIte, false_and, not_false_eq_true]
              · have hq' : (true = bitN flags.val 5) = False := by
                  cases h5 : bitN flags.val 5 <;> simp_all
                simp only [hq', ↓reduceIte]
                intro hS
                have := (flags_headers flags.val hfl true true).mpr (by simpa using hS.2.1)
                exact hq this.2.2
        · simp only [hip, ↓reduceIte]
          intro hS
          simpa using hS.1.2
      · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have := (flags_headers flags.val hfl true true).mpr (by simpa using hS.2.1)
        exact hb this.2.1

/-! ## Every frame -/

/-- `Frame::emitter`'s layout against the spec's sender, for every frame:
it lays a frame out exactly when a sender may write its meaning, and then
its octets are that meaning's payload under that meaning's header. -/
theorem write_rfc (role : http2.Role) (f : http2.Frame) (st : List U8) :
    match writeN role f st with
    | some (kind, fb, c, padb) => Sendable role st f ∧ octs (fb ++ c ++ padb) = (meaning st f).payload ∧
        (⟨fb.length + c.length + padb.length, kind, f.flags.val, false, f.stream.val⟩ : Http2.FrameHeader) =
          (meaning st f).header
    | none => ¬ Sendable role st f := by
  obtain ⟨stream, flags, payload⟩ := f
  cases payload with
  | Data d pad => exact write_data stream flags d pad st
  | Headers frag pri pad => exact write_headers stream flags frag pri pad st
  | Priority d => exact write_priority stream flags d st
  | Reset c => exact write_reset stream flags c st
  | Settings l => exact write_settings stream flags l st
  | PushPromise pr frag pad => exact write_push stream flags pr frag pad st
  | Ping a => exact write_ping stream flags a st
  | GoAway last code dbg => exact write_goaway stream flags last code dbg st
  | WindowUpdate n => exact write_window stream flags n st
  | Continuation frag => exact write_cont stream flags frag st
  | Unknown k b => exact write_unknown stream flags k b st

end ProtoHttp2
