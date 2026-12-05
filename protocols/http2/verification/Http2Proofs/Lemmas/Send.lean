import Http2Proofs.Lemmas.SendBasics

/-! # The frame writer against RFC 9113 (SETTINGS, PUSH_PROMISE, HEADERS, and every frame)

Completes `write_rfc`: `writeN` accepts a frame exactly when a sender may
write its meaning (`Sendable`), and the octets it lays out are the spec's
`Http2.encode` of that meaning. -/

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
    match writeN role (http2.Frame.mk stream flags (.Settings l)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Settings l)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Settings l))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Settings l))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Settings l)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  simp only [writeN, padN, payN, contentN, padSpanOf, List.length_nil, zero_add, add_zero,
    List.nil_append, List.append_nil]
  by_cases hok : Inside l.span st ∧ SettingsOk (roleOf role) (bytesOf l.span st) l.count.val
  · obtain ⟨hin, hb6, hval, hcnt⟩ := hok
    have hpay := settings_payload _ (bytesOf l.span st) rfl hb6
    have hbl := bytesOf_length l.span st hin
    simp only [hin, show SettingsOk (roleOf role) (bytesOf l.span st) l.count.val from ⟨hb6, hval, hcnt⟩,
      and_self, ↓reduceIte, List.length_nil, zero_add, add_zero]
    have hsv := sendValid_eq (bytesOf l.span st).length 4 (if bitN flags.val 0 = true then 1 else 0) 0
      (by omega) (by split <;> omega)
    by_cases hh : HdrOk (bytesOf l.span st).length 4 flags.val stream.val
    · simp only [hh, ↓reduceIte]
      have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
      have hfe := (flags_one flags.val hfl).mp (by simpa [definedN] using hp.flagsMask)
      have hs0 : stream.val = 0 := by have := hp.streamOk; simpa [streamOkN] using this
      refine ⟨{ spansIn := ⟨hin, by omega⟩,
                flagsEq := by
                  simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagAck]
                  exact hfe,
                streamEq := hs0,
                headerValid := by
                  simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                    Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                    Http2.flagIf, Http2.flagAck, spanOf_eq, hpay, List.length_map]
                  change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                  rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                  exact ⟨⟨hp.lenLe, by omega⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                wellFormed := by
                  simp only [meaning, Http2.Properties.WellFormed, spanOf_eq]
                  refine ⟨fun hack => ?_, decode_bounds _⟩
                  apply (decode_nil_iff _ hb6).mpr
                  have := hp.lengthOk
                  simpa [lengthOkN, hack] using this,
                sendRules := by
                  simp only [meaning, SendRules, spanOf_eq]
                  exact (sendRules_settings_iff _ _).mpr hval },
        by simp [meaning, Http2.Frame.payload, spanOf_eq, hpay],
        by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
            Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
            Http2.flagIf, Http2.flagAck, spanOf_eq, hpay, ← hfe, hs0]⟩
    · simp only [hh, ↓reduceIte]
      intro hS
      apply hh
      have hfe := hS.flagsEq
      have hs0 := hS.streamEq
      have hv := hS.headerValid
      have hwf := hS.wellFormed
      simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
        Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
        Http2.flagIf, Http2.flagAck, Http2.Properties.WellFormed, spanOf_eq, hpay,
        List.length_map] at hfe hs0 hv hwf
      change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
      rw [hsv] at hv
      simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      have hf6 := (flags_one flags.val hfl).mpr hfe
      refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
        { streamLe := by omega, streamOk := by simp [streamOkN, hs0],
          lengthOk := by
            simp only [lengthOkN]
            by_cases hb0 : bitN flags.val 0 = true
            · simp only [hb0, ↓reduceIte]
              simpa using (decode_nil_iff _ hb6).mp (hwf.1 hb0)
            · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
              simpa using hb6,
          lenLe := hv.1.1, minLen := by simp [paddedN, fixedN],
          flagsMask := by simpa [definedN] using hf6 }
  · simp only [hok, ↓reduceIte]
    intro hS
    apply hok
    have hsp := hS.spansIn
    have hsr := hS.sendRules
    simp only [SpansIn, meaning, SendRules, spanOf_eq] at hsp hsr
    have hbl := bytesOf_length l.span st hsp.1
    exact ⟨hsp.1, by omega, (sendRules_settings_iff _ _).mp hsr, by omega⟩

/-! ## PUSH_PROMISE -/

theorem write_push (stream : U32) (flags : U8) (pr : U32) (frag : fictionet_codec.parse.Span)
    (pad : Option fictionet_codec.parse.Span) (st : List U8) :
    match writeN role (http2.Frame.mk stream flags (.PushPromise pr frag pad)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.PushPromise pr frag pad)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.PushPromise pr frag pad))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.PushPromise pr frag pad))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.PushPromise pr frag pad)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  have hp := u32_lt pr
  have h4 : (core.num.U32.to_be_bytes pr).val.length = 4 := by simp
  simp only [writeN, padN, payN, contentN, padSpanOf]
  rcases pad with _ | sp
  · simp only [Option.isSome_none]
    by_cases hb : bitN flags.val 3 = true
    · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
      simp only [hb', ↓reduceIte]
      intro hS
      have hf := hS.flagsEq
      simp only [meaning, Http2.Frame.flagBits, Option.map_none, Http2.flagIf, Http2.flagPadded,
        Http2.flagEndHeaders] at hf
      have := (flags_push flags.val hfl false).mpr (by simpa using hf)
      rw [hb] at this
      exact absurd this.2 (by simp)
    · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
      have hb3 : bitN flags.val 3 = false := by simpa using hb
      simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
      by_cases h0 : pr.val = 0 ∨ 2147483647 < pr.val
      · simp only [h0, ↓reduceIte]
        intro hS
        have hwf := hS.wellFormed
        have hsr := hS.sendRules
        simp only [meaning, Http2.Properties.WellFormed, SendRules, Option.map_none] at hwf hsr
        omega
      · simp only [eq_false h0, ↓reduceIte]
        by_cases hin : Inside frag st
        · simp only [hin, ↓reduceIte, List.length_append, h4, List.length_nil, zero_add]
          have hsv := sendValid_eq (4 + (bytesOf frag st).length) 5 (if bitN flags.val 2 = true then 4 else 0)
            stream.val (by omega) (by split <;> omega)
          by_cases hh : HdrOk (4 + (bytesOf frag st).length) 5 flags.val stream.val
          · simp only [hh, ↓reduceIte]
            have hkp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
            have hfe := (flags_push flags.val hfl false).mp ⟨by simpa [definedN] using hkp.flagsMask, hb3⟩
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hfe
            refine ⟨{ spansIn := by simp [SpansIn, hin],
                      flagsEq := by
                        simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPadded,
                          Http2.flagEndHeaders, Option.map_none, Option.isSome_none,
                          Bool.false_eq_true, ↓reduceIte, zero_add]
                        exact hfe,
                      streamEq := rfl,
                      headerValid := by
                        simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                          Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded,
                          Http2.flagEndHeaders, Option.map_none, Option.isSome_none,
                          Bool.false_eq_true, ↓reduceIte, zero_add, List.nil_append, List.append_nil,
                          List.length_append, Http2.Properties.length_beBytes, spanOf_eq, List.length_map]
                        change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                        rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                        exact ⟨⟨hkp.lenLe, hkp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hkp.flagsMask⟩,
                      wellFormed := by
                        simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_none]
                        exact ⟨by have := hkp.streamLe; omega, trivial, by omega⟩,
                      sendRules := by
                        simp only [meaning, SendRules, Option.map_none, Http2.padSendViolations]
                        exact ⟨by have := hkp.streamOk; simpa [streamOkN] using this, trivial, by omega⟩ },
              by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, octs_be32, spanOf_eq],
              by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                  Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                  Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagEndHeaders,
                  Http2.Properties.length_beBytes, List.length_append, spanOf_eq, h4, ← hfe]⟩
          · simp only [hh, ↓reduceIte]
            intro hS
            apply hh
            have hfe := hS.flagsEq
            have hv := hS.headerValid
            have hwf := hS.wellFormed
            have hsr := hS.sendRules
            simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
              Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
              Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders,
              Http2.Properties.WellFormed, SendRules, Option.map_none, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, zero_add, List.nil_append, List.append_nil,
              List.length_append, Http2.Properties.length_beBytes, spanOf_eq, List.length_map] at hfe hv hwf hsr
            change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
            rw [hsv] at hv
            simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
            have hf6 := ((flags_push flags.val hfl false).mpr (by simpa using hfe)).1
            refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
              { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
                minLen := by simp [paddedN, fixedN, hb3], flagsMask := by simpa [definedN] using hf6 }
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
          have hps := (padSend_iff _).mp hsr.2.1
          omega
        · simp only [hl, ↓reduceIte]
          by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
          · simp only [hz, ↓reduceIte]
            intro hS
            have hsr := hS.sendRules
            simp only [meaning, SendRules, Option.map_some, spanOf_eq] at hsr
            have hps := (padSend_iff _).mp hsr.2.1
            have := (any_ne_iff _).mpr hps.2
            rw [hz] at this
            cases this
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            have hzs := (any_ne_iff _).mp (by simpa using hz)
            by_cases h0 : pr.val = 0 ∨ 2147483647 < pr.val
            · simp only [h0, ↓reduceIte]
              intro hS
              have hwf := hS.wellFormed
              have hsr := hS.sendRules
              simp only [meaning, Http2.Properties.WellFormed, SendRules, Option.map_some] at hwf hsr
              omega
            · simp only [eq_false h0, ↓reduceIte]
              by_cases hin : Inside frag st
              · simp only [hin, ↓reduceIte]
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
                  have hkp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                  have hfe := (flags_push flags.val hfl true).mp ⟨by simpa [definedN] using hkp.flagsMask, hb⟩
                  simp only [↓reduceIte] at hfe
                  refine ⟨{ spansIn := by simp [SpansIn, hin, hip],
                            flagsEq := by
                              simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPadded,
                                Http2.flagEndHeaders, Option.map_some, Option.isSome_some, ↓reduceIte]
                              exact hfe,
                            streamEq := rfl,
                            headerValid := by
                              simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                                Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                                Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders,
                                Option.map_some, Option.isSome_some, ↓reduceIte, spanOf_eq]
                              change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                              rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                              exact ⟨⟨hkp.lenLe, hkp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hkp.flagsMask⟩,
                            wellFormed := by
                              simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_some, spanOf_eq]
                              exact ⟨by have := hkp.streamLe; omega, by simp; omega, by omega⟩,
                            sendRules := by
                              simp only [meaning, SendRules, Option.map_some, spanOf_eq]
                              exact ⟨by have := hkp.streamOk; simpa [streamOkN] using this,
                                (padSend_iff _).mpr ⟨by omega, hzs⟩, by omega⟩ },
                    by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, spanOf_eq,
                        octs_u8, oct_u8, octs_be32],
                    by simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                        Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                        Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders,
                        Option.map_some, Option.isSome_some, ↓reduceIte, spanOf_eq, mkFrameHeader, ← hLe, ← hfe]⟩
                · simp only [hh, ↓reduceIte]
                  intro hS
                  apply hh
                  have hfe := hS.flagsEq
                  have hv := hS.headerValid
                  have hwf := hS.wellFormed
                  have hsr := hS.sendRules
                  simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
                    Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
                    Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPadded, Http2.flagEndHeaders,
                    Http2.Properties.WellFormed, SendRules, Option.map_some, Option.isSome_some,
                    ↓reduceIte, spanOf_eq] at hfe hv hwf hsr
                  change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
                  rw [hsv] at hv
                  simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                  have hf6 := ((flags_push flags.val hfl true).mpr (by simpa using hfe)).1
                  refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
                    { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                      lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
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
        Http2.flagEndHeaders] at hf
      have := (flags_push flags.val hfl true).mpr (by simpa using hf)
      exact hb this.2

/-! ## HEADERS -/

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
    match writeN role (http2.Frame.mk stream flags (.Headers frag pri pad)) st with
    | some (kind, fb, c, padb) => Sendable role st (http2.Frame.mk stream flags (.Headers frag pri pad)) ∧
        octs (fb ++ c ++ padb) = (meaning st (http2.Frame.mk stream flags (.Headers frag pri pad))).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind flags.val stream.val =
          (meaning st (http2.Frame.mk stream flags (.Headers frag pri pad))).header
    | none => ¬ Sendable role st (http2.Frame.mk stream flags (.Headers frag pri pad)) := by
  have hfl := u8_lt flags
  have hs := u32_lt stream
  rcases pri with _ | d
  · simp only [writeN, padN, payN, contentN, padSpanOf, Option.isSome_none, List.append_nil]
    rcases pad with _ | sp
    · simp only [Option.isSome_none]
      by_cases hb : bitN flags.val 3 = true
      · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have hf := hS.flagsEq
        simp only [meaning, Http2.Frame.flagBits, Option.map_none, Http2.flagIf, Http2.flagPadded,
          Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
        have := (flags_headers flags.val hfl false false).mpr (by simpa using hf)
        rw [hb] at this
        exact absurd this.2.1 (by simp)
      · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
        have hb3 : bitN flags.val 3 = false := by simpa using hb
        simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
        by_cases hq : bitN flags.val 5 = true
        · have hq' : (false = bitN flags.val 5) = False := by rw [hq]; simp
          simp only [hq', ↓reduceIte]
          intro hS
          have hf := hS.flagsEq
          simp only [meaning, Http2.Frame.flagBits, Option.map_none, Http2.flagIf, Http2.flagPadded,
            Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
          have := (flags_headers flags.val hfl false false).mpr (by simpa using hf)
          rw [hq] at this
          exact absurd this.2.2 (by simp)
        · have hq' : (false = bitN flags.val 5) = True := by simp at hq; rw [hq]; simp
          have hq5 : bitN flags.val 5 = false := by simpa using hq
          simp only [hq', ↓reduceIte]
          by_cases hin : Inside frag st
          · simp only [hin, ↓reduceIte, List.length_nil, zero_add, add_zero]
            have hsv := sendValid_eq (bytesOf frag st).length 1
              ((if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0))
              stream.val (by omega) (by split <;> split <;> omega)
            by_cases hh : HdrOk (bytesOf frag st).length 1 flags.val stream.val
            · simp only [hh, ↓reduceIte]
              have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
              have hfe := (flags_headers flags.val hfl false false).mp ⟨by simpa [definedN] using hp.flagsMask, hb3, hq5⟩
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hfe
              refine ⟨{ spansIn := by simp [SpansIn, hin],
                        flagsEq := by
                          simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPriority,
                            Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                            Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add]
                          exact hfe,
                        streamEq := rfl,
                        headerValid := by
                          simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                            Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                            Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                            Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                            Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                            zero_add, List.nil_append, List.append_nil, spanOf_eq, List.length_map]
                          change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                          rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                          exact ⟨⟨hp.lenLe, hp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                        wellFormed := by
                          simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_none]
                          exact ⟨by have := hp.streamLe; omega, trivial, by simp⟩,
                        sendRules := by
                          simp only [meaning, SendRules, Option.map_none, Http2.padSendViolations]
                          exact ⟨by have := hp.streamOk; simpa [streamOkN] using this, trivial, trivial⟩ },
                by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, spanOf_eq],
                by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                    Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                    Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagEndHeaders,
                    Http2.flagEndStream, spanOf_eq, ← hfe]⟩
            · simp only [hh, ↓reduceIte]
              intro hS
              apply hh
              have hfe := hS.flagsEq
              have hv := hS.headerValid
              have hwf := hS.wellFormed
              have hsr := hS.sendRules
              simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
                Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
                Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority, Http2.flagPadded,
                Http2.flagEndHeaders, Http2.flagEndStream, Http2.Properties.WellFormed, SendRules,
                Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add,
                List.nil_append, List.append_nil, spanOf_eq, List.length_map] at hfe hv hwf hsr
              change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
              rw [hsv] at hv
              simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
              have hf6 := ((flags_headers flags.val hfl false false).mpr (by simpa using hfe)).1
              refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
                { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                  lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
                  minLen := by simp [paddedN, fixedN, hb3, hq5], flagsMask := by simpa [definedN] using hf6 }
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
            simp only [meaning, SendRules, Option.map_some, Option.map_none, spanOf_eq] at hsr
            have hps := (padSend_iff _).mp hsr.2.1
            omega
          · simp only [hl, ↓reduceIte]
            by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
            · simp only [hz, ↓reduceIte]
              intro hS
              have hsr := hS.sendRules
              simp only [meaning, SendRules, Option.map_some, Option.map_none, spanOf_eq] at hsr
              have hps := (padSend_iff _).mp hsr.2.1
              have := (any_ne_iff _).mpr hps.2
              rw [hz] at this
              cases this
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              have hzs := (any_ne_iff _).mp (by simpa using hz)
              by_cases hq : bitN flags.val 5 = false
              · have hq' : (false = bitN flags.val 5) = True := by rw [hq]; simp
                simp only [hq', ↓reduceIte]
                by_cases hin : Inside frag st
                · simp only [hin, ↓reduceIte]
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
                    have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                    have hfe := (flags_headers flags.val hfl true false).mp ⟨by simpa [definedN] using hp.flagsMask, hb, hq⟩
                    simp only [↓reduceIte, Bool.false_eq_true, zero_add] at hfe
                    refine ⟨{ spansIn := by simp [SpansIn, hin, hip],
                              flagsEq := by
                                simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPriority,
                                  Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                                  Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
                                  Bool.false_eq_true, ↓reduceIte, zero_add]
                                exact hfe,
                              streamEq := rfl,
                              headerValid := by
                                simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                                  Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                                  Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                                  Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                                  Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
                                  Bool.false_eq_true, ↓reduceIte, zero_add, List.append_nil, spanOf_eq]
                                change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                                rw [show (8 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0)) =
                                  (0 + 8 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0)) by omega]
                                rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                                exact ⟨⟨hp.lenLe, hp.streamLe⟩, by simp only [zero_add]; rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                              wellFormed := by
                                simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_some, Option.map_none, spanOf_eq]
                                exact ⟨by have := hp.streamLe; omega, by simp; omega, by simp⟩,
                              sendRules := by
                                simp only [meaning, SendRules, Option.map_some, Option.map_none, spanOf_eq]
                                exact ⟨by have := hp.streamOk; simpa [streamOkN] using this,
                                  (padSend_iff _).mpr ⟨by omega, hzs⟩, trivial⟩ },
                      by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, spanOf_eq,
                          octs_u8, oct_u8, List.append_nil],
                      by simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                          Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                          Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                          Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
                          Bool.false_eq_true, ↓reduceIte, zero_add, List.append_nil, spanOf_eq,
                          mkFrameHeader, ← hLe, ← hfe]⟩
                  · simp only [hh, ↓reduceIte]
                    intro hS
                    apply hh
                    have hfe := hS.flagsEq
                    have hv := hS.headerValid
                    have hwf := hS.wellFormed
                    have hsr := hS.sendRules
                    simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
                      Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
                      Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority, Http2.flagPadded,
                      Http2.flagEndHeaders, Http2.flagEndStream, Http2.Properties.WellFormed,
                      SendRules, Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
                      Bool.false_eq_true, ↓reduceIte, zero_add, List.append_nil, spanOf_eq] at hfe hv hwf hsr
                    change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
                    rw [show (8 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0)) =
                      (0 + 8 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0)) by omega] at hv
                    rw [hsv] at hv
                    simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                    have hf6 := ((flags_headers flags.val hfl true false).mpr (by simpa using hfe)).1
                    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
                      { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                        lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
                        minLen := by simp [paddedN, hb], flagsMask := by simpa [definedN] using hf6 }
                · simp only [hin, ↓reduceIte]
                  intro hS
                  exact hin hS.spansIn.1
              · have hq' : (false = bitN flags.val 5) = False := by
                  cases h5 : bitN flags.val 5 <;> simp_all
                simp only [hq', ↓reduceIte]
                intro hS
                have hf := hS.flagsEq
                simp only [meaning, Http2.Frame.flagBits, Option.map_some, Option.map_none, Http2.flagIf,
                  Http2.flagPadded, Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
                have := (flags_headers flags.val hfl true false).mpr (by simpa using hf)
                exact hq this.2.2
        · simp only [hip, ↓reduceIte]
          intro hS
          exact hip (hS.spansIn.2 sp rfl)
      · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have hf := hS.flagsEq
        simp only [meaning, Http2.Frame.flagBits, Option.map_some, Option.map_none, Http2.flagIf,
          Http2.flagPadded, Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
        have := (flags_headers flags.val hfl true false).mpr (by simpa using hf)
        exact hb this.2.1
  · have h5 : (http2.Dependency.bytes d).length = 5 := by simp
    have hp5 : (Http2.encodePriority (depMeaning d)).length = 5 := by simp [Http2.encodePriority]
    simp only [writeN, padN, payN, contentN, padSpanOf, Option.isSome_some]
    rcases pad with _ | sp
    · simp only [Option.isSome_none, List.nil_append]
      by_cases hb : bitN flags.val 3 = true
      · have hb' : (false = bitN flags.val 3) = False := by rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have hf := hS.flagsEq
        simp only [meaning, Http2.Frame.flagBits, Option.map_none, Option.map_some, Http2.flagIf,
          Http2.flagPadded, Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
        have := (flags_headers flags.val hfl false true).mpr (by simpa using hf)
        rw [hb] at this
        exact absurd this.2.1 (by simp)
      · have hb' : (false = bitN flags.val 3) = True := by simp at hb; rw [hb]; simp
        have hb3 : bitN flags.val 3 = false := by simpa using hb
        simp only [hb', ↓reduceIte, List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
        by_cases hq : bitN flags.val 5 = true
        · have hq' : (true = bitN flags.val 5) = True := by rw [hq]; simp
          simp only [hq', ↓reduceIte]
          by_cases hin : Inside frag st
          · simp only [hin, ↓reduceIte, List.length_append, h5, List.length_nil, add_zero]
            have hsv := sendValid_eq (5 + (bytesOf frag st).length) 1
              (32 + (if bitN flags.val 2 = true then 4 else 0) + (if bitN flags.val 0 = true then 1 else 0))
              stream.val (by omega) (by split <;> split <;> omega)
            by_cases hh : HdrOk (5 + (bytesOf frag st).length) 1 flags.val stream.val
            · simp only [hh, ↓reduceIte]
              have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
              have hfe := (flags_headers flags.val hfl false true).mp ⟨by simpa [definedN] using hp.flagsMask, hb3, hq⟩
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfe
              refine ⟨{ spansIn := by simp [SpansIn, hin],
                        flagsEq := by
                          simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPriority,
                            Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                            Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
                            Bool.false_eq_true, ↓reduceIte, add_zero]
                          exact hfe,
                        streamEq := rfl,
                        headerValid := by
                          simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                            Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                            Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                            Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                            Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
                            Bool.false_eq_true, ↓reduceIte, add_zero, List.nil_append, List.append_nil,
                            List.length_append, hp5, spanOf_eq, List.length_map]
                          change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                          rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                          exact ⟨⟨hp.lenLe, hp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                        wellFormed := by
                          simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_none, Option.map_some]
                          exact ⟨by have := hp.streamLe; omega, trivial, by simp [dep_ok d]⟩,
                        sendRules := by
                          simp only [meaning, SendRules, Option.map_none, Option.map_some, Http2.padSendViolations, dep_rules d]
                          exact ⟨by have := hp.streamOk; simpa [streamOkN] using this, trivial, trivial⟩ },
                by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, dep_bytes, spanOf_eq],
                by simp [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                    Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                    Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                    Http2.flagEndHeaders, Http2.flagEndStream, List.length_append, h5, hp5, spanOf_eq, ← hfe]⟩
            · simp only [hh, ↓reduceIte]
              intro hS
              apply hh
              have hfe := hS.flagsEq
              have hv := hS.headerValid
              have hwf := hS.wellFormed
              have hsr := hS.sendRules
              simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
                Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
                Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority, Http2.flagPadded,
                Http2.flagEndHeaders, Http2.flagEndStream, Http2.Properties.WellFormed, SendRules,
                Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
                Bool.false_eq_true, ↓reduceIte, add_zero, List.nil_append, List.append_nil,
                List.length_append, hp5, spanOf_eq, List.length_map] at hfe hv hwf hsr
              change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
              rw [hsv] at hv
              simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
              have hf6 := ((flags_headers flags.val hfl false true).mpr (by simpa using hfe)).1
              refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
                { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                  lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
                  minLen := by simp [paddedN, fixedN, hb3, hq], flagsMask := by simpa [definedN] using hf6 }
          · simp only [hin, ↓reduceIte]
            intro hS
            exact hin hS.spansIn.1
        · have hq' : (true = bitN flags.val 5) = False := by simp at hq; rw [hq]; simp
          simp only [hq', ↓reduceIte]
          intro hS
          have hf := hS.flagsEq
          simp only [meaning, Http2.Frame.flagBits, Option.map_none, Option.map_some, Http2.flagIf,
            Http2.flagPadded, Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
          have := (flags_headers flags.val hfl false true).mpr (by simpa using hf)
          exact hq this.2.2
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
            have hps := (padSend_iff _).mp hsr.2.1
            omega
          · simp only [hl, ↓reduceIte]
            by_cases hz : (bytesOf sp st).any (fun b => b != 0#u8) = true
            · simp only [hz, ↓reduceIte]
              intro hS
              have hsr := hS.sendRules
              simp only [meaning, SendRules, Option.map_some, spanOf_eq] at hsr
              have hps := (padSend_iff _).mp hsr.2.1
              have := (any_ne_iff _).mpr hps.2
              rw [hz] at this
              cases this
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              have hzs := (any_ne_iff _).mp (by simpa using hz)
              by_cases hq : bitN flags.val 5 = true
              · have hq' : (true = bitN flags.val 5) = True := by rw [hq]; simp
                simp only [hq', ↓reduceIte]
                by_cases hin : Inside frag st
                · simp only [hin, ↓reduceIte]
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
                    have hp := (hdrOk_iff _ _ _ _ (by omega) hfl).mp hh
                    have hfe := (flags_headers flags.val hfl true true).mp ⟨by simpa [definedN] using hp.flagsMask, hb, hq⟩
                    simp only [↓reduceIte, Bool.false_eq_true, zero_add] at hfe
                    refine ⟨{ spansIn := by simp [SpansIn, hin, hip],
                              flagsEq := by
                                simp only [meaning, Http2.Frame.flagBits, Http2.flagIf, Http2.flagPriority,
                                  Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                                  Option.map_some, Option.isSome_some, ↓reduceIte]
                                exact hfe,
                              streamEq := rfl,
                              headerValid := by
                                simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                                  Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                                  Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                                  Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                                  Option.map_some, Option.isSome_some, ↓reduceIte, spanOf_eq]
                                change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true
                                rw [hsv]; simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                                exact ⟨⟨hp.lenLe, hp.streamLe⟩, by rw [← hfe]; simpa [definedN] using hp.flagsMask⟩,
                              wellFormed := by
                                simp only [meaning, Http2.Properties.WellFormed, Http2.Properties.PadOk, Option.map_some, spanOf_eq]
                                exact ⟨by have := hp.streamLe; omega, by simp; omega, by simp [dep_ok d]⟩,
                              sendRules := by
                                simp only [meaning, SendRules, Option.map_some, spanOf_eq, dep_rules d]
                                exact ⟨by have := hp.streamOk; simpa [streamOkN] using this,
                                  (padSend_iff _).mpr ⟨by omega, hzs⟩, trivial⟩ },
                      by simp [meaning, Http2.Frame.payload, Http2.padPrefix, Http2.padSuffix, spanOf_eq,
                          octs_u8, oct_u8, dep_bytes],
                      by simp only [meaning, Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
                          Http2.FrameType.toNat, Http2.Frame.flagBits, Http2.Frame.streamId,
                          Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                          Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                          Option.map_some, Option.isSome_some, ↓reduceIte, spanOf_eq, mkFrameHeader,
                          ← hLe, ← hfe]⟩
                  · simp only [hh, ↓reduceIte]
                    intro hS
                    apply hh
                    have hfe := hS.flagsEq
                    have hv := hS.headerValid
                    have hwf := hS.wellFormed
                    have hsr := hS.sendRules
                    simp only [meaning, Http2.Frame.flagBits, Http2.Frame.streamId, Http2.Frame.header,
                      Http2.Frame.payload, Http2.Frame.frameType, Http2.FrameType.toNat,
                      Http2.padPrefix, Http2.padSuffix, Http2.flagIf, Http2.flagPriority,
                      Http2.flagPadded, Http2.flagEndHeaders, Http2.flagEndStream,
                      Http2.Properties.WellFormed, SendRules, Option.map_some, Option.isSome_some,
                      ↓reduceIte, spanOf_eq] at hfe hv hwf hsr
                    change Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader _ _ _ _) = true at hv
                    rw [hsv] at hv
                    simp only [hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
                    have hf6 := ((flags_headers flags.val hfl true true).mpr (by simpa using hfe)).1
                    refine (hdrOk_iff _ _ _ _ (by omega) hfl).mpr
                      { streamLe := by omega, streamOk := by simp [streamOkN, hsr.1],
                        lengthOk := by simp [lengthOkN], lenLe := hv.1.1,
                        minLen := by simp [paddedN, hb], flagsMask := by simpa [definedN] using hf6 }
                · simp only [hin, ↓reduceIte]
                  intro hS
                  exact hin hS.spansIn.1
              · have hq' : (true = bitN flags.val 5) = False := by
                  cases h5 : bitN flags.val 5 <;> simp_all
                simp only [hq', ↓reduceIte]
                intro hS
                have hf := hS.flagsEq
                simp only [meaning, Http2.Frame.flagBits, Option.map_some, Http2.flagIf, Http2.flagPadded,
                  Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
                have := (flags_headers flags.val hfl true true).mpr (by simpa using hf)
                exact hq this.2.2
        · simp only [hip, ↓reduceIte]
          intro hS
          exact hip (hS.spansIn.2 sp rfl)
      · have hb' : (true = bitN flags.val 3) = False := by simp at hb; rw [hb]; simp
        simp only [hb', ↓reduceIte]
        intro hS
        have hf := hS.flagsEq
        simp only [meaning, Http2.Frame.flagBits, Option.map_some, Http2.flagIf, Http2.flagPadded,
          Http2.flagEndHeaders, Http2.flagPriority, Http2.flagEndStream] at hf
        have := (flags_headers flags.val hfl true true).mpr (by simpa using hf)
        exact hb this.2.1

/-! ## Every frame -/

/-- `Frame::emitter`'s layout against the spec's sender, for every frame. -/
theorem write_rfc (role : http2.Role) (f : http2.Frame) (st : List U8) :
    match writeN role f st with
    | some (kind, fb, c, padb) => Sendable role st f ∧ octs (fb ++ c ++ padb) = (meaning st f).payload ∧
        mkFrameHeader (fb.length + c.length + padb.length) kind f.flags.val f.stream.val =
          (meaning st f).header
    | none => ¬ Sendable role st f := by
  cases f with | mk stream flags payload =>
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
