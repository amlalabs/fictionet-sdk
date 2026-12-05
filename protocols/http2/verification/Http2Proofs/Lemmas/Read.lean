import Http2Proofs.Lemmas.Op
import Http2Proofs.Lemmas.Emit
import Http2.Facts.Connection
import Http2.Facts.Wire

/-! # What the reader decides about one frame, against RFC 9113

`rustRead` is what the translated reader comes to on one frame
(`op_frame`). Here it is set against `Http2ProtoSpec` and
`Http2Connection`: a frame it gives is the meaning the spec decodes, and a
refusal is one the RFC allows (`Permitted`). -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

variable {mx : U32} {fm : Nat}

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

@[simp] theorem mk_bv_toNat (b : U8) : (⟨b.bv⟩ : UInt8).toNat = b.val := rfl

theorem bit_eq (n i : Nat) : Http2.bit n i = bitN n i := by
  unfold Http2.bit bitN
  cases h : n / 2 ^ i % 2 == 1 <;> simp_all

/-! ## The header -/

/-- The spec's header for the nine header octets `h9`: the fields the
reader keeps, and the reserved bit, which it drops. -/
def specHdr (h9 : List U8) : Http2.FrameHeader :=
  ⟨(hdrOf h9).length.val, (hdrOf h9).kind.val, (hdrOf h9).flags.val,
    decide (128 ≤ (h9.getD 5 0#u8).val), (hdrOf h9).stream.val⟩

theorem parse_hdr (a0 a1 a2 a3 a4 a5 a6 a7 a8 : U8) (r : List U8) :
    Http2.parseHeader (octs ([a0, a1, a2, a3, a4, a5, a6, a7, a8] ++ r)) =
      some (specHdr [a0, a1, a2, a3, a4, a5, a6, a7, a8], octs r) := by
  have := u8_lt a0; have := u8_lt a1; have := u8_lt a2
  have := u8_lt a5; have := u8_lt a6; have := u8_lt a7; have := u8_lt a8
  simp only [List.cons_append, List.nil_append, List.map_cons, Http2.parseHeader, specHdr, hdrOf,
    Option.some.injEq, Prod.mk.injEq, and_true]
  simp only [Http2.beNat, List.foldl_cons, List.foldl_nil, mk_bv_toNat, u32_val, Nat.zero_mul,
    Nat.zero_add, List.getD_cons_succ, List.getD_cons_zero, ge_iff_le]
  congr 1
  · omega
  · omega

theorem specHdr_length (h9 : List U8) : (specHdr h9).length = (hdrOf h9).length.val := rfl
theorem specHdr_type (h9 : List U8) : (specHdr h9).type = (hdrOf h9).kind.val := rfl
theorem specHdr_flags (h9 : List U8) : (specHdr h9).flags = (hdrOf h9).flags.val := rfl
theorem specHdr_stream (h9 : List U8) : (specHdr h9).streamId = (hdrOf h9).stream.val := rfl

theorem hdr_length_lt (h9 : List U8) (h : h9.length = 9) : (hdrOf h9).length.val < 2 ^ 24 := by
  match h9, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    have := u8_lt a0; have := u8_lt a1; have := u8_lt a2
    simp only [hdrOf, u32_val]
    omega

theorem hdr_stream_lt (h9 : List U8) (h : h9.length = 9) : (hdrOf h9).stream.val < 2 ^ 31 := by
  match h9, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    simp only [hdrOf, u32_val]
    omega

/-! ## The rules one frame breaks by itself -/

/-- The rules on the content of a received frame `f` that §6.5.2, §6.6 and
§6.9 state, as `Http2.receiveViolationsAt` lists them for the connection
state `c`: the values of the settings of a SETTINGS frame without ACK, the
promised identifier of a PUSH_PROMISE, the increment of a WINDOW_UPDATE. -/
def frameContent (c : Http2.Conn) : Http2.Frame → List Http2.Violation
  | .settings false ps => Http2.settingsViolations c ps
  | .pushPromise _ _ _ promised _ => Http2.pushViolations c promised
  | .windowUpdate s inc => Http2.windowUpdateViolations c s inc
  | _ => []

/-- The scope rule of `Http2.DecodeAllowed` and `Http2.ReadAllowed` for a
reported violation `v` among the violations `vs`: a stream error only when
none of `vs` is a required connection error. -/
def ScopeOk (vs : List Http2.Violation) (v : Http2.Violation) : Prop :=
  v.scope ≠ .connection → ∀ w ∈ vs, w.mandatory = true → w.scope ≠ .connection

/-- A refusal the RFC allows on the complete frame `h`, `p`, by a receiver
whose SETTINGS_MAX_FRAME_SIZE is `m`: a violation `v` of the refusal's code
that is a report `Http2.DecodeAllowed` permits (a size, layout or padding
rule of §4.2 and §6, under the spec's scope rule); or a rule of
`Http2.streamIdViolations` (§6.1 to §6.10, each a required connection
error); or, on a frame `Http2.DecodeAllowed` decodes, a required rule on its
content (§6.5.2, §6.6, §6.9) broken in every connection state, under the
same scope rule. -/
def Permitted (m : Nat) (e : http2.Error) (h : Http2.FrameHeader) (p : Http2.Bytes) : Prop :=
  ∃ v : Http2.Violation, codeOf e = some v.code ∧
    (Http2.DecodeAllowed m h p (.error v) ∨ v ∈ Http2.streamIdViolations h ∨
      ∃ f, Http2.DecodeAllowed m h p (.ok f) ∧ v.mandatory = true ∧
        ∀ c : Http2.Conn, v ∈ frameContent c f ∧ ScopeOk (frameContent c f) v)

/-- A refusal a size, layout or padding rule of the frame backs, at the
limit `m`. -/
def FrameBacked (m : Nat) (e : http2.Error) (h : Http2.FrameHeader) (p : Http2.Bytes) : Prop :=
  ∃ v ∈ Http2.frameViolations m h p, codeOf e = some v.code

theorem backed_frame {m : Nat} {e : http2.Error} {h : Http2.FrameHeader} {p : Http2.Bytes}
    (v : Http2.Violation) (hv : v ∈ Http2.frameViolations m h p)
    (hc : codeOf e = some v.code) : FrameBacked m e h p :=
  ⟨v, hv, hc⟩

theorem permitted_stream {m : Nat} {e : http2.Error} {h : Http2.FrameHeader} {p : Http2.Bytes}
    (v : Http2.Violation) (hv : v ∈ Http2.streamIdViolations h)
    (hc : codeOf e = some v.code) : Permitted m e h p :=
  ⟨v, hc, Or.inr (Or.inl hv)⟩

theorem decodeAllowed_error {m : Nat} {h : Http2.FrameHeader} {p : Http2.Bytes}
    {v : Http2.Violation} (hv : v ∈ Http2.frameViolations m h p)
    (hs : ScopeOk (Http2.frameViolations m h p) v) : Http2.DecodeAllowed m h p (.error v) := by
  simp only [Http2.DecodeAllowed]
  exact ⟨hv, hs⟩

theorem decodeAllowed_ok {m : Nat} {h : Http2.FrameHeader} {p : Http2.Bytes} {f : Http2.Frame}
    (hl : h.length ≤ m) (hd : Http2.decodeFrame h p = some f) :
    Http2.DecodeAllowed m h p (.ok f) := by
  simp only [Http2.DecodeAllowed]
  exact ⟨hl, hd⟩

theorem padLengthOf_lt (p : Http2.Bytes) : Http2.padLengthOf p < 256 := by
  unfold Http2.padLengthOf
  exact UInt8.toNat_lt _

/-- §4.2: of two violations of a frame of the length it declares, one a
required connection error and one not a connection error, both have the
code FRAME_SIZE_ERROR, when the limit is at least 256 (so no frame over it
has padding as long as itself). -/
theorem frame_codes (m : Nat) (hm : 256 ≤ m) (h : Http2.FrameHeader) (p : Http2.Bytes)
    (hl : p.length = h.length) (v w : Http2.Violation) (hv : v ∈ Http2.frameViolations m h p)
    (hw : w ∈ Http2.frameViolations m h p) (hvs : v.scope ≠ .connection)
    (hwm : w.mandatory = true) (hws : w.scope = .connection) : w.code = v.code := by
  have hpad := padLengthOf_lt p
  obtain ⟨l, t, f, r, s⟩ := h
  simp only at hl
  have hno : ¬ (m < l ∧ l ≤ Http2.padLengthOf p) := by omega
  unfold Http2.frameViolations Http2.structuralViolations at hv hw
  simp only [hl] at hv hw
  generalize Http2.FrameType.ofNat t = k at hv hw
  cases k <;>
    simp only [Http2.padViolations, Http2.sizeViolation, Http2.sizeScope, Http2.Violation.conn,
      Http2.Violation.mayConn, List.mem_append, hl] at hv hw
  all_goals (split_ifs at hv hw <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false, false_or] at hv hw <;> aesop)

/-- A refusal a size, layout or padding rule backs is a report
`Http2.DecodeAllowed` permits, under its scope rule, when the limit is at
least 256. -/
theorem frame_permitted {m : Nat} {e : http2.Error} {h : Http2.FrameHeader} {p : Http2.Bytes}
    (hm : 256 ≤ m) (hl : p.length = h.length) (hb : FrameBacked m e h p) : Permitted m e h p := by
  obtain ⟨v, hv, hc⟩ := hb
  by_cases hs : v.scope = .connection
  · exact ⟨v, hc, Or.inl (decodeAllowed_error hv (fun h' => absurd hs h'))⟩
  by_cases hall : ∀ w ∈ Http2.frameViolations m h p, w.mandatory = true → w.scope ≠ .connection
  · exact ⟨v, hc, Or.inl (decodeAllowed_error hv (fun _ => hall))⟩
  · simp only [not_forall, Classical.not_imp, not_not] at hall
    obtain ⟨w, hw, hwm, hws⟩ := hall
    refine ⟨w, ?_, Or.inl (decodeAllowed_error hw (fun h' => absurd hws h'))⟩
    rw [hc, frame_codes m hm h p hl v w hv hw hs hwm hws]

/-- §6.5.2: a setting `faultOf` refuses breaks, for either role, one
required connection error of the refusal's code. -/
theorem faultOf_conn (i v : Nat) (e : http2.Error) (he : faultOf i v = some e) :
    ∃ w : Http2.Violation, codeOf e = some w.code ∧ w.scope = .connection ∧
      w.mandatory = true ∧ ∀ role, w ∈ Http2.settingValueViolations role ⟨i, v⟩ := by
  unfold faultOf at he
  by_cases h2 : i = 2
  · subst h2
    by_cases hv : 1 < v
    · simp only [hv, and_self, ↓reduceIte, Option.some.injEq] at he
      subst he
      refine ⟨⟨.enablePushValue, .connection, .protocolError, true⟩, rfl, rfl, rfl, fun role => ?_⟩
      unfold Http2.settingValueViolations
      simp only [Http2.SettingId.ofNat]
      simp only [hv, ↓reduceIte]
      simp [Http2.Violation.conn]
    · simp [hv] at he
  · by_cases h4 : i = 4
    · subst h4
      by_cases hv : 2147483647 < v
      · simp only [h2, false_and, ↓reduceIte, hv, and_self, Option.some.injEq] at he
        subst he
        refine ⟨⟨.initialWindowSizeValue, .connection, .flowControlError, true⟩, rfl, rfl, rfl,
          fun role => ?_⟩
        unfold Http2.settingValueViolations
        simp only [Http2.SettingId.ofNat]
        simp only [Http2.maxWindow, show v > 2 ^ 31 - 1 by omega, ↓reduceIte]
        simp [Http2.Violation.conn]
      · simp [hv] at he
    · by_cases h5 : i = 5
      · subst h5
        by_cases hv : v < 16384 ∨ 16777215 < v
        · simp only [h2, h4, false_and, ↓reduceIte, hv, and_self, Option.some.injEq] at he
          subst he
          refine ⟨⟨.maxFrameSizeValue, .connection, .protocolError, true⟩, rfl, rfl, rfl,
            fun role => ?_⟩
          unfold Http2.settingValueViolations
          simp only [Http2.SettingId.ofNat]
          rcases hv with hv | hv
          · simp [Http2.minMaxFrameSize, Http2.maxMaxFrameSize, Http2.Violation.conn, hv]
          · simp [Http2.minMaxFrameSize, Http2.maxMaxFrameSize, Http2.Violation.conn, hv]
        · simp [hv] at he
      · simp [h2, h4, h5] at he

theorem mem_structural {m : Nat} {h : Http2.FrameHeader} {p : Http2.Bytes} {v : Http2.Violation}
    (hv : v ∈ Http2.structuralViolations h p) : v ∈ Http2.frameViolations m h p := by
  simp [Http2.frameViolations, hv]

/-! ## Refusals from the header -/

theorem stream_rfc (h : Http2.FrameHeader) (p : Http2.Bytes)
    (hs : streamOkN h.type h.streamId = false) : Permitted fm .Stream h p := by
  have hk : h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 4 ∨ h.type = 5 ∨
      h.type = 6 ∨ h.type = 7 ∨ h.type = 8 ∨ h.type = 9 ∨ 10 ≤ h.type := by omega
  have conn_code : ∀ r, (Http2.Violation.conn r .protocolError).code = .protocolError := fun _ => rfl
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  all_goals first
    | (have h0 : h.streamId = 0 := by
         simp [streamOkN, hk] at hs; omega
       refine permitted_stream (.conn .streamIdZero .protocolError) ?_ rfl
       simp [Http2.streamIdViolations, hk, h0, Http2.FrameType.ofNat])
    | (have h0 : h.streamId ≠ 0 := by
         simp [streamOkN, hk] at hs; omega
       refine permitted_stream (.conn .streamIdNonZero .protocolError) ?_ rfl
       simp [Http2.streamIdViolations, hk, h0, Http2.FrameType.ofNat])
    | (exfalso
       simp [streamOkN, hk] at hs
       done)
    | (exfalso
       have h1 : ¬ (h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 5 ∨ h.type = 9) := by
         omega
       have h2 : ¬ (h.type = 4 ∨ h.type = 6 ∨ h.type = 7) := by omega
       simp only [streamOkN, h1, h2, ↓reduceIte] at hs
       simp at hs)

/-- The flags a header sets, on numbers. -/
theorem hdr_padded (h : Http2.FrameHeader) : h.padded = bitN h.flags 3 := bit_eq _ _
theorem hdr_prio (h : Http2.FrameHeader) : h.priorityFlag = bitN h.flags 5 := bit_eq _ _
theorem hdr_ack (h : Http2.FrameHeader) : h.ack = bitN h.flags 0 := bit_eq _ _
theorem hdr_endStream (h : Http2.FrameHeader) : h.endStream = bitN h.flags 0 := bit_eq _ _
theorem hdr_endHeaders (h : Http2.FrameHeader) : h.endHeaders = bitN h.flags 2 := bit_eq _ _

theorem sizeV_code (r : Http2.Rule) (t : Http2.FrameType) (s : Nat) :
    (Http2.sizeViolation r t s).code = .frameSizeError := rfl

/-- §4.2, §6: a header `FrameHeader::fields` refuses for its length breaks a
size rule of the frame, whatever its payload. -/
theorem length_rfc (h : Http2.FrameHeader) (p : Http2.Bytes) (hl : p.length = h.length)
    (hlen : lengthOkN h.type h.flags h.length = false ∨
      h.length < (if paddedN h.type h.flags then 1 else fixedN h.type h.flags)) :
    FrameBacked fm .Length h p := by
  obtain ⟨l, t, f, r, s⟩ := h
  simp only at hl hlen ⊢
  have hk : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · -- DATA
    subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine backed_frame (Http2.sizeViolation .padLengthMissing .data s) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded, hp,
        hl, h0]
    · exfalso; simp [lengthOkN, paddedN, fixedN, hp] at hlen
  · -- HEADERS
    subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine backed_frame (Http2.sizeViolation .padLengthMissing .headers s) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded, hp,
        hl, h0]
    · have h5 : l < (if bitN f 5 = true then 5 else 0) := by
        simpa [lengthOkN, paddedN, fixedN, hp] using hlen
      refine backed_frame (Http2.sizeViolation .tooSmall .headers s) (mem_structural ?_) rfl
      simp only [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations,
        hdr_padded, hdr_prio, hp, Bool.false_eq_true, ↓reduceIte, hl]
      simp [h5]
  · -- PRIORITY
    subst hk
    have h5 : l ≠ 5 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (Http2.sizeViolation .priorityLength .priority s) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h5]
  · -- RST_STREAM
    subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (.conn .rstStreamLength .frameSizeError) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h4]
  · -- SETTINGS
    subst hk
    by_cases ha : bitN f 0 = true
    · have h0 : l ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine backed_frame (.conn .settingsAckLength .frameSizeError) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_ack, ha, hl, h0]
    · have h6 : l % 6 ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine backed_frame (.conn .settingsLength .frameSizeError) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_ack, ha, hl, h6]
  · -- PUSH_PROMISE
    subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine backed_frame (Http2.sizeViolation .padLengthMissing .pushPromise s)
        (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded, hp,
        hl, h0]
    · have h4 : l < 4 := by simpa [lengthOkN, paddedN, fixedN, hp] using hlen
      refine backed_frame (Http2.sizeViolation .tooSmall .pushPromise s) (mem_structural ?_) rfl
      simp only [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations,
        hdr_padded, hp, Bool.false_eq_true, ↓reduceIte, hl]
      simp [h4]
  · -- PING
    subst hk
    have h8 : l ≠ 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (.conn .pingLength .frameSizeError) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h8]
  · -- GOAWAY
    subst hk
    have h8 : l < 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (Http2.sizeViolation .tooSmall .goaway s) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h8]
  · -- WINDOW_UPDATE
    subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (.conn .windowUpdateLength .frameSizeError) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h4]
  · -- CONTINUATION
    subst hk
    exfalso; simp [lengthOkN, fixedN, paddedN] at hlen
  · exfalso
    have : ¬ t = 2 := by omega
    have : ¬ (t = 3 ∨ t = 8) := by omega
    have : ¬ t = 4 := by omega
    have : ¬ t = 6 := by omega
    have : ¬ t = 7 := by omega
    have : ¬ (t = 0 ∨ t = 1 ∨ t = 5) := by omega
    have : ¬ t = 0 := by omega
    have : ¬ t = 1 := by omega
    have : ¬ (t = 3 ∨ t = 8) := by omega
    have : ¬ t = 5 := by omega
    have : ¬ (t = 6 ∨ t = 7) := by omega
    simp [lengthOkN, fixedN, paddedN, *] at hlen

theorem headD_octs (p : List U8) : (((octs p).headD 0 : UInt8)).toNat = (p.headD 0#u8).val := by
  cases p <;> rfl

/-- §6.1, §6.2, §6.6: a Pad Length octet `pad_fault` refuses breaks a
padding rule of the frame. -/
theorem pad_rfc (h : Http2.FrameHeader) (p : Http2.Bytes) (hl : p.length = h.length)
    (h1 : 1 ≤ h.length) (hpd : paddedN h.type h.flags = true) (e : http2.Error)
    (hpf : padFaultN h.length (fixedN h.type h.flags) (Http2.padLengthOf p) = some e) :
    FrameBacked fm e h p := by
  obtain ⟨l, t, f, r, s⟩ := h
  simp only at hl h1 hpd hpf ⊢
  have hk : t = 0 ∨ t = 1 ∨ t = 5 := by simp [paddedN] at hpd; omega
  have hb : bitN f 3 = true := by simp [paddedN] at hpd; exact hpd.2
  have hn : ¬ l = 0 := by omega
  unfold padFaultN at hpf
  by_cases hp1 : l ≤ Http2.padLengthOf p
  · simp only [hp1, ↓reduceIte, Option.some.injEq] at hpf
    subst hpf
    refine backed_frame (.conn .padTooLong .protocolError) (mem_structural ?_) rfl
    rcases hk with hk | hk | hk <;> subst hk <;>
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded,
        hb, hl, hp1, hn]
  · simp only [hp1, ↓reduceIte] at hpf
    by_cases hp2 : l - Http2.padLengthOf p < fixedN t f
    · simp only [hp2, ↓reduceIte, Option.some.injEq] at hpf
      subst hpf
      rcases hk with hk | hk | hk <;> subst hk
      · refine backed_frame (Http2.sizeViolation .tooSmall .data s) (mem_structural ?_) rfl
        have : l < 1 + 0 + Http2.padLengthOf p := by simp [fixedN, paddedN, hb] at hp2; omega
        simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded,
          hb, hl, hp1, this, hn]
      · refine backed_frame (Http2.sizeViolation .tooSmall .headers s) (mem_structural ?_) rfl
        have : l < 1 + (if Http2.FrameHeader.priorityFlag ⟨l, 1, f, r, s⟩ then 5 else 0) +
            Http2.padLengthOf p := by
          rw [hdr_prio]; simp only at hp2 ⊢
          by_cases h5 : bitN f 5 = true <;> simp [fixedN, paddedN, hb, h5] at hp2 ⊢ <;> omega
        simp only [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations,
          hdr_padded, hb, ↓reduceIte, Bool.false_eq_true, hl]
        simp [hp1, this, hn]
      · refine backed_frame (Http2.sizeViolation .tooSmall .pushPromise s) (mem_structural ?_) rfl
        have : l < 1 + 4 + Http2.padLengthOf p := by simp [fixedN, paddedN, hb] at hp2; omega
        simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded,
          hb, hl, hp1, this, hn]
    · simp [hp2] at hpf

/-! ## The meaning of a frame the reader gives -/

/-- The octets a span names, counted from the first octet `fr` of the
frame. -/
def spanOf (fr : List U8) (s : fictionet_codec.parse.Span) : Http2.Bytes :=
  octs ((fr.drop s.start.val).take (s.«end».val - s.start.val))

/-- The priority fields of a `Dependency`: the Exclusive bit and Stream
Dependency in its four node octets, and the Weight. -/
def depMeaning (d : http2.Dependency) : Http2.Priority :=
  ⟨decide (2 ^ 31 ≤ Wire.beNat d.node.val), Wire.beNat d.node.val % 2 ^ 31, d.weight.val⟩

/-- The spec's frame for a frame the reader gives, whose spans count from
the first octet `fr` of the frame. The settings of a SETTINGS frame are the
octets its list's span names, read as §6.5.1 lays them out. -/
def meaning (fr : List U8) (f : http2.Frame) : Http2.Frame :=
  let s := f.stream.val
  let fl := f.flags.val
  match f.payload with
  | .Data d pad => .data s (bitN fl 0) (pad.map (spanOf fr)) (spanOf fr d)
  | .Headers frag pri pad =>
    .headers s (bitN fl 0) (bitN fl 2) (pad.map (spanOf fr)) (pri.map depMeaning) (spanOf fr frag)
  | .Priority d => .priority s (depMeaning d)
  | .Reset code => .rstStream s (Http2.ErrorCode.ofNat code.val)
  | .Settings l => .settings (bitN fl 0) (Http2.decodeSettings (spanOf fr l.span))
  | .PushPromise pr frag pad => .pushPromise s (bitN fl 2) (pad.map (spanOf fr)) pr.val (spanOf fr frag)
  | .Ping a => .ping (bitN fl 0) (octs a.val)
  | .GoAway last code dbg => .goaway last.val (Http2.ErrorCode.ofNat code.val) (spanOf fr dbg)
  | .WindowUpdate inc => .windowUpdate s inc.val
  | .Continuation frag => .continuation s (bitN fl 2) (spanOf fr frag)
  | .Unknown k b => .unknown k.val fl s (spanOf fr b)

theorem span_eq (h9 p : List U8) (h9l : h9.length = 9) (a b : Nat) (ha : 9 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 9 + 16777215 + 16777215) :
    spanOf (h9 ++ p) ⟨uz a, uz b⟩ = octs ((p.drop (a - 9)).take (b - a)) := by
  have := max_big
  simp only [spanOf, uz_val_of a (by omega), uz_val_of b (by omega)]
  congr 2
  rw [show a = 9 + (a - 9) by omega, ← List.drop_drop]
  rw [show (h9 ++ p).drop 9 = p by rw [← h9l]; exact List.drop_left]
  congr 1
  omega

theorem ping_bytes (l : List U8) (h : l.length = 8) :
    (core.num.U64.to_be_bytes (u64 (Wire.beNat l))).val = l := by
  have hlt := Wire.beNat_lt l
  rw [h] at hlt
  have hv : (u64 (Wire.beNat l)).val = Wire.beNat l := by
    rw [u64_val]; exact Nat.mod_eq_of_lt (by simpa using hlt)
  have number : Wire.beNat (core.num.U64.to_be_bytes (u64 (Wire.beNat l))).val = Wire.beNat l := by
    rw [← CodecMeaning.u64_from_be_bytes, Pz.be64_from_to, hv]
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes (u64 (Wire.beNat l))).val
  have size : (core.num.U64.to_be_bytes (u64 (Wire.beNat l))).val.length = 8 := by simp
  rw [size, number] at bytes
  rw [← bytes]
  have := Wire.beBytes_beNat l
  rw [h] at this
  exact this

theorem node_beNat (n : Nat) : Wire.beNat (core.num.U32.to_be_bytes (u32 n)).val = n % 2 ^ 32 := by
  have := Wire.beNat_beBytes 4 (u32 n).val
  rw [CodecMeaning.u32_to_be_bytes, this, u32_val]
  have h4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [h4, Nat.mod_mod]

/-- What `rustRead` passes on the way to a frame. -/
theorem rustRead_frame {h9 p : List U8} {f : http2.Frame} (hr : rustRead mx h9 p = .frame f) :
    ∃ w pad fv B, fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
        (hdrOf h9).stream.val = .Ok w ∧
      beginBodyC (afterFields mx h9 w pad fv) = .ok B ∧ bodyOutcome B (p.drop w) = .frame f ∧
      ((paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = true ∧ pad = (p.headD 0#u8).val ∧
          padFaultN (hdrOf h9).length.val w pad = none ∧ fv = Wire.beNat ((p.drop 1).take (w - 1))) ∨
        (paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = false ∧ pad = 0 ∧
          fv = Wire.beNat (p.take w))) := by
  unfold rustRead at hr
  split at hr
  · cases hr
  · rename_i w hw
    by_cases pd : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = true
    · simp only [pd, ↓reduceIte] at hr
      split at hr
      · cases hr
      · rename_i hpf
        split at hr
        · cases hr
        · rename_i B hB
          refine ⟨w, _, _, B, hw, hB, ?_, Or.inl ⟨pd, rfl, hpf, rfl⟩⟩
          cases hbo : bodyOutcome B (p.drop w) <;> rw [hbo] at hr <;> simp [Outcome.after] at hr
          rw [hr]
    · have pd' : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = false := by simpa using pd
      simp only [pd', Bool.false_eq_true, ↓reduceIte] at hr
      split at hr
      · cases hr
      · rename_i B hB
        refine ⟨w, _, _, B, hw, hB, ?_, Or.inr ⟨pd', rfl, rfl⟩⟩
        cases hbo : bodyOutcome B (p.drop w) <;> rw [hbo] at hr <;> simp [Outcome.after] at hr
        rw [hr]

theorem bodyOutcome_frame {B : Cfg} {q : List U8} {f : http2.Frame} (h : bodyOutcome B q = .frame f) :
    f = frameOf B ∧ (B.seen.kind.val = 4 → firstFault (q.take B.left) 0 = none) ∧
      firstNonzero (q.drop B.left) = none := by
  unfold bodyOutcome at h
  split at h
  · cases h
  · rename_i hff
    split at h
    · cases h
    · rename_i hz
      simp only [Outcome.frame.injEq] at h
      refine ⟨h.symm, fun hk => ?_, hz⟩
      simpa [hk] using hff

theorem beNat_octs (l : List U8) : Http2.beNat (octs l) = Wire.beNat l := wire_beNat l

theorem dep_eq (X : List U8) (hX : X.length = 5) :
    depMeaning (depOf (Wire.beNat X)) = Http2.decodePriority (octs X) := by
  match X, hX with
  | [a, b, c, d, e], _ =>
    have := u8_lt a; have := u8_lt b; have := u8_lt c; have := u8_lt d; have := u8_lt e
    have hn : Wire.beNat [a, b, c, d, e] / 256 % 2 ^ 32 = Wire.beNat [a, b, c, d] := by
      simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
      omega
    have hw : Wire.beNat [a, b, c, d, e] % 2 ^ 8 = e.val := by
      simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
      omega
    simp only [depMeaning, depOf, node_beNat, hn, u8_val, hw]
    have h4 : Http2.beNat ((octs [a, b, c, d, e]).take 4) = Wire.beNat [a, b, c, d] := by
      rw [← beNat_octs]; rfl
    have h1 : Http2.beNat (((octs [a, b, c, d, e]).drop 4).take 1) = e.val := by
      simp [Http2.beNat]
    simp only [Http2.decodePriority, h4, h1, ge_iff_le]

theorem goaway_last (X : List U8) (hX : X.length = 8) :
    (u32 (Wire.beNat X / 2 ^ 32 % 2 ^ 31)).val = Http2.beNat ((octs X).take 4) % 2 ^ 31 := by
  match X, hX with
  | [a, b, c, d, e, f, g, h], _ =>
    have := u8_lt a; have := u8_lt b; have := u8_lt c; have := u8_lt d
    have := u8_lt e; have := u8_lt f; have := u8_lt g; have := u8_lt h
    simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, Http2.beNat,
      Wire.beNat, List.foldl_cons, List.foldl_nil, mk_bv_toNat, u32_val]
    omega

theorem goaway_code (X : List U8) (hX : X.length = 8) :
    (u32 (Wire.beNat X)).val = Http2.beNat (((octs X).drop 4).take 4) := by
  match X, hX with
  | [a, b, c, d, e, f, g, h], _ =>
    have := u8_lt a; have := u8_lt b; have := u8_lt c; have := u8_lt d
    have := u8_lt e; have := u8_lt f; have := u8_lt g; have := u8_lt h
    simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, Http2.beNat,
      Wire.beNat, List.foldl_cons, List.foldl_nil, mk_bv_toNat, u32_val]
    omega

theorem four_val (X : List U8) (hX : X.length = 4) :
    (u32 (Wire.beNat X)).val = Http2.beNat (octs X) := by
  rw [beNat_octs, u32_val]
  have := Wire.beNat_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt (by simpa using this)

theorem four_mod (X : List U8) :
    (u32 (Wire.beNat X % 2 ^ 31)).val = Http2.beNat (octs X) % 2 ^ 31 := by
  rw [beNat_octs, u32_val]
  exact Nat.mod_eq_of_lt (by omega)

theorem take_all {α : Type} (l : List α) (n : Nat) (h : l.length ≤ n) : l.take n = l :=
  List.take_of_length_le h

theorem padFaultN_ok {len w pl : Nat} (h : padFaultN len w pl = none) : pl < len ∧ w ≤ len - pl := by
  unfold padFaultN at h
  split_ifs at h with h1 h2
  exact ⟨by omega, by omega⟩

/-- The padded part of a payload, as `splitPadded` cuts it. -/
theorem split_padded (p : List U8) (pad : Nat) (hp : (p.headD 0#u8).val = pad) (hl : pad < p.length) :
    Http2.splitPadded true (octs p) =
      (octs ((p.drop 1).take (p.length - 1 - pad)), some (octs ((p.drop (p.length - pad)).take pad))) := by
  have hpl : Http2.padLengthOf (octs p) = pad := by rw [Http2.padLengthOf, headD_octs, hp]
  simp only [Http2.splitPadded, ↓reduceIte, hpl, List.map_drop, List.map_take, List.length_map,
    List.length_drop, List.drop_drop]
  refine Prod.ext rfl ?_
  simp only [Option.some.injEq]
  rw [take_all _ _ (by simp; omega)]
  congr 2
  omega

theorem split_unpadded (p : Http2.Bytes) : Http2.splitPadded false p = (p, none) := rfl

/-- The facts about the Pad Length octet a frame passes with. -/
def PadFacts (kind flags len w pad fv : Nat) (p : List U8) : Prop :=
  (paddedN kind flags = true ∧ pad = (p.headD 0#u8).val ∧ padFaultN len w pad = none ∧
      fv = Wire.beNat ((p.drop 1).take (w - 1))) ∨
    (paddedN kind flags = false ∧ pad = 0 ∧ fv = Wire.beNat (p.take w))

/-- §6: the frame the reader builds once its fields are read is the meaning
`Http2.decodeBody` gives the frame. -/
theorem decode_rfc (h9 p : List U8) (h9l : h9.length = 9)
    (hpl : p.length = (hdrOf h9).length.val) (w pad fv : Nat) (pl : http2.Payload)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Ok w)
    (hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p)
    (hpay : payloadOf (afterFields mx h9 w pad fv) (9 + w) (9 + (hdrOf h9).length.val - pad)
      (9 + (hdrOf h9).length.val) ((hdrOf h9).length.val - pad - w) = .Ok pl) :
    Http2.decodeBody (specHdr h9) (octs p) =
      meaning (h9 ++ p) ⟨(hdrOf h9).stream, (hdrOf h9).flags, pl⟩ := by
  have hmf := max_frame
  obtain ⟨hw, -, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  have hlen := hdrOf_len24 h9 h9l
  have hfx := fixedN_le (hdrOf h9).kind.val (hdrOf h9).flags.val
  have hsp := span_eq h9 p h9l
  simp only [afterFields, c0, payloadOf] at hpay
  unfold Http2.decodeBody
  simp only [specHdr, hdr_padded, hdr_prio, hdr_endStream, hdr_endHeaders, hdr_ack]
  have hk : (hdrOf h9).kind.val = 0 ∨ (hdrOf h9).kind.val = 1 ∨ (hdrOf h9).kind.val = 2 ∨ (hdrOf h9).kind.val = 3 ∨ (hdrOf h9).kind.val = 4 ∨ (hdrOf h9).kind.val = 5 ∨
      (hdrOf h9).kind.val = 6 ∨ (hdrOf h9).kind.val = 7 ∨ (hdrOf h9).kind.val = 8 ∨ (hdrOf h9).kind.val = 9 ∨ 10 ≤ (hdrOf h9).kind.val := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · -- DATA
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    rcases hpd with ⟨pd, hpv, hpf, -⟩ | ⟨pd, hpv, -⟩
    · obtain ⟨hpl1, hpl2⟩ := padFaultN_ok hpf
      have hb : bitN (hdrOf h9).flags.val 3 = true := by simpa [paddedN] using pd
      have hw1 : w = 1 := by rw [hw]; simp [fixedN, pd]
      subst hw1
      rw [hb, split_padded p pad hpv.symm (by omega)]
      simp only [pd, ↓reduceIte, Option.map_some]
      rw [hsp _ _ (by omega) (by omega) (by omega), hsp _ _ (by omega) (by omega) (by omega)]
      have e1 : 9 + (hdrOf h9).length.val - (9 + (hdrOf h9).length.val - pad) = pad := by omega
      have e2 : 9 + (hdrOf h9).length.val - pad - 9 = p.length - pad := by omega
      have e3 : 9 + (hdrOf h9).length.val - pad - (9 + 1) = p.length - 1 - pad := by omega
      simp only [e1, e2, e3, Nat.add_sub_cancel_left]
    · have hb : bitN (hdrOf h9).flags.val 3 = false := by simpa [paddedN] using pd
      subst hpv
      rw [hb, split_unpadded]
      simp only [pd, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      have hw0 : w = 0 := by rw [hw]; simp [fixedN, pd]
      subst hw0
      rw [hsp _ _ (by omega) (by omega) (by omega)]
      congr 1
      simp only [Nat.sub_self, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
      rw [take_all _ _ (by omega)]
  · -- HEADERS
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    rcases hpd with ⟨pd, hpv, hpf, hfv⟩ | ⟨pd, hpv, hfv⟩
    · obtain ⟨hpl1, hpl2⟩ := padFaultN_ok hpf
      have hb : bitN (hdrOf h9).flags.val 3 = true := by simpa [paddedN] using pd
      rw [hb, split_padded p pad hpv.symm (by omega)]
      simp only [pd, ↓reduceIte, Option.map_some]
      by_cases h5 : bitN (hdrOf h9).flags.val 5 = true
      · have hw6 : w = 6 := by rw [hw]; simp [fixedN, pd, h5]
        subst hw6
        simp only [h5, ↓reduceIte, Option.map_some]
        rw [hsp _ _ (by omega) (by omega) (by omega), hsp _ _ (by omega) (by omega) (by omega)]
        have e1 : 9 + (hdrOf h9).length.val - (9 + (hdrOf h9).length.val - pad) = pad := by omega
        have e2 : 9 + (hdrOf h9).length.val - pad - 9 = p.length - pad := by omega
        have e3 : 9 + (hdrOf h9).length.val - pad - (9 + 6) = p.length - pad - 6 := by omega
        have c5 : ((p.drop 1).take (p.length - 1 - pad)).take 5 = (p.drop 1).take 5 := by
          rw [List.take_take]; congr 1; omega
        have cd : ((p.drop 1).take (p.length - 1 - pad)).drop 5 = (p.drop 6).take (p.length - pad - 6) := by
          rw [List.drop_take, List.drop_drop]; congr 1; omega
        have hX : ((p.drop 1).take 5).length = 5 := by simp; omega
        rw [hfv, show 6 - 1 = 5 from rfl, dep_eq _ hX]
        simp only [e1, e2, e3, Nat.add_sub_cancel_left, ← List.map_take, ← List.map_drop, c5, cd]
      · have hw1 : w = 1 := by rw [hw]; simp [fixedN, pd, h5]
        subst hw1
        simp only [h5, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        rw [hsp _ _ (by omega) (by omega) (by omega), hsp _ _ (by omega) (by omega) (by omega)]
        have e1 : 9 + (hdrOf h9).length.val - (9 + (hdrOf h9).length.val - pad) = pad := by omega
        have e2 : 9 + (hdrOf h9).length.val - pad - 9 = p.length - pad := by omega
        have e3 : 9 + (hdrOf h9).length.val - pad - (9 + 1) = p.length - 1 - pad := by omega
        simp only [e1, e2, e3, Nat.add_sub_cancel_left]
    · have hb : bitN (hdrOf h9).flags.val 3 = false := by simpa [paddedN] using pd
      have hwl := hpad0 pd
      subst hpv
      rw [hb, split_unpadded]
      simp only [pd, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      by_cases h5 : bitN (hdrOf h9).flags.val 5 = true
      · have hw5 : w = 5 := by rw [hw]; simp [fixedN, pd, h5]
        subst hw5
        simp only [h5, ↓reduceIte, Option.map_some]
        rw [hsp _ _ (by omega) (by omega) (by omega)]
        have hX : (p.take 5).length = 5 := by simp; omega
        rw [hfv, dep_eq _ hX]
        simp only [Nat.sub_zero, Nat.add_sub_cancel_left, ← List.map_take, ← List.map_drop]
        have e3 : 9 + (hdrOf h9).length.val - (9 + 5) = p.length - 5 := by omega
        rw [e3, take_all (p.drop 5) _ (by simp)]
      · have hw0 : w = 0 := by rw [hw]; simp [fixedN, pd, h5]
        subst hw0
        simp only [h5, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        rw [hsp _ _ (by omega) (by omega) (by omega)]
        simp only [Nat.sub_zero, Nat.add_sub_cancel_left, Nat.sub_self, List.drop_zero]
        rw [take_all _ _ (by omega)]
  · -- PRIORITY
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 hlok ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    have hl5 : (hdrOf h9).length.val = 5 := by simpa [lengthOkN] using hlok
    rcases hpd with ⟨pd, -⟩ | ⟨-, -, hfv⟩
    · simp [paddedN] at pd
    · have hw5 : w = 5 := by rw [hw]; simp [fixedN]
      subst hw5
      rw [hfv, take_all p 5 (by omega), dep_eq p (by omega)]
  · -- RST_STREAM
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 hlok ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    have hl4 : (hdrOf h9).length.val = 4 := by simpa [lengthOkN] using hlok
    rcases hpd with ⟨pd, -⟩ | ⟨-, -, hfv⟩
    · simp [paddedN] at pd
    · have hw4 : w = 4 := by rw [hw]; simp [fixedN]
      subst hw4
      rw [hfv, take_all p 4 (by omega), four_val p (by omega)]
  · -- SETTINGS
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 hlok ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    rcases hpd with ⟨pd, -⟩ | ⟨-, hpv, -⟩
    · simp [paddedN] at pd
    · have hw0 : w = 0 := by rw [hw]; simp [fixedN]
      subst hw0; subst hpv
      rw [hsp _ _ (by omega) (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.add_sub_cancel_left, Nat.sub_self, List.drop_zero]
      rw [take_all _ _ (by omega)]
  · -- PUSH_PROMISE
    simp +decide only [hk, ↓reduceIte] at hpay
    by_cases hz : fv % 2147483648 = 0
    · simp [hz] at hpay
    rw [ite_f _ _ (show ¬ (fv % 2 ^ 31 = 0) by simpa using hz)] at hpay
    simp only [core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    rcases hpd with ⟨pd, hpv, hpf, hfv⟩ | ⟨pd, hpv, hfv⟩
    · obtain ⟨hpl1, hpl2⟩ := padFaultN_ok hpf
      have hb : bitN (hdrOf h9).flags.val 3 = true := by simpa [paddedN] using pd
      have hw5 : w = 5 := by rw [hw]; simp [fixedN, pd]
      subst hw5
      rw [hb, split_padded p pad hpv.symm (by omega)]
      simp only [pd, ↓reduceIte, Option.map_some]
      rw [hsp _ _ (by omega) (by omega) (by omega), hsp _ _ (by omega) (by omega) (by omega)]
      have e1 : 9 + (hdrOf h9).length.val - (9 + (hdrOf h9).length.val - pad) = pad := by omega
      have e2 : 9 + (hdrOf h9).length.val - pad - 9 = p.length - pad := by omega
      have e3 : 9 + (hdrOf h9).length.val - pad - (9 + 5) = p.length - pad - 5 := by omega
      have c4 : ((p.drop 1).take (p.length - 1 - pad)).take 4 = (p.drop 1).take 4 := by
        rw [List.take_take]; congr 1; omega
      have cd : ((p.drop 1).take (p.length - 1 - pad)).drop 4 = (p.drop 5).take (p.length - pad - 5) := by
        rw [List.drop_take, List.drop_drop]; congr 1; omega
      rw [hfv, show 5 - 1 = 4 from rfl, four_mod]
      simp only [e1, e2, e3, Nat.add_sub_cancel_left, ← List.map_take, ← List.map_drop, c4, cd]
    · have hb : bitN (hdrOf h9).flags.val 3 = false := by simpa [paddedN] using pd
      have hwl := hpad0 pd
      subst hpv
      have hw4 : w = 4 := by rw [hw]; simp [fixedN, pd]
      subst hw4
      rw [hb, split_unpadded]
      simp only [pd, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      rw [hsp _ _ (by omega) (by omega) (by omega), hfv, four_mod]
      simp only [Nat.sub_zero, Nat.add_sub_cancel_left, ← List.map_take, ← List.map_drop]
      have e3 : 9 + (hdrOf h9).length.val - (9 + 4) = p.length - 4 := by omega
      rw [e3, take_all (p.drop 4) _ (by simp)]
  · -- PING
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 hlok ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    have hl8 : (hdrOf h9).length.val = 8 := by simpa [lengthOkN] using hlok
    rcases hpd with ⟨pd, -⟩ | ⟨-, -, hfv⟩
    · simp [paddedN] at pd
    · have hw8 : w = 8 := by rw [hw]; simp [fixedN]
      subst hw8
      rw [hfv, take_all p 8 (by omega), ping_bytes p (by omega)]
  · -- GOAWAY
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 hlok ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    have hl8 : 8 ≤ (hdrOf h9).length.val := by simpa [lengthOkN] using hlok
    rcases hpd with ⟨pd, -⟩ | ⟨-, hpv, hfv⟩
    · simp [paddedN] at pd
    · have hw8 : w = 8 := by rw [hw]; simp [fixedN]
      subst hw8; subst hpv
      have hX : (p.take 8).length = 8 := by simp; omega
      rw [hfv, goaway_last _ hX, goaway_code _ hX, hsp _ _ (by omega) (by omega) (by omega)]
      have t4 : (octs (p.take 8)).take 4 = (octs p).take 4 := by
        simp [List.take_take]
      have d4 : ((octs (p.take 8)).drop 4).take 4 = ((octs p).drop 4).take 4 := by
        simp [List.drop_take, List.take_take]
      rw [t4, d4]
      simp only [Nat.sub_zero, Nat.add_sub_cancel_left, ← List.map_drop]
      have e3 : 9 + (hdrOf h9).length.val - (9 + 8) = p.length - 8 := by omega
      rw [e3, take_all (p.drop 8) _ (by simp)]
  · -- WINDOW_UPDATE
    simp +decide only [hk, ↓reduceIte] at hpay
    by_cases hz : fv % 2147483648 = 0
    · simp [hz] at hpay
    simp [hz] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 hlok ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    have hl4 : (hdrOf h9).length.val = 4 := by simpa [lengthOkN] using hlok
    rcases hpd with ⟨pd, -⟩ | ⟨-, -, hfv⟩
    · simp [paddedN] at pd
    · have hw4 : w = 4 := by rw [hw]; simp [fixedN]
      subst hw4
      rw [hfv, take_all p 4 (by omega)]
      have h4 := four_mod p
      simp only [Nat.reducePow] at h4 ⊢
      rw [h4]
  · -- CONTINUATION
    simp +decide only [hk, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [hk] at hw hpd hpad0 hpad1 ⊢
    simp only [Http2.FrameType.ofNat, meaning]
    rcases hpd with ⟨pd, -⟩ | ⟨-, hpv, -⟩
    · simp [paddedN] at pd
    · have hw0 : w = 0 := by rw [hw]; simp [fixedN]
      subst hw0; subst hpv
      rw [hsp _ _ (by omega) (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.add_sub_cancel_left, Nat.sub_self, List.drop_zero]
      rw [take_all _ _ (by omega)]
  · -- a type RFC 9113 does not define
    have n0 : ¬ (hdrOf h9).kind.val = 0 := by omega
    have n1 : ¬ (hdrOf h9).kind.val = 1 := by omega
    have n2 : ¬ (hdrOf h9).kind.val = 2 := by omega
    have n3 : ¬ (hdrOf h9).kind.val = 3 := by omega
    have n4 : ¬ (hdrOf h9).kind.val = 4 := by omega
    have n5 : ¬ (hdrOf h9).kind.val = 5 := by omega
    have n6 : ¬ (hdrOf h9).kind.val = 6 := by omega
    have n7 : ¬ (hdrOf h9).kind.val = 7 := by omega
    have n8 : ¬ (hdrOf h9).kind.val = 8 := by omega
    have n9 : ¬ (hdrOf h9).kind.val = 9 := by omega
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, ↓reduceIte, core.result.Result.Ok.injEq] at hpay
    subst hpay
    rw [Http2.Properties.frameType_ofNat_unknown hk]
    simp only [meaning]
    have hw0 : w = 0 := by
      rw [hw]; simp [fixedN, paddedN, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]
    subst hw0
    rcases hpd with ⟨pd, -⟩ | ⟨-, hpv, -⟩
    · simp [paddedN, n0, n1, n5] at pd
    · subst hpv
      rw [hsp _ _ (by omega) (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.add_sub_cancel_left, Nat.sub_self, List.drop_zero]
      rw [take_all _ _ (by omega)]

theorem padV_ok (t : Http2.FrameType) (s fixed : Nat) (p : Http2.Bytes) (h1 : p.length ≠ 0)
    (h2 : Http2.padLengthOf p < p.length) (h3 : 1 + fixed + Http2.padLengthOf p ≤ p.length) :
    (Http2.padViolations t s true fixed p).all (fun v => !v.mandatory) = true := by
  unfold Http2.padViolations
  simp only [↓reduceIte, beq_iff_eq, h1, show ¬ Http2.padLengthOf p ≥ p.length by omega,
    show ¬ p.length < 1 + fixed + Http2.padLengthOf p by omega]
  split <;> rfl

theorem padV_unpadded (t : Http2.FrameType) (s fixed : Nat) (p : Http2.Bytes) (h : fixed ≤ p.length) :
    (Http2.padViolations t s false fixed p).all (fun v => !v.mandatory) = true := by
  unfold Http2.padViolations
  simp [show ¬ p.length < fixed by omega]

/-- §4.2, §6: a frame the reader passes its length and Pad Length checks
with has the layout of its type: no size or padding rule it breaks is one
the RFC requires an error for. -/
theorem structural_rfc (h : Http2.FrameHeader) (p : Http2.Bytes) (hl : p.length = h.length) (w : Nat)
    (hf : fieldsN fm h.length h.type h.flags h.streamId = .Ok w)
    (hpad : paddedN h.type h.flags = true → padFaultN h.length w (Http2.padLengthOf p) = none) :
    Http2.structurallyValid h p = true := by
  obtain ⟨hw, hlen, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  obtain ⟨l, t, f, r, s⟩ := h
  simp only at hl hw hlen hpad1 hpad0 hlok hpad ⊢
  unfold Http2.structurallyValid Http2.structuralViolations
  simp only [hdr_padded, hdr_prio, hdr_ack, hl]
  have hk : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · subst hk
    simp only [Http2.FrameType.ofNat]
    by_cases hb : bitN f 3 = true
    · have pd : paddedN 0 f = true := by simp [paddedN, hb]
      obtain ⟨h2, h3⟩ := padFaultN_ok (hpad pd)
      have := hpad1 pd
      rw [hb]
      exact padV_ok _ _ _ _ (by omega) (by omega) (by simp [fixedN, pd] at hw; omega)
    · rw [show bitN f 3 = false by simpa using hb]
      exact padV_unpadded _ _ _ _ (by omega)
  · subst hk
    simp only [Http2.FrameType.ofNat]
    by_cases hb : bitN f 3 = true
    · have pd : paddedN 1 f = true := by simp [paddedN, hb]
      obtain ⟨h2, h3⟩ := padFaultN_ok (hpad pd)
      have := hpad1 pd
      rw [hb]
      refine padV_ok _ _ _ _ (by omega) (by omega) ?_
      by_cases h5 : bitN f 5 = true <;> simp [fixedN, pd, h5] at hw ⊢ <;> omega
    · have pd : paddedN 1 f = false := by simp [paddedN, hb]
      have := hpad0 pd
      rw [show bitN f 3 = false by simpa using hb]
      refine padV_unpadded _ _ _ _ ?_
      by_cases h5 : bitN f 5 = true <;> simp [fixedN, pd, h5] at hw ⊢ <;> omega
  · subst hk
    have : l = 5 := by simpa [lengthOkN] using hlok
    simp [Http2.FrameType.ofNat, this]
  · subst hk
    have : l = 4 := by simpa [lengthOkN] using hlok
    simp [Http2.FrameType.ofNat, this]
  · subst hk
    simp only [Http2.FrameType.ofNat]
    by_cases ha : bitN f 0 = true
    · have : l = 0 := by simpa [lengthOkN, ha] using hlok
      simp [ha, this]
    · have : l % 6 = 0 := by simpa [lengthOkN, ha] using hlok
      simp [ha, this]
  · subst hk
    simp only [Http2.FrameType.ofNat]
    by_cases hb : bitN f 3 = true
    · have pd : paddedN 5 f = true := by simp [paddedN, hb]
      obtain ⟨h2, h3⟩ := padFaultN_ok (hpad pd)
      have := hpad1 pd
      rw [hb]
      exact padV_ok _ _ _ _ (by omega) (by omega) (by simp [fixedN, pd] at hw; omega)
    · have pd : paddedN 5 f = false := by simp [paddedN, hb]
      have := hpad0 pd
      rw [show bitN f 3 = false by simpa using hb]
      exact padV_unpadded _ _ _ _ (by simp [fixedN, pd] at hw; omega)
  · subst hk
    have : l = 8 := by simpa [lengthOkN] using hlok
    simp [Http2.FrameType.ofNat, this]
  · subst hk
    have : 8 ≤ l := by simpa [lengthOkN] using hlok
    simp [Http2.FrameType.ofNat, show ¬ l < 8 by omega]
  · subst hk
    have : l = 4 := by simpa [lengthOkN] using hlok
    simp [Http2.FrameType.ofNat, this]
  · subst hk
    simp [Http2.FrameType.ofNat]
  · rw [Http2.Properties.frameType_ofNat_unknown hk]
    rfl

/-! ## Refusals from the content -/

theorem decodeFrame_some {h : Http2.FrameHeader} {p : Http2.Bytes}
    (hv : Http2.structurallyValid h p = true) : Http2.decodeFrame h p = some (Http2.decodeBody h p) := by
  simp [Http2.decodeFrame, hv]

theorem decodeBody_push (h : Http2.FrameHeader) (p : Http2.Bytes) (hk : h.type = 5) :
    Http2.decodeBody h p = .pushPromise h.streamId h.endHeaders (Http2.splitPadded h.padded p).2
      (Http2.beNat ((Http2.splitPadded h.padded p).1.take 4) % 2 ^ 31)
      ((Http2.splitPadded h.padded p).1.drop 4) := by
  unfold Http2.decodeBody
  rw [hk]
  rfl

theorem decodeBody_window (h : Http2.FrameHeader) (p : Http2.Bytes) (hk : h.type = 8) :
    Http2.decodeBody h p = .windowUpdate h.streamId (Http2.beNat p % 2 ^ 31) := by
  unfold Http2.decodeBody
  rw [hk]
  rfl

theorem decodeBody_settings (h : Http2.FrameHeader) (p : Http2.Bytes) (hk : h.type = 4) :
    Http2.decodeBody h p = .settings h.ack (Http2.decodeSettings p) := by
  unfold Http2.decodeBody
  rw [hk]
  rfl

/-- The Promised Stream ID the spec reads is the number the reader read. -/
theorem promised_num (h9 p : List U8) (hpl : p.length = (hdrOf h9).length.val) (w pad fv : Nat)
    (hk : (hdrOf h9).kind.val = 5)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Ok w)
    (hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p) :
    Http2.beNat ((Http2.splitPadded (specHdr h9).padded (octs p)).1.take 4) = fv := by
  obtain ⟨hw, hlen, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  rw [hk] at hw hpd hpad0
  simp only [specHdr, hdr_padded]
  rcases hpd with ⟨pd, hpv, hpf, hfv⟩ | ⟨pd, hpv, hfv⟩
  · obtain ⟨hpl1, hpl2⟩ := padFaultN_ok hpf
    have hb : bitN (hdrOf h9).flags.val 3 = true := by simpa [paddedN] using pd
    have hw5 : w = 5 := by rw [hw]; simp [fixedN, pd]
    subst hw5
    rw [hb, split_padded p pad hpv.symm (by omega)]
    have c4 : ((p.drop 1).take (p.length - 1 - pad)).take 4 = (p.drop 1).take 4 := by
      rw [List.take_take]; congr 1; omega
    simp only [← List.map_take, c4, beNat_octs, hfv]
  · have hb : bitN (hdrOf h9).flags.val 3 = false := by simpa [paddedN] using pd
    have hw4 : w = 4 := by rw [hw]; simp [fixedN, pd]
    subst hw4
    rw [hb, split_unpadded]
    simp only [← List.map_take, beNat_octs, hfv]

theorem beginBodyC_err (c : Cfg) (e : http2.Error) (h : beginBodyC c = .error e)
    (h1 : 9 + c.seen.length.val + 9 ≤ Usize.max) (h2 : c.pad + c.want ≤ c.seen.length.val) :
    payloadOf c (9 + c.want) (9 + c.seen.length.val - c.pad) (9 + c.seen.length.val)
      (9 + c.seen.length.val - c.pad - (9 + c.want)) = .Err e := by
  unfold beginBodyC at h
  simp only [show ¬ Usize.max < 9 + c.seen.length.val by omega,
    show ¬ 9 + c.seen.length.val < c.pad by omega, show ¬ Usize.max < 9 + c.want by omega,
    show ¬ 9 + c.seen.length.val - c.pad < 9 + c.want by omega, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i er her
    simp only [Except.error.injEq] at h
    rw [her, h]

theorem payloadOf_err (c : Cfg) (st ce e left : Nat) (er : http2.Error)
    (h : payloadOf c st ce e left = .Err er) :
    (c.seen.kind.val = 5 ∧ er = .Stream ∨ c.seen.kind.val = 8 ∧ er = .Window) ∧
      c.fields % 2 ^ 31 = 0 := by
  unfold payloadOf at h
  by_cases h0 : c.seen.kind.val = 0
  · simp [h0] at h
  by_cases h1 : c.seen.kind.val = 1
  · simp [h1] at h
  by_cases h2 : c.seen.kind.val = 2
  · simp [h2] at h
  by_cases h3 : c.seen.kind.val = 3
  · simp [h3] at h
  by_cases h4 : c.seen.kind.val = 4
  · simp [h4] at h
  by_cases h5 : c.seen.kind.val = 5
  · rw [ite_f _ _ h0, ite_f _ _ h1, ite_f _ _ h2, ite_f _ _ h3, ite_f _ _ h4, ite_t _ _ h5] at h
    revert h
    split
    · rename_i hz
      intro h
      injection h with hh
      exact ⟨Or.inl ⟨h5, hh.symm⟩, hz⟩
    · intro h
      cases h
  by_cases h6 : c.seen.kind.val = 6
  · simp [h6] at h
  by_cases h7 : c.seen.kind.val = 7
  · simp [h7] at h
  by_cases h8 : c.seen.kind.val = 8
  · rw [ite_f _ _ h0, ite_f _ _ h1, ite_f _ _ h2, ite_f _ _ h3, ite_f _ _ h4, ite_f _ _ h5,
      ite_f _ _ h6, ite_f _ _ h7, ite_t _ _ h8] at h
    revert h
    split
    · rename_i hz
      intro h
      injection h with hh
      exact ⟨Or.inr ⟨h8, hh.symm⟩, hz⟩
    · intro h
      cases h
  by_cases h9 : c.seen.kind.val = 9
  · simp [h9] at h
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h

/-- What `begin_body` refuses, once the header and Pad Length checks pass:
a PUSH_PROMISE promising stream 0, or a WINDOW_UPDATE of increment 0. -/
theorem beginBody_err (h9 p : List U8) (h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val)
    (w pad fv : Nat)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Ok w)
    (hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p)
    (e : http2.Error) (hb : beginBodyC (afterFields mx h9 w pad fv) = .error e) :
    ((hdrOf h9).kind.val = 5 ∧ e = .Stream ∨ (hdrOf h9).kind.val = 8 ∧ e = .Window) ∧
      fv % 2 ^ 31 = 0 := by
  have hmf := max_frame
  obtain ⟨hw, -, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  have hlen := hdrOf_len24 h9 h9l
  have hfx := fixedN_le (hdrOf h9).kind.val (hdrOf h9).flags.val
  have hle : pad + w ≤ (hdrOf h9).length.val := by
    rcases hpd with ⟨-, -, hpf, -⟩ | ⟨pd, hpv, -⟩
    · have := padFaultN_ok hpf; omega
    · have := hpad0 pd; omega
  have her := beginBodyC_err _ e hb (by simp [afterFields]; omega) (by simp [afterFields]; omega)
  obtain ⟨h1, h2⟩ := payloadOf_err _ _ _ _ _ e her
  exact ⟨h1, h2⟩

theorem settings_fault : ∀ (xs : List U8) (i j : Nat) (e : http2.Error), firstFault xs i = some (j, e) →
    ∃ st ∈ Http2.decodeSettings (octs xs), faultOf st.id st.value = some e
  | e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: rest, i, j, e, h => by
    simp only [firstFault] at h
    simp only [List.map_cons, Http2.decodeSettings, List.mem_cons]
    split at h
    · rename_i e' he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨_, Or.inl rfl, ?_⟩
      have a := beNat_octs [e0, e1]
      have b := beNat_octs [e2, e3, e4, e5]
      simp only [List.map_cons, List.map_nil] at a b
      simp only [a, b, he]
    · obtain ⟨st, hm, hst⟩ := settings_fault rest (i + 1) j e h
      exact ⟨st, Or.inr hm, hst⟩
  | [], _, _, _, h | [_], _, _, _, h | [_, _], _, _, _, h | [_, _, _], _, _, _, h
  | [_, _, _, _], _, _, _, h | [_, _, _, _, _], _, _, _, h => by simp [firstFault] at h

theorem nonzero_all {l : List U8} {j : Nat} (h : firstNonzero l = some j) :
    (octs l).all (· == 0) = false := by
  obtain ⟨pre, b, post, rfl, -, -, hb⟩ := firstNonzero_some l j h
  simp only [List.map_append, List.map_cons, List.all_append, List.all_cons, Bool.and_eq_false_iff]
  right; left
  have : (⟨b.bv⟩ : UInt8) ≠ 0 := by
    intro h0
    apply hb
    have := congrArg UInt8.toNat h0
    simpa using this
  simpa using this

/-! ## The reader's decision on a whole frame -/

theorem stream_ok_rfc (h : Http2.FrameHeader) (hs : streamOkN h.type h.streamId = true) :
    Http2.streamIdViolations h = [] := by
  have hk : h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 4 ∨ h.type = 5 ∨
      h.type = 6 ∨ h.type = 7 ∨ h.type = 8 ∨ h.type = 9 ∨ 10 ≤ h.type := by omega
  unfold Http2.streamIdViolations
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  all_goals first
    | (rw [Http2.Properties.frameType_ofNat_unknown hk])
    | (rw [hk]; simp only [Http2.FrameType.ofNat]; done)
    | (rw [hk]; simp only [Http2.FrameType.ofNat]
       simp [streamOkN, hk] at hs
       simp [hs])

theorem fields_err_rfc (h9 p : List U8) (h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val)
    (hm : 256 ≤ mx.val) (e : http2.Error)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Err e) :
    Permitted mx.val e (specHdr h9) (octs p) := by
  have hs := hdr_stream_lt h9 h9l
  have hl := hdr_length_lt h9 h9l
  have hpl' : (octs p).length = (specHdr h9).length := by simp [hpl, specHdr]
  unfold fieldsN at hf
  by_cases h1 : 2147483647 < (hdrOf h9).stream.val
  · omega
  rw [ite_f _ _ h1] at hf
  by_cases h2 : streamOkN (hdrOf h9).kind.val (hdrOf h9).stream.val = true
  · rw [ite_f _ _ (by simpa using h2)] at hf
    by_cases h3 : lengthOkN (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val = true
    · rw [ite_f _ _ (by simpa using h3)] at hf
      by_cases h4 : mx.val < (hdrOf h9).length.val
      · rw [ite_t _ _ h4] at hf
        cases hf
        refine frame_permitted hm hpl' (backed_frame (Http2.sizeViolation .exceedsMaxFrameSize
          (Http2.FrameType.ofNat (specHdr h9).type) (specHdr h9).streamId) ?_ rfl)
        simp [Http2.frameViolations, specHdr, h4]
      rw [ite_f _ _ h4] at hf
      by_cases h5 : (hdrOf h9).length.val <
          (if paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val then 1 else fixedN (hdrOf h9).kind.val (hdrOf h9).flags.val)
      · rw [ite_t _ _ h5] at hf
        cases hf
        exact frame_permitted hm hpl' (length_rfc (specHdr h9) (octs p) hpl' (Or.inr h5))
      · rw [ite_f _ _ h5] at hf
        cases hf
    · rw [ite_t _ _ (by simpa using h3)] at hf
      cases hf
      exact frame_permitted hm hpl' (length_rfc (specHdr h9) (octs p) hpl'
        (Or.inl (by simpa using h3 : lengthOkN (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val = false)))
  · rw [ite_t _ _ (by simpa using h2)] at hf
    cases hf
    exact stream_rfc (specHdr h9) (octs p)
      (by simpa using h2 : streamOkN (hdrOf h9).kind.val (hdrOf h9).stream.val = false)

/-- For a padded frame of type `t` and flags `f`, the layout rules are the
padding rules with `fixed` octets after the Pad Length octet. -/
theorem struct_padded (h : Http2.FrameHeader) (p : Http2.Bytes) (hpd : paddedN h.type h.flags = true) :
    ∃ fx, 1 + fx = fixedN h.type h.flags ∧
      Http2.structuralViolations h p =
        Http2.padViolations (Http2.FrameType.ofNat h.type) h.streamId true fx p := by
  obtain ⟨l, t, f, r, s⟩ := h
  simp only at hpd ⊢
  have hk : t = 0 ∨ t = 1 ∨ t = 5 := by simp [paddedN] at hpd; omega
  have hb : bitN f 3 = true := by simp [paddedN] at hpd; exact hpd.2
  rcases hk with hk | hk | hk <;> subst hk
  · exact ⟨0, by simp [fixedN, hpd], by simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_padded, hb]⟩
  · refine ⟨if bitN f 5 = true then 5 else 0, ?_, ?_⟩
    · simp [fixedN, hpd]
    · simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_padded, hdr_prio, hb]
  · exact ⟨4, by simp [fixedN, hpd], by simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_padded, hb]⟩

theorem nonzero_rfc (h : Http2.FrameHeader) (p : Http2.Bytes) (hl : p.length = h.length)
    (hpd : paddedN h.type h.flags = true) (w : Nat) (hw : w = fixedN h.type h.flags)
    (hpf : padFaultN h.length w (Http2.padLengthOf p) = none)
    (hz : (p.drop (p.length - Http2.padLengthOf p)).all (· == 0) = false) :
    FrameBacked fm .PaddingOctets h p := by
  obtain ⟨fx, hfx, hs⟩ := struct_padded h p hpd
  obtain ⟨h1, h2⟩ := padFaultN_ok hpf
  refine backed_frame (.mayConn .nonZeroPadding .protocolError) ?_ rfl
  simp only [Http2.frameViolations, List.mem_append]
  right
  rw [hs]
  unfold Http2.padViolations
  simp [show ¬ p.length = 0 by omega, show ¬ Http2.padLengthOf p ≥ p.length by omega,
    show ¬ p.length < 1 + fx + Http2.padLengthOf p by omega, hz]

theorem settings_rfc (h : Http2.FrameHeader) (p : Http2.Bytes) (hl : p.length = h.length)
    (hk : h.type = 4) (hne : p ≠ []) (w : Nat) (hf : fieldsN fm h.length h.type h.flags h.streamId = .Ok w)
    (e : http2.Error) (st : Http2.Setting) (hst : st ∈ Http2.decodeSettings p)
    (he : faultOf st.id st.value = some e) : Permitted fm e h p := by
  have hsv := structural_rfc h p hl w hf (by intro pd; rw [hk] at pd; simp [paddedN] at pd)
  obtain ⟨hw, hlen, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  have hack : h.ack = false := by
    rw [hdr_ack]
    rw [hk] at hlok
    by_cases ha : bitN h.flags 0 = true
    · have : h.length = 0 := by simpa [lengthOkN, ha] using hlok
      exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
    · simpa using ha
  obtain ⟨v, hc, hvs, hvm, hall⟩ := faultOf_conn st.id st.value e he
  refine ⟨v, hc, Or.inr (Or.inr ⟨_, decodeAllowed_ok hlen (decodeFrame_some hsv), hvm,
    fun c => ⟨?_, fun h' => absurd hvs h'⟩⟩)⟩
  simp only [decodeBody_settings h p hk, hack, frameContent, Http2.settingsViolations,
    List.mem_append, List.mem_flatMap]
  left
  exact ⟨st, hst, hall c.role⟩

theorem padLength_octs (p : List U8) : Http2.padLengthOf (octs p) = (p.headD 0#u8).val := by
  rw [Http2.padLengthOf, headD_octs]

theorem padFacts_pad {h9 p : List U8} {w pad fv : Nat}
    (hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p) :
    paddedN (specHdr h9).type (specHdr h9).flags = true →
      padFaultN (specHdr h9).length w (Http2.padLengthOf (octs p)) = none := by
  intro pd
  rcases hpd with ⟨-, hpv, hpf, -⟩ | ⟨pd', -⟩
  · rw [padLength_octs, ← hpv]; exact hpf
  · exact absurd pd (by simp only [specHdr]; rw [pd']; simp)

/-- A refusal from `begin_body` is backed: a PUSH_PROMISE promising stream 0
(§6.6, `Http2.pushViolations`) or a WINDOW_UPDATE of increment 0 (§6.9,
`Http2.windowUpdateViolations`). -/
theorem content_rfc (h9 p : List U8) (_h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val)
    (w pad fv : Nat)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Ok w)
    (hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p)
    (e : http2.Error) (hB : beginBodyC (afterFields mx h9 w pad fv) = .error e) :
    Permitted mx.val e (specHdr h9) (octs p) := by
  have hpl' : (octs p).length = (specHdr h9).length := by simp [hpl, specHdr]
  have hsv := structural_rfc (specHdr h9) (octs p) hpl' w hf (padFacts_pad hpd)
  obtain ⟨hk, hz⟩ := beginBody_err h9 p _h9l hpl w pad fv hf hpd e hB
  obtain ⟨hw, hlen, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  have hda := decodeAllowed_ok (m := mx.val) (p := octs p) (show (specHdr h9).length ≤ mx.val from hlen)
    (decodeFrame_some hsv)
  rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · refine ⟨.conn .pushIllegalPromisedId .protocolError, rfl, Or.inr (Or.inr ⟨_, hda, rfl,
      fun c => ⟨?_, fun h' => (h' rfl).elim⟩⟩)⟩
    have hn := promised_num h9 p hpl w pad fv hk hf hpd
    simp only [frameContent, decodeBody_push (specHdr h9) (octs p) hk, hn, hz, Http2.pushViolations]
    simp [Http2.Role.initiates]
  · rw [hk] at hw hlok hpd
    have hl4 : (hdrOf h9).length.val = 4 := by simpa [lengthOkN] using hlok
    have hfv : fv = Wire.beNat p := by
      rcases hpd with ⟨pd, -⟩ | ⟨-, -, hfv⟩
      · simp [paddedN] at pd
      · have hw4 : w = 4 := by rw [hw]; simp [fixedN]
        rw [hfv, hw4, take_all p 4 (by omega)]
    have hinc : Http2.beNat (octs p) % 2 ^ 31 = 0 := by rw [beNat_octs, ← hfv, hz]
    rw [decodeBody_window (specHdr h9) (octs p) hk, hinc] at hda
    by_cases hs0 : (specHdr h9).streamId = 0
    · refine ⟨.conn .zeroIncrement .protocolError, rfl, Or.inr (Or.inr ⟨_, hda, rfl,
        fun c => ⟨?_, fun h' => (h' rfl).elim⟩⟩)⟩
      simp [frameContent, Http2.windowUpdateViolations, hs0]
    · refine ⟨.strm .zeroIncrement (specHdr h9).streamId .protocolError, rfl,
        Or.inr (Or.inr ⟨_, hda, rfl, fun c => ⟨?_, ?_⟩⟩)⟩
      · simp [frameContent, Http2.windowUpdateViolations, hs0]
      · intro _ x hx _
        simp [frameContent, Http2.windowUpdateViolations, hs0] at hx
        simp [hx, Http2.Violation.strm]

theorem bodyOutcome_refused {B : Cfg} {q : List U8} {e : http2.Error} {k : Nat}
    (h : bodyOutcome B q = .refused e k) :
    (B.seen.kind.val = 4 ∧ ∃ j, firstFault (q.take B.left) 0 = some (j, e)) ∨
      (e = .PaddingOctets ∧ ∃ j, firstNonzero (q.drop B.left) = some j) := by
  unfold bodyOutcome at h
  split at h
  · rename_i j e' hff
    simp only [Outcome.refused.injEq] at h
    obtain ⟨rfl, -⟩ := h
    by_cases hk : B.seen.kind.val = 4
    · rw [ite_t _ _ hk] at hff
      exact Or.inl ⟨hk, j, hff⟩
    · rw [ite_f _ _ hk] at hff
      cases hff
  · split at h
    · rename_i j hz
      simp only [Outcome.refused.injEq] at h
      exact Or.inr ⟨h.1.symm, j, hz⟩
    · cases h

/-- A refusal while the content and padding are read is backed: a setting
whose value §6.5.2 forbids, or padding that is not zero (§6.1). -/
theorem body_rfc (h9 p : List U8) (_h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val)
    (w pad fv : Nat) (B : Cfg)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Ok w)
    (hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p)
    (hB : beginBodyC (afterFields mx h9 w pad fv) = .ok B) (e : http2.Error) (k : Nat)
    (hm : 256 ≤ mx.val) (hbo : bodyOutcome B (p.drop w) = .refused e k) :
    Permitted mx.val e (specHdr h9) (octs p) := by
  have hpl' : (octs p).length = (specHdr h9).length := by simp [hpl, specHdr]
  obtain ⟨pl, hBeq, hle, -⟩ := beginBodyC_spec hB
  obtain ⟨hw, hlen, hpad1, hpad0, hlok, -, -⟩ := fieldsN_ok hf
  have hleft : B.left = (hdrOf h9).length.val - pad - w := by rw [hBeq]; rfl
  have hkind : B.seen.kind = (hdrOf h9).kind := by rw [hBeq]; rfl
  simp only [afterFields] at hle
  rcases bodyOutcome_refused hbo with ⟨hk, j, hff⟩ | ⟨rfl, j, hz⟩
  · rw [hkind] at hk
    have hk' := hk
    rw [hk] at hw hpd
    have hw0 : w = 0 := by rw [hw]; simp [fixedN]
    have hp0 : pad = 0 := by
      rcases hpd with ⟨pd, -⟩ | ⟨-, hpv, -⟩
      · simp [paddedN] at pd
      · exact hpv
    subst hw0; subst hp0
    rw [hleft, List.drop_zero, take_all p _ (by omega)] at hff
    obtain ⟨st, hst, hfst⟩ := settings_fault p 0 j e hff
    have hne : octs p ≠ [] := by
      intro h0
      rw [h0] at hst
      simp [Http2.decodeSettings] at hst
    exact settings_rfc (specHdr h9) (octs p) hpl' hk' hne 0 hf e st hst hfst
  · rw [hleft, List.drop_drop] at hz
    by_cases pd : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = true
    · rcases hpd with ⟨-, hpv, hpf, -⟩ | ⟨pd', -⟩
      · obtain ⟨h1, h2⟩ := padFaultN_ok hpf
        refine frame_permitted hm hpl' (nonzero_rfc (specHdr h9) (octs p) hpl' pd w hw ?_ ?_)
        · rw [padLength_octs, ← hpv]; exact hpf
        · rw [padLength_octs, ← hpv, List.length_map, ← List.map_drop]
          have e1 : w + ((hdrOf h9).length.val - pad - w) = p.length - pad := by omega
          rw [e1] at hz
          exact nonzero_all hz
      · rw [pd] at pd'; cases pd'
    · have pd' : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = false := by simpa using pd
      rcases hpd with ⟨pd'', -⟩ | ⟨-, hpv, -⟩
      · rw [pd''] at pd'; cases pd'
      · subst hpv
        rw [List.drop_eq_nil_of_le (by simp; omega)] at hz
        simp [firstNonzero] at hz

/-- RFC 9113 §4.2, §5.4, §6: what the reader with limit `mx` comes to on a
complete frame, against the spec. A frame it gives is the meaning
`Http2.decodeFrame` gives the frame, which `Http2.DecodeAllowed` allows at
SETTINGS_MAX_FRAME_SIZE `mx`, on a stream identifier
`Http2.streamIdViolations` allows. A refusal is one the RFC allows
(`Permitted`). -/
theorem read_rfc (h9 p : List U8) (h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val)
    (hm : 256 ≤ mx.val) :
    match rustRead mx h9 p with
    | .frame f =>
      Http2.DecodeAllowed mx.val (specHdr h9) (octs p) (.ok (meaning (h9 ++ p) f)) ∧
        Http2.streamIdViolations (specHdr h9) = []
    | .refused e _ => Permitted mx.val e (specHdr h9) (octs p) := by
  have hLl := hdr_length_lt h9 h9l
  have hpl' : (octs p).length = (specHdr h9).length := by simp [hpl, specHdr]
  cases hr : rustRead mx h9 p with
  | frame f =>
    obtain ⟨w, pad, fv, B, hf, hB, hbo, hpd⟩ := rustRead_frame hr
    obtain ⟨hfB, -, -⟩ := bodyOutcome_frame hbo
    obtain ⟨pl, hBeq, hle, hpay⟩ := beginBodyC_spec hB
    have hfe : f = ⟨(hdrOf h9).stream, (hdrOf h9).flags, pl⟩ := by rw [hfB, hBeq]; rfl
    subst hfe
    have hsv := structural_rfc (specHdr h9) (octs p) hpl' w hf (padFacts_pad hpd)
    obtain ⟨-, hlm, -, -, -, hs, -⟩ := fieldsN_ok hf
    refine ⟨⟨by simp [specHdr]; omega, ?_⟩, stream_ok_rfc _ hs⟩
    rw [decodeFrame_some hsv, decode_rfc h9 p h9l hpl w pad fv pl hf hpd hpay]
  | refused e k =>
    unfold rustRead at hr
    split at hr
    · rename_i e' hf
      simp only [Outcome.refused.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact fields_err_rfc h9 p h9l hpl hm _ hf
    · rename_i w hf
      obtain ⟨hw, hlen, hpad1, hpad0, hlok, hsok, -⟩ := fieldsN_ok hf
      by_cases pd : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = true
      · rw [ite_t _ _ pd] at hr
        split at hr
        · rename_i e' hpf
          simp only [Outcome.refused.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          exact frame_permitted hm hpl' (pad_rfc (specHdr h9) (octs p) hpl' (hpad1 pd) pd _
            (by rw [padLength_octs]; rw [hw] at hpf; exact hpf))
        · rename_i hpf
          have hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w
              (p.headD 0#u8).val (Wire.beNat ((p.drop 1).take (w - 1))) p := Or.inl ⟨pd, rfl, hpf, rfl⟩
          split at hr
          · rename_i e' hB
            simp only [Outcome.refused.injEq] at hr
            obtain ⟨rfl, -⟩ := hr
            exact content_rfc h9 p h9l hpl w _ _ hf hpd _ hB
          · rename_i B hB
            cases hbo : bodyOutcome B (p.drop w) with
            | frame f => rw [hbo] at hr; cases hr
            | refused e' k' =>
              rw [hbo] at hr
              simp only [Outcome.after, Outcome.refused.injEq] at hr
              obtain ⟨rfl, -⟩ := hr
              exact body_rfc h9 p h9l hpl w _ _ B hf hpd hB _ _ hm hbo
      · have pd' : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = false := by simpa using pd
        rw [ite_f _ _ pd] at hr
        have hpd : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w
            0 (Wire.beNat (p.take w)) p := Or.inr ⟨pd', rfl, rfl⟩
        split at hr
        · rename_i e' hB
          simp only [Outcome.refused.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          exact content_rfc h9 p h9l hpl w _ _ hf hpd _ hB
        · rename_i B hB
          cases hbo : bodyOutcome B (p.drop w) with
          | frame f => rw [hbo] at hr; cases hr
          | refused e' k' =>
            rw [hbo] at hr
            simp only [Outcome.after, Outcome.refused.injEq] at hr
            obtain ⟨rfl, -⟩ := hr
            exact body_rfc h9 p h9l hpl w _ _ B hf hpd hB _ _ hm hbo

end ProtoHttp2
