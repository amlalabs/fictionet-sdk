import Http2Proofs.Lemmas.Op
import Http2Proofs.Lemmas.Emit
import Http2.Facts.Connection
import Http2.Facts.Wire

/-! # Header, padding, and meaning helpers for frame reading against RFC 9113

Sets the frame header, stream/length/padding refusals, and frame meaning
against `Http2ProtoSpec` and `Http2Connection`. -/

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
  { length := (hdrOf h9).length.val,
    type := (hdrOf h9).kind.val,
    flags := (hdrOf h9).flags.val,
    reserved := decide (128 ≤ (h9.getD 5 0#u8).val),
    streamId := (hdrOf h9).stream.val }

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
whose SETTINGS_MAX_FRAME_SIZE is `m`. -/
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
    (hc : codeOf e = some v.code) : Permitted m e h p := by
  refine ⟨v, hc, ?_⟩
  right; left; exact hv

theorem permitted_content {m : Nat} {e : http2.Error} {h : Http2.FrameHeader} {p : Http2.Bytes}
    (v : Http2.Violation) (hc : codeOf e = some v.code) (f : Http2.Frame)
    (hda : Http2.DecodeAllowed m h p (.ok f)) (hvm : v.mandatory = true)
    (hall : ∀ c : Http2.Conn, v ∈ frameContent c f ∧ ScopeOk (frameContent c f) v) :
    Permitted m e h p := by
  refine ⟨v, hc, ?_⟩
  right; right; exact ⟨f, hda, hvm, hall⟩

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
code FRAME_SIZE_ERROR, when the limit is at least 256. -/
theorem frame_codes (m : Nat) (hm : 256 ≤ m) (h : Http2.FrameHeader) (p : Http2.Bytes)
    (hl : p.length = h.length) (v w : Http2.Violation) (hv : v ∈ Http2.frameViolations m h p)
    (hw : w ∈ Http2.frameViolations m h p) (hvs : v.scope ≠ .connection)
    (hwm : w.mandatory = true) (hws : w.scope = .connection) : w.code = v.code := by
  have hpad := padLengthOf_lt p
  cases h with | mk l t f r s =>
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
structure FaultConnOut (i v : Nat) (e : http2.Error) : Prop where
  viol : ∃ w : Http2.Violation, codeOf e = some w.code ∧ w.scope = .connection ∧
    w.mandatory = true ∧ ∀ role, w ∈ Http2.settingValueViolations role ⟨i, v⟩

theorem faultOf_conn (i v : Nat) (e : http2.Error) (he : faultOf i v = some e) :
    ∃ w : Http2.Violation, codeOf e = some w.code ∧ w.scope = .connection ∧
      w.mandatory = true ∧ ∀ role, w ∈ Http2.settingValueViolations role ⟨i, v⟩ := by
  unfold faultOf at he
  by_cases h2 : i = 2
  · subst h2
    by_cases hv : 1 < v
    · simp only [hv, and_self, ↓reduceIte, Option.some.injEq] at he
      subst he
      exists ⟨.enablePushValue, .connection, .protocolError, true⟩
      refine ⟨rfl, rfl, rfl, fun role => ?_⟩
      unfold Http2.settingValueViolations
      simp only [Http2.SettingId.ofNat, hv, ↓reduceIte]
      simp [Http2.Violation.conn]
    · simp [hv] at he
  · by_cases h4 : i = 4
    · subst h4
      by_cases hv : 2147483647 < v
      · simp only [h2, false_and, ↓reduceIte, hv, and_self, Option.some.injEq] at he
        subst he
        exists ⟨.initialWindowSizeValue, .connection, .flowControlError, true⟩
        refine ⟨rfl, rfl, rfl, fun role => ?_⟩
        unfold Http2.settingValueViolations
        simp only [Http2.SettingId.ofNat, Http2.maxWindow, show v > 2 ^ 31 - 1 by omega, ↓reduceIte]
        simp [Http2.Violation.conn]
      · simp [hv] at he
    · by_cases h5 : i = 5
      · subst h5
        by_cases hv : v < 16384 ∨ 16777215 < v
        · simp only [h2, h4, false_and, ↓reduceIte, hv, and_self, Option.some.injEq] at he
          subst he
          exists ⟨.maxFrameSizeValue, .connection, .protocolError, true⟩
          refine ⟨rfl, rfl, rfl, fun role => ?_⟩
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
  cases h with | mk l t f r s =>
  simp only at hl hlen ⊢
  have hk : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine backed_frame (Http2.sizeViolation .padLengthMissing .data s) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, Http2.padViolations, hdr_padded, hp,
        hl, h0]
    · exfalso; simp [lengthOkN, paddedN, fixedN, hp] at hlen
  · subst hk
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
  · subst hk
    have h5 : l ≠ 5 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (Http2.sizeViolation .priorityLength .priority s) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h5]
  · subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (.conn .rstStreamLength .frameSizeError) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h4]
  · subst hk
    by_cases ha : bitN f 0 = true
    · have h0 : l ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine backed_frame (.conn .settingsAckLength .frameSizeError) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_ack, ha, hl, h0]
    · have h6 : l % 6 ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine backed_frame (.conn .settingsLength .frameSizeError) (mem_structural ?_) rfl
      simp [Http2.structuralViolations, Http2.FrameType.ofNat, hdr_ack, ha, hl, h6]
  · subst hk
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
  · subst hk
    have h8 : l ≠ 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (.conn .pingLength .frameSizeError) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h8]
  · subst hk
    have h8 : l < 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (Http2.sizeViolation .tooSmall .goaway s) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h8]
  · subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine backed_frame (.conn .windowUpdateLength .frameSizeError) (mem_structural ?_) rfl
    simp [Http2.structuralViolations, Http2.FrameType.ofNat, hl, h4]
  · subst hk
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
  cases h with | mk l t f r s =>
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
        have : l < 1 + (if Http2.FrameHeader.priorityFlag { length := l, type := 1, flags := f, reserved := r, streamId := s } then 5 else 0) +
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
the first octet `fr` of the frame. -/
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
    spanOf (h9 ++ p) (fictionet_codec.parse.Span.mk (uz a) (uz b)) =
      octs ((p.drop (a - 9)).take (b - a)) := by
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

/-- The facts about the Pad Length octet a frame passes with. -/
def PadFacts (kind flags len w pad fv : Nat) (p : List U8) : Prop :=
  (paddedN kind flags = true ∧ pad = (p.headD 0#u8).val ∧ padFaultN len w pad = none ∧
      fv = Wire.beNat ((p.drop 1).take (w - 1))) ∨
    (paddedN kind flags = false ∧ pad = 0 ∧ fv = Wire.beNat (p.take w))

/-- Witnesses along a successful `rustRead` path. -/
structure RustReadFrame (mx : U32) (h9 p : List U8) (f : http2.Frame) where
  w : Nat
  pad : Nat
  fv : Nat
  B : Cfg
  fieldsOk : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
    (hdrOf h9).stream.val = .Ok w
  beginOk : beginBodyC (afterFields mx h9 w pad fv) = .ok B
  bodyOk : bodyOutcome B (p.drop w) = .frame f
  padFacts : PadFacts (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val w pad fv p

theorem rustRead_frame {h9 p : List U8} {f : http2.Frame} (hr : rustRead mx h9 p = .frame f) :
    Nonempty (RustReadFrame mx h9 p f) := by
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
          refine ⟨{ w := w, pad := (p.headD 0#u8).val, fv := Wire.beNat ((p.drop 1).take (w - 1)),
                    B := B, fieldsOk := hw, beginOk := hB, bodyOk := ?_,
                    padFacts := Or.inl ⟨pd, rfl, hpf, rfl⟩ }⟩
          cases hbo : bodyOutcome B (p.drop w) <;> rw [hbo] at hr <;> simp [Outcome.after] at hr
          rw [hr]
    · have pd' : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = false := by simpa using pd
      simp only [pd', Bool.false_eq_true, ↓reduceIte] at hr
      split at hr
      · cases hr
      · rename_i B hB
        refine ⟨{ w := w, pad := 0, fv := Wire.beNat (p.take w), B := B,
                  fieldsOk := hw, beginOk := hB, bodyOk := ?_,
                  padFacts := Or.inr ⟨pd', rfl, rfl⟩ }⟩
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

end ProtoHttp2
