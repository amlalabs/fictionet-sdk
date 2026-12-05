import Http2Proofs.Effect.Write
import Http2Proofs.Effect.PutFrame
import Http2Proofs.Lemmas.Read

/-! # The frame writer against RFC 9113 structures

Bridges the pure writer effects in `Http2Proofs.Effect.Write` and
`Http2Proofs.Effect.PutFrame` to the RFC 9113 predicates (`SettingsOk`,
`HdrOk`, `payN`, `writeN`, `EmitSpecOut`). -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- The spec's role for a writer's `Role`. -/
def roleOf : http2.Role → Http2.Role
  | .Client => .client
  | .Server => .server

/-- §6.5.1, §6.5.2: a setting a `role` writer may send, on a setting in its
fields' widths. -/
theorem send_iff (role : http2.Role) (p : Http2.Setting) (hi : p.id < 2 ^ 16) (hv : p.value < 2 ^ 32) :
    Http2.settingSendViolations (roleOf role) p = [] ↔
      Http2.settingValueViolations .server p = [] ∧ ¬ (isServer role = true ∧ p.id = 2 ∧ p.value ≠ 0) := by
  have hi' : p.id < 65536 := hi
  have hv' : p.value < 4294967296 := hv
  unfold Http2.settingValueViolations Http2.settingSendViolations
  cases h : Http2.SettingId.ofNat p.id with
  | enablePush =>
    have h2 := ofNat_push h
    cases role <;> simp [roleOf, isServer, hi', hv', h2] <;> omega
  | _ =>
    have h2 : p.id ≠ 2 := by
      intro e
      rw [e] at h
      simp [Http2.SettingId.ofNat] at h
    cases role <;> simp [roleOf, isServer, hi', hv', h2]

theorem settingOkB_iff (role : http2.Role) (id val : Nat) (hi : id < 2 ^ 16) (hv : val < 2 ^ 32) :
    settingOkB role id val = true ↔ Http2.settingSendViolations (roleOf role) ⟨id, val⟩ = [] := by
  rw [send_iff role ⟨id, val⟩ hi hv]
  simp only [settingOkB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
  have hfr := faultOf_rfc id val
  cases hf : faultOf id val with
  | none =>
    rw [hf] at hfr
    simp only [hfr, true_and, true_iff]
    cases isServer role <;> simp <;> tauto
  | some e =>
    rw [hf] at hfr
    simp only [reduceCtorEq, false_and, false_iff, not_and]
    intro h0 _
    obtain ⟨w, hw, -⟩ := hfr .server
    rw [h0] at hw
    cases hw

theorem allSettingsOkB_iff (role : http2.Role) : ∀ (b : List U8),
    allSettingsOkB role b = true ↔
      ∀ p ∈ Http2.decodeSettings (octs b), Http2.settingSendViolations (roleOf role) p = []
  | a0 :: a1 :: b0 :: b1 :: b2 :: b3 :: rest => by
    simp only [allSettingsOkB, Bool.and_eq_true, List.map_cons, Http2.decodeSettings,
      List.mem_cons, forall_eq_or_imp]
    have h2 : Http2.beNat (octs [a0, a1]) = Wire.beNat [a0, a1] := wire_beNat [a0, a1]
    have h4 : Http2.beNat (octs [b0, b1, b2, b3]) = Wire.beNat [b0, b1, b2, b3] :=
      wire_beNat [b0, b1, b2, b3]
    have hlt2 : Wire.beNat [a0, a1] < 2 ^ 16 := by
      have := Wire.beNat_lt [a0, a1]; simpa using this
    have hlt4 : Wire.beNat [b0, b1, b2, b3] < 2 ^ 32 := by
      have := Wire.beNat_lt [b0, b1, b2, b3]; simpa using this
    simp only [List.map_cons, List.map_nil] at h2 h4
    rw [h2, h4, settingOkB_iff role _ _ hlt2 hlt4, allSettingsOkB_iff role rest]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => by
    simp [allSettingsOkB, Http2.decodeSettings]

/-- The settings octets `b` and count `c` that `check_settings` accepts from
a writer of role `r`. -/
def SettingsOk (r : Http2.Role) (b : List U8) (c : Nat) : Prop :=
  b.length % 6 = 0 ∧ (∀ p ∈ Http2.decodeSettings (octs b), Http2.settingSendViolations r p = []) ∧
    b.length / 6 = c

instance (r : Http2.Role) (b : List U8) (c : Nat) : Decidable (SettingsOk r b c) := by
  unfold SettingsOk; infer_instance

theorem settingsRawOkB_iff (role : http2.Role) (b : List U8) (c : Nat) :
    settingsRawOkB role b c = true ↔ SettingsOk (roleOf role) b c := by
  simp only [settingsRawOkB, SettingsOk, Bool.and_eq_true, decide_eq_true_eq,
    allSettingsOkB_iff role b, and_assoc]

/-- What `emit_payload` accepts, from the storage `st` and the fixed fields
`fb` so far: the frame type, the content span, and the fixed fields. -/
def payN (role : http2.Role) (f : http2.Frame) (st : List U8) (fb : List U8) :
    Option (Nat × Option fictionet_codec.parse.Span × List U8) :=
  match f.payload with
  | .Data d _ => some (0, some d, fb)
  | .Headers frag pri _ =>
    if pri.isSome = bitN f.flags.val 5 then
      some (1, some frag, fb ++ (match pri with | some d => http2.Dependency.bytes d | none => []))
    else none
  | .Priority d => some (2, none, fb ++ http2.Dependency.bytes d)
  | .Reset c => some (3, none, fb ++ (core.num.U32.to_be_bytes c).val)
  | .Settings l =>
    if Inside l.span st ∧ SettingsOk (roleOf role) (bytesOf l.span st) l.count.val then
      some (4, some l.span, fb)
    else none
  | .PushPromise pr frag _ =>
    if pr.val = 0 ∨ 2147483647 < pr.val then none
    else some (5, some frag, fb ++ (core.num.U32.to_be_bytes pr).val)
  | .Ping a => some (6, none, fb ++ a.val)
  | .GoAway last code dbg =>
    if 2147483647 < last.val then none
    else some (7, some dbg, fb ++ (core.num.U32.to_be_bytes last).val ++ (core.num.U32.to_be_bytes code).val)
  | .WindowUpdate n =>
    if n.val = 0 ∨ 2147483647 < n.val then none
    else some (8, none, fb ++ (core.num.U32.to_be_bytes n).val)
  | .Continuation sp => some (9, some sp, fb)
  | .Unknown k b => if k.val ≤ 9 then none else some (k.val, some b, fb)

theorem payRawN_eq_payN (role : http2.Role) (f : http2.Frame) (st fb : List U8) :
    payRawN role f st fb = payN role f st fb := by
  unfold payRawN payN
  cases f.payload with
  | Settings l =>
    simp only [settingsRawOkB_iff]
  | _ => rfl

theorem payN_kind_lt {role : http2.Role} {f : http2.Frame} {st fb : List U8}
    {kind : Nat} {sp : Option fictionet_codec.parse.Span} {fb' : List U8}
    (h : payN role f st fb = some (kind, sp, fb')) : kind < 256 := by
  unfold payN at h
  cases hp : f.payload
  all_goals
    rw [hp] at h
    dsimp only at h
    try split_ifs at h
    try (simp only [Option.some.injEq, Prod.mk.injEq] at h)
    try (obtain ⟨rfl, -, -⟩ := h; first | omega | exact u8_lt _)

/-- The header `finish_emitter` accepts: the reader's fixed-field rules on
it (`fieldsN`) and the sender's (`sendValid`, the largest
SETTINGS_MAX_FRAME_SIZE, the reserved bit unset). -/
def HdrOk (l k fl s : Nat) : Prop :=
  (∃ w, fieldsN 16777215 l k fl s = .Ok w) ∧
    Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader l k fl s) = true

instance (l k fl s : Nat) : Decidable (HdrOk l k fl s) := by
  unfold HdrOk
  cases h : fieldsN 16777215 l k fl s with
  | Ok w =>
    exact if hs : Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader l k fl s) = true
      then isTrue ⟨⟨w, rfl⟩, hs⟩ else isFalse (fun ⟨_, h2⟩ => hs h2)
  | Err e => exact isFalse (fun ⟨⟨w, hw⟩, _⟩ => by cases hw)

theorem hdrRawOkB_iff (l k fl s : Nat) (hk : k < 256) (hf : fl < 256) :
    hdrRawOkB l k fl s = true ↔ HdrOk l k fl s := by
  simp only [hdrRawOkB, HdrOk, sendValid_eq l k fl s hk hf, Bool.and_eq_true]
  cases h : fieldsN 16777215 l k fl s with
  | Ok w => simp only [true_and]; exact ⟨fun h' => ⟨⟨w, rfl⟩, h'⟩, fun ⟨_, h'⟩ => h'⟩
  | Err e => simp only [Bool.false_eq_true, false_and, false_iff]; rintro ⟨⟨w, hw⟩, -⟩; cases hw

/-- What `Frame::emitter` writes for a frame from the storage `st`: its
type, fixed fields, content and padding, or `none` for a refusal. -/
def writeN (role : http2.Role) (f : http2.Frame) (st : List U8) :
    Option (Nat × List U8 × List U8 × List U8) :=
  match padN f st with
  | none => none
  | some (fb, pad) =>
    match payN role f st fb with
    | none => none
    | some (kind, sp, fb') =>
      match contentN sp st with
      | none => none
      | some c =>
        if HdrOk (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val then
          some (kind, fb', c, pad)
        else none

theorem writeRawN_eq_writeN (role : http2.Role) (f : http2.Frame) (st : List U8) :
    writeRawN role f st = writeN role f st := by
  unfold writeRawN writeN
  cases padN f st with
  | none => rfl
  | some fp =>
    obtain ⟨fb, pad⟩ := fp
    dsimp only
    rw [payRawN_eq_payN]
    cases hp : payN role f st fb with
    | none => rfl
    | some kq =>
      obtain ⟨kind, sp, fb'⟩ := kq
      dsimp only
      have hk := payN_kind_lt hp
      cases contentN sp st with
      | none => rfl
      | some c =>
        dsimp only
        by_cases hok : HdrOk (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val
        · have hraw := (hdrRawOkB_iff _ _ _ _ hk (u8_lt f.flags)).mpr hok
          simp [hok, hraw]
        · have hraw : hdrRawOkB (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val = false := by
            cases hb : hdrRawOkB (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val
            · rfl
            · exact absurd ((hdrRawOkB_iff _ _ _ _ hk (u8_lt f.flags)).mp hb) hok
          simp [hok, hraw]

/-- RFC-level properties of the `PutFrame` returned by `Frame::emitter`. -/
structure EmitSpecOut (f : http2.Frame) (kind : Nat) (fb c pad : List U8) (e : http2.PutFrame) : Prop where
  hdrOk : HdrOk (fb.length + c.length + pad.length) kind f.flags.val f.stream.val
  headerBytes : octs e.header.bytes.val =
    Http2.encodeHeader (mkFrameHeader (fb.length + c.length + pad.length) kind f.flags.val f.stream.val)
  headerAt : e.header.at.val = 0
  atEq : e.at.val = 0
  lenEq : e.len.val = fb.length
  fieldsEq : e.fields.val.take e.len.val = fb
  contentEq : e.content.rest.val = c
  paddingEq : e.padding.rest.val = pad

theorem writeN_kind_lt {role : http2.Role} {f : http2.Frame} {st : List U8}
    {kind : Nat} {fb c pad : List U8}
    (h : writeN role f st = some (kind, fb, c, pad)) : kind < 256 := by
  unfold writeN at h
  cases hpad : padN f st with
  | none => rw [hpad] at h; cases h
  | some fp =>
    obtain ⟨fb0, pad0⟩ := fp
    rw [hpad] at h
    dsimp only at h
    cases hp : payN role f st fb0 with
    | none => rw [hp] at h; cases h
    | some kq =>
      obtain ⟨k', sp, fb'⟩ := kq
      rw [hp] at h
      dsimp only at h
      cases hc : contentN sp st with
      | none => rw [hc] at h; cases h
      | some c0 =>
        rw [hc] at h
        dsimp only at h
        split_ifs at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -, -⟩ := h
        exact payN_kind_lt hp

theorem emitter_spec (role : http2.Role) (f : http2.Frame) (st : Slice U8) :
    http2.Frame.emitter f role st ⦃ r =>
      match writeN role f st.val, r with
      | some (kind, fb, c, pad), .Ok e => EmitSpecOut f kind fb c pad e
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  apply WP.spec_mono (emitter_effect role f st)
  intro r hr
  rw [writeRawN_eq_writeN] at hr
  cases hw : writeN role f st.val with
  | none => rw [hw] at hr; cases r <;> exact hr
  | some W =>
    obtain ⟨kind, fb, c, pad⟩ := W
    have hk := writeN_kind_lt hw
    rw [hw] at hr
    rcases r with e | err
    · have hok := (hdrRawOkB_iff _ _ _ _ hk (u8_lt f.flags)).mp hr.hdrOk
      have hbytes : octs e.header.bytes.val =
          Http2.encodeHeader (mkFrameHeader (fb.length + c.length + pad.length) kind f.flags.val f.stream.val) := by
        rw [hr.headerBytes, hdrWireBytes_octs]
        have hu8 : (u8 kind).val = kind := by rw [u8_val]; exact Nat.mod_eq_of_lt (by omega)
        rw [hu8]
      exact { hdrOk := hok, headerBytes := hbytes, headerAt := hr.headerAt, atEq := hr.atEq,
              lenEq := hr.lenEq, fieldsEq := hr.fieldsEq, contentEq := hr.contentEq,
              paddingEq := hr.paddingEq }
    · exact hr

end ProtoHttp2
