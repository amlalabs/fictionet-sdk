import Http2Proofs.Effect.Constants
import Http2.Facts.Core

/-! # The connection preface and one setting against RFC 9113

Two of the crate's parsers, against `Http2ProtoSpec` (`rfc/http2`):

* `preface_rfc`: `Preface::parse` accepts exactly the octets that start
  with the client magic of RFC 9113 §3.4 (`Http2.clientMagic`), refuses
  fewer than 24 octets as cut and any other 24 as an invalid preface.
* `setting_parse_rfc`: `Setting::parse` reads the six octets of one setting
  as §6.5.1 lays them out (`Http2.decodeSettings`), accepts exactly the
  values §6.5.2 allows from a client (`Http2.settingValueViolations`), and
  refuses any other value with the error code the RFC requires for it,
  whatever the role of the receiver. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

namespace ProtoHttp2

/-- The spec's octet for a translated octet: the same bits. -/
abbrev oct (b : U8) : UInt8 := ⟨b.bv⟩

theorem oct_toNat (b : U8) : (oct b).toNat = b.val := rfl

theorem oct_inj : Function.Injective oct := by
  intro a b h
  have hb : a.bv = b.bv := congrArg UInt8.toBitVec h
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, hb]

theorem octs_inj {l l' : List U8} (h : l.map oct = l'.map oct) : l = l' :=
  (List.map_injective_iff.mpr oct_inj) h

/-! ## The preface (§3.4) -/

theorem preface_octets : http2.PREFACE.val.map oct = Http2.clientMagic := by
  rw [preface_val]
  decide

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- §3.4: `Preface::parse` accepts exactly the octets that start with the
24-octet client magic, with the octets after it as the rest. Fewer than 24
octets are cut, and 24 others are an invalid preface. -/
theorem preface_rfc (s : Slice U8) :
    ∃ r, http2.Preface.parse s = ok r ∧
      match r with
      | .Ok (p, after) => octs (s.val.take 24) = Http2.clientMagic ∧
          octs p.magic.val = Http2.clientMagic ∧ after.val = s.val.drop 24
      | .Err .Cut => s.val.length < 24
      | .Err .Preface => 24 ≤ s.val.length ∧ octs (s.val.take 24) ≠ Http2.clientMagic
      | .Err _ => False := by
  obtain ⟨r, hr, hm⟩ := preface_parse_effect s
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok p =>
    obtain ⟨p, after⟩ := p
    obtain ⟨h1, h2, h3⟩ := hm
    refine ⟨?_, ?_, h3⟩
    · rw [h1]; exact preface_octets
    · rw [h2]; exact preface_octets
  | Err e =>
    cases e with
    | Cut => exact hm
    | Preface =>
      obtain ⟨hl, hne⟩ := hm
      refine ⟨hl, fun hc => hne (octs_inj (by rw [preface_octets]; exact hc))⟩
    | _ => exact hm

/-! ## One setting (§6.5.1, §6.5.2) -/

/-- The RFC error code of each refusal the crate's readers give, `none` for
the refusals they never give. -/
def codeOf : http2.Error → Option Http2.ErrorCode
  | .Length => some .frameSizeError
  | .Stream => some .protocolError
  | .Padding => some .protocolError
  | .PaddingOctets => some .protocolError
  | .Setting => some .protocolError
  | .SettingWindow => some .flowControlError
  | .Window => some .protocolError
  | _ => none

theorem ofNat_push {i : Nat} (h : Http2.SettingId.ofNat i = .enablePush) : i = 2 := by
  unfold Http2.SettingId.ofNat at h; split at h <;> simp_all

theorem ofNat_window {i : Nat} (h : Http2.SettingId.ofNat i = .initialWindowSize) : i = 4 := by
  unfold Http2.SettingId.ofNat at h; split at h <;> simp_all

theorem ofNat_frame {i : Nat} (h : Http2.SettingId.ofNat i = .maxFrameSize) : i = 5 := by
  unfold Http2.SettingId.ofNat at h; split at h <;> simp_all

theorem faultOf_rfc (i v : Nat) :
    match faultOf i v with
    | none => Http2.settingValueViolations .server ⟨i, v⟩ = []
    | some e => ∀ role, ∃ w ∈ Http2.settingValueViolations role ⟨i, v⟩,
        codeOf e = some w.code := by
  unfold faultOf
  by_cases h2 : i = 2
  · subst h2
    by_cases hv : 1 < v
    · simp only [hv, and_self, ↓reduceIte]
      intro role
      refine ⟨⟨.enablePushValue, .connection, .protocolError, true⟩, ?_, rfl⟩
      unfold Http2.settingValueViolations
      simp only [Http2.SettingId.ofNat]
      simp only [hv, ↓reduceIte]
      simp [Http2.Violation.conn]
    · simp only [hv, and_false, ↓reduceIte, show (2 : Nat) ≠ 4 by decide,
        show (2 : Nat) ≠ 5 by decide, false_and]
      unfold Http2.settingValueViolations
      simp only [Http2.SettingId.ofNat]
      simp only [hv, ↓reduceIte]
      simp
  · by_cases h4 : i = 4
    · subst h4
      by_cases hv : 2147483647 < v
      · simp only [h2, false_and, ↓reduceIte, hv, and_self]
        intro role
        refine ⟨⟨.initialWindowSizeValue, .connection, .flowControlError, true⟩, ?_, rfl⟩
        unfold Http2.settingValueViolations
        simp only [Http2.SettingId.ofNat]
        simp only [Http2.maxWindow, show v > 2 ^ 31 - 1 by omega, ↓reduceIte]
        simp [Http2.Violation.conn]
      · simp only [h2, false_and, ↓reduceIte, hv, and_false, show (4 : Nat) ≠ 5 by decide]
        unfold Http2.settingValueViolations
        simp only [Http2.SettingId.ofNat]
        simp only [Http2.maxWindow, show ¬ v > 2 ^ 31 - 1 by omega, ↓reduceIte]
    · by_cases h5 : i = 5
      · subst h5
        by_cases hv : v < 16384 ∨ 16777215 < v
        · simp only [h2, h4, false_and, ↓reduceIte, hv, and_self]
          intro role
          refine ⟨⟨.maxFrameSizeValue, .connection, .protocolError, true⟩, ?_, rfl⟩
          unfold Http2.settingValueViolations
          simp only [Http2.SettingId.ofNat]
          rcases hv with hv | hv
          · simp [Http2.minMaxFrameSize, Http2.maxMaxFrameSize, Http2.Violation.conn, hv]
          · simp [Http2.minMaxFrameSize, Http2.maxMaxFrameSize, Http2.Violation.conn, hv]
        · simp only [h2, h4, false_and, ↓reduceIte, hv, and_false]
          unfold Http2.settingValueViolations
          simp only [Http2.SettingId.ofNat]
          have hlo : ¬ v < 16384 := fun h => hv (Or.inl h)
          have hhi : ¬ 16777215 < v := fun h => hv (Or.inr h)
          simp [Http2.minMaxFrameSize, Http2.maxMaxFrameSize, hlo, hhi]
      · simp only [h2, h4, h5, false_and, ↓reduceIte]
        unfold Http2.settingValueViolations
        cases hs : Http2.SettingId.ofNat i with
        | enablePush => exact absurd (ofNat_push hs) h2
        | initialWindowSize => exact absurd (ofNat_window hs) h4
        | maxFrameSize => exact absurd (ofNat_frame hs) h5
        | _ => rfl

/-- §6.5.1: `Setting::parse` reads the six octets of one setting as the
spec's `decodeSettings` does. It accepts exactly the values §6.5.2 allows
from a client; a refusal is a violation of the code of the refusal for
either role, and fewer than six octets are cut. -/
theorem setting_parse_rfc (s : Slice U8) :
    ∃ r, http2.Setting.parse s = ok r ∧
      match r with
      | .Ok (st, after) => 6 ≤ s.val.length ∧ after.val = s.val.drop 6 ∧
          Http2.decodeSettings (octs (s.val.take 6)) =
            [⟨(core.num.U16.from_be_bytes st.id).val, (core.num.U32.from_be_bytes st.value).val⟩] ∧
          Http2.settingValueViolations .server
            ⟨(core.num.U16.from_be_bytes st.id).val, (core.num.U32.from_be_bytes st.value).val⟩ = []
      | .Err .Cut => s.val.length < 6
      | .Err e => 6 ≤ s.val.length ∧ ∃ p, Http2.decodeSettings (octs (s.val.take 6)) = [p] ∧
          ∀ role, ∃ w ∈ Http2.settingValueViolations role p,
            some w.code = (match e with
              | .Setting => some .protocolError
              | .SettingWindow => some .flowControlError
              | _ => none) := by
  obtain ⟨r, hr, hm⟩ := setting_parse_effect s
  refine ⟨r, hr, ?_⟩
  by_cases h : s.val.length < 6
  · simp only [h, ↓reduceIte] at hm
    subst hm
    exact h
  · have hl : 6 ≤ s.val.length := by omega
    simp only [h, ↓reduceIte] at hm
    obtain ⟨l, hlv⟩ : ∃ l, s.val.take 6 = l := ⟨_, rfl⟩
    have ha : l.length = 6 := by rw [← hlv]; simp; omega
    match l, hlv, ha with
    | [b0, b1, b2, b3, b4, b5], hlv, _ =>
      have ht2 : s.val.take 2 = [b0, b1] := by
        have := congrArg (List.take 2) hlv
        rw [List.take_take, min_eq_left (by decide)] at this
        simpa using this
      have hd2 : (s.val.drop 2).take 4 = [b2, b3, b4, b5] := by
        have := congrArg (List.drop 2) hlv
        rw [List.drop_take] at this
        simpa using this
      have hbe2 : Wire.beNat (s.val.take 2) = b0.val * 256 + b1.val := by
        rw [ht2]; simp [Wire.beNat]
      have hbe4 : Wire.beNat ((s.val.drop 2).take 4) =
          ((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val := by
        rw [hd2]; simp [Wire.beNat]
      have hdec : Http2.decodeSettings (octs (s.val.take 6)) =
          [⟨b0.val * 256 + b1.val, ((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val⟩] := by
        rw [hlv]
        simp [Http2.decodeSettings, Http2.beNat]
      rw [hbe2, hbe4] at hm
      have hrfc := faultOf_rfc (b0.val * 256 + b1.val)
        (((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val)
      rcases faultOf_cases (b0.val * 256 + b1.val)
          (((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val) with hf | hf | hf
      · rw [hf] at hm hrfc
        obtain ⟨sp⟩ := hm
        rw [sp.eq]
        refine ⟨hl, sp.afterEq, ?_, ?_⟩
        · rw [sp.idEq, sp.valEq]; exact hdec
        · rw [sp.idEq, sp.valEq]; exact hrfc
      · rw [hf] at hm hrfc
        subst hm
        refine ⟨hl, _, hdec, fun role => ?_⟩
        obtain ⟨w, hw, hc⟩ := hrfc role
        exact ⟨w, hw, by simp only [codeOf] at hc ⊢; exact hc.symm⟩
      · rw [hf] at hm hrfc
        subst hm
        refine ⟨hl, _, hdec, fun role => ?_⟩
        obtain ⟨w, hw, hc⟩ := hrfc role
        exact ⟨w, hw, by simp only [codeOf] at hc ⊢; exact hc.symm⟩
    | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h
    | [_, _, _, _, _], _, h | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => simp at h

end ProtoHttp2
