import FictionetProtoHttp2Pz
import Http2.Facts.Core
import CodecMeaning.Equality
import PzBe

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

/-! ## Splitting off a fixed number of octets -/

theorem split_short (N : Usize) (s : Slice U8) (h : s.val.length < N.val) :
    fictionet_pz.split N s = ok none := by
  simp only [Pz.split_eq, Slice.length, h, ↓reduceDIte]

theorem split_long (N : Usize) (s : Slice U8) (h : N.val ≤ s.val.length) :
    ∃ a : Std.Array U8 N, fictionet_pz.split N s = ok (some (a, s.drop N)) ∧
      a.val = s.val.take N.val := by
  have hn : ¬ s.length < N.val := by simp only [Slice.length]; omega
  exact ⟨Pz.headOf N s hn, by simp only [Pz.split_eq, hn, ↓reduceDIte], Pz.headOf_val N s hn⟩

/-! ## The preface (§3.4) -/

theorem preface_octets : http2.PREFACE.val.map oct = Http2.clientMagic := by
  unfold http2.PREFACE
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
  unfold http2.Preface.parse
  by_cases h : s.val.length < 24
  · refine ⟨.Err .Cut, by simp [split_short 24#usize s h], h⟩
  · have hl : 24 ≤ s.val.length := by omega
    obtain ⟨a, hsplit, ha⟩ := split_long 24#usize s hl
    have hm : (http2.Preface.ofBytes a).magic.val = s.val.take 24 := by
      have := http2.Preface.read_write a
      simp only [http2.Preface.bytes] at this
      rw [this, ha]
      rfl
    by_cases he : s.val.take 24 = http2.PREFACE.val
    · refine ⟨.Ok (http2.Preface.ofBytes a, s.drop 24#usize), ?_, ?_⟩
      · simp [hsplit, http2.Preface.pz_read_eq, CodecMeaning.byte_array_eq_value, hm, he]
      · refine ⟨?_, ?_, ?_⟩
        · rw [he]; exact preface_octets
        · rw [hm, he]; exact preface_octets
        · simp [Slice.drop]
    · refine ⟨.Err .Preface, ?_, hl, ?_⟩
      · have hne : (s.val.take 24 == http2.PREFACE.val) = false := by simpa using he
        simp [hsplit, http2.Preface.pz_read_eq, CodecMeaning.byte_array_eq_value, hm, he]
      · intro hc
        apply he
        apply octs_inj
        rw [preface_octets]
        exact hc

/-! ## One setting (§6.5.1, §6.5.2) -/

/-- The refusal `setting_fault` gives a setting, by its numbers. -/
def faultOf (i v : Nat) : Option http2.Error :=
  if i = 2 ∧ 1 < v then some .Setting
  else if i = 4 ∧ 2147483647 < v then some .SettingWindow
  else if i = 5 ∧ (v < 16384 ∨ 16777215 < v) then some .Setting
  else none

theorem faultOf_cases (i v : Nat) :
    faultOf i v = none ∨ faultOf i v = some .Setting ∨ faultOf i v = some .SettingWindow := by
  unfold faultOf
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

/-- What `setting_fault` refuses: ENABLE_PUSH above 1, INITIAL_WINDOW_SIZE
above 2^31-1, MAX_FRAME_SIZE outside 2^14 to 2^24-1; nothing else. -/
theorem setting_fault_eq (id : U16) (v : U32) :
    http2.setting_fault id v = ok (faultOf id.val v.val) := by
  have c1 : (UScalar.cast .U32 (16384#usize)) = 16384#u32 := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have c2 : (UScalar.cast .U32 (16777215#usize)) = 16777215#u32 := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  unfold http2.setting_fault faultOf
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val, http2.MAX_WINDOW,
    http2.DEFAULT_FRAME_SIZE, http2.MAX_FRAME_SIZE, lift] <;> split_ifs <;> simp_all
  all_goals omega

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

/-- §6.5.2, the value rules that hold whatever the receiver's role: a
setting `faultOf` passes has no violation for a server, and one it refuses
has, for either role, a violation of the code of the refusal. -/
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

theorem setting_validate_eq (a : Std.Array U8 2#usize) (c : Std.Array U8 4#usize) :
    http2.Setting.validate ⟨a, c⟩ = ok
      (match faultOf (core.num.U16.from_be_bytes a).val (core.num.U32.from_be_bytes c).val with
       | none => .Ok ()
       | some e => .Err e) := by
  unfold http2.Setting.validate http2.setting_refusal
  simp only [Pz.u16_get, Pz.u32_get, bind_ok, setting_fault_eq]
  cases faultOf (core.num.U16.from_be_bytes a).val (core.num.U32.from_be_bytes c).val <;>
    simp [core.option.Option.is_none]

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
  unfold http2.Setting.parse
  by_cases h : s.val.length < 6
  · refine ⟨.Err .Cut, by simp [split_short 6#usize s h], h⟩
  · have hl : 6 ≤ s.val.length := by omega
    obtain ⟨a, hsplit, hv⟩ := split_long 6#usize s hl
    have hv' : s.val.take 6 = a.val := by rw [hv]; rfl
    obtain ⟨l, hlv⟩ : ∃ l, a.val = l := ⟨_, rfl⟩
    have ha : l.length = 6 := by rw [← hlv]; simp
    match l, hlv, ha with
    | [b0, b1, b2, b3, b4, b5], hlv, _ =>
      have hst : http2.Setting.ofBytes a =
          ⟨Std.Array.make 2#usize [b0, b1], Std.Array.make 4#usize [b2, b3, b4, b5]⟩ := by
        simp [http2.Setting.ofBytes, hlv]
      have hid : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b0, b1])).val =
          b0.val * 256 + b1.val := Pz.be16_val b0 b1
      have hval : (core.num.U32.from_be_bytes (Std.Array.make 4#usize [b2, b3, b4, b5])).val =
          ((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val := Pz.be32_val b2 b3 b4 b5
      have hdec : Http2.decodeSettings (octs (s.val.take 6)) =
          [⟨b0.val * 256 + b1.val, ((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val⟩] := by
        rw [hv', hlv]
        simp [Http2.decodeSettings, Http2.beNat]
      have hrfc := faultOf_rfc (b0.val * 256 + b1.val)
        (((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val)
      have hvalid := setting_validate_eq (Std.Array.make 2#usize [b0, b1])
        (Std.Array.make 4#usize [b2, b3, b4, b5])
      rw [hid, hval] at hvalid
      have hrun : ∀ r, http2.Setting.validate (http2.Setting.ofBytes a) = ok r →
          (do
            let setting ← http2.Setting.pz_read a
            let r ← http2.Setting.validate setting
            match r with
            | core.result.Result.Ok _ => ok (core.result.Result.Ok (setting, s.drop 6#usize))
            | core.result.Result.Err e => ok (core.result.Result.Err e)) =
          ok (match r with
            | .Ok _ => core.result.Result.Ok (http2.Setting.ofBytes a, s.drop 6#usize)
            | .Err e => .Err e) := by
        intro r hr
        rw [http2.Setting.pz_read_eq, bind_ok, hr, bind_ok]
        cases r <;> rfl
      rw [← hst] at hvalid
      rcases faultOf_cases (b0.val * 256 + b1.val)
          (((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val) with hf | hf | hf <;>
        rw [hf] at hvalid hrfc <;> simp only at hvalid
      · refine ⟨.Ok (http2.Setting.ofBytes a, s.drop 6#usize), ?_, hl, by simp [Slice.drop], ?_⟩
        · simp only [hsplit, bind_ok]
          exact hrun _ hvalid
        · rw [hst, hid, hval]
          exact ⟨hdec, hrfc⟩
      · refine ⟨.Err .Setting, by simp only [hsplit, bind_ok]; exact hrun _ hvalid, hl, _, hdec,
          fun role => ?_⟩
        obtain ⟨w, hw, hc⟩ := hrfc role
        exact ⟨w, hw, by simp only [codeOf] at hc ⊢; exact hc.symm⟩
      · refine ⟨.Err .SettingWindow, by simp only [hsplit, bind_ok]; exact hrun _ hvalid, hl, _,
          hdec, fun role => ?_⟩
        obtain ⟨w, hw, hc⟩ := hrfc role
        exact ⟨w, hw, by simp only [codeOf] at hc ⊢; exact hc.symm⟩
    | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h
    | [_, _, _, _, _], _, h | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => simp at h

end ProtoHttp2
