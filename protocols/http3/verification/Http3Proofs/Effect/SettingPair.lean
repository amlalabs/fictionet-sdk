import Http3Proofs.Effect.ReadPair
import Http3Proofs.Lemmas.SettingsSpec

set_option autoImplicit false

/-! # Effect lemmas for `http3.Setting`, `http3.SettingList`, and `http3.Settings` helpers

Single owning `Effect` module for:
- `http3.Setting.Insts.Fictionet_proto_http3Http3Pair.first`, `.second`, `.of`
- `http3.Setting.parser`, `http3.setting.ENABLE_CONNECT_PROTOCOL`
- `http3.SettingList.new`, `http3.Settings.shifted`, `http3.Settings.size`
- `http3.MAX_SETTINGS_BYTES`, `http3.MAX_SETTINGS` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair

namespace Http3Rfc.Settings

/-- The pair rules of a setting. -/
noncomputable abbrev SPI := http3.Setting.Insts.Fictionet_proto_http3Http3Pair

theorem reserved_iff (n : Nat) : Http3Spec.isReservedH2Setting n = true ↔ 2 ≤ n ∧ n ≤ 5 := by
  simp only [Http3Spec.isReservedH2Setting, Bool.or_eq_true, beq_iff_eq]
  omega

theorem setting_first (x : quic.varint.VarInt) :
    SPI.first x = ok (if Http3Spec.isReservedH2Setting x.value.val then
      .Err (.Http2Setting x.value) else .Ok ()) := by
  simp only [http3.Setting.Insts.Fictionet_proto_http3Http3Pair.first]
  by_cases h : Http3Spec.isReservedH2Setting x.value.val = true
  · obtain ⟨h1, h2⟩ := (reserved_iff _).mp h
    have h1' : 2#u64 ≤ x.value := by scalar_tac
    have h2' : x.value ≤ 5#u64 := by scalar_tac
    simp [h1', h2', h]
  · have h' := (not_congr (reserved_iff _)).mp h
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : 2 ≤ x.value.val
    · have h1' : 2#u64 ≤ x.value := by scalar_tac
      have h2' : ¬ x.value ≤ 5#u64 := by scalar_tac
      simp [h1', h2']
    · have h1' : ¬ 2#u64 ≤ x.value := by scalar_tac
      simp [h1']

theorem setting_second (x y : quic.varint.VarInt) :
    SPI.second x y = ok (if x.value.val = 8 ∧ 1 < y.value.val then .Err .SettingValue
      else .Ok ()) := by
  simp only [http3.Setting.Insts.Fictionet_proto_http3Http3Pair.second,
    http3.setting.ENABLE_CONNECT_PROTOCOL]
  by_cases h8 : x.value.val = 8
  · have : x.value = 8#u64 := UScalar.eq_of_val_eq h8
    by_cases h1 : 1 < y.value.val
    · have h1' : ¬ y.value ≤ 1#u64 := by scalar_tac
      simp [this, h1', h1]
    · have h1' : y.value ≤ 1#u64 := by scalar_tac
      simp [this, h1', h1]
  · have : x.value ≠ 8#u64 := fun e => h8 (by rw [e]; rfl)
    simp [this, h8]

theorem setting_of (x y : quic.varint.VarInt) :
    SPI.of x y = ok { http3.Setting.EMPTY with id := x, value := y } := rfl

theorem first_total (x : quic.varint.VarInt) : ∃ r, SPI.first x = ok r := ⟨_, setting_first x⟩
theorem second_total (x y : quic.varint.VarInt) : ∃ r, SPI.second x y = ok r :=
  ⟨_, setting_second x y⟩
theorem of_total (x y : quic.varint.VarInt) : ∃ t, SPI.of x y = ok t := ⟨_, setting_of x y⟩

theorem setting_parser_eq : http3.Setting.parser = http3.ReadPair.new SPI := rfl

theorem max_bytes : http3.MAX_SETTINGS_BYTES = ok 2048#usize := by
  unfold http3.MAX_SETTINGS_BYTES http3.MAX_SETTINGS
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.mul_spec (x := 128#usize) (y := 16#usize)
    (by have := usize_big; scalar_tac))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv]
  rfl

theorem settingList_new_eq (sp : fictionet_codec.parse.Span) (cnt : Usize) :
    http3.SettingList.new sp cnt = ok { http3.SettingList.EMPTY with span := sp, count := cnt } := rfl

theorem settings_shifted_spec (st : http3.Settings) (d a b : Usize)
    (ha : Usize.checked_add st.entries.span.start d = some a)
    (hb : Usize.checked_add st.entries.span.end d = some b) :
    http3.Settings.shifted st d =
      ok (.Ok { http3.Settings.EMPTY with entries := { http3.SettingList.EMPTY with
        span := { fictionet_codec.parse.Span.EMPTY with start := a, «end» := b },
        count := st.entries.count } }) := by
  simp only [http3.Settings.shifted, span_shifted_spec _ _ _ _ ha hb, core.option.Option.ok_or,
    Library.result_branch_ok, settingList_new_eq, bind_ok]

theorem settings_size_eq (st : http3.Settings) :
    http3.Settings.size st = fictionet_codec.parse.Span.len st.entries.span := rfl

end Http3Rfc.Settings
