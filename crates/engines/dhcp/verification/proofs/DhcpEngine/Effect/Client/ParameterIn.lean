import FictionetEngineDhcp.Groups.values_Kind
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_parameter
import FictionetEngineDhcp.Groups.parameter_in
import FictionetEngineDhcp.Groups.values_valid

/-! # `parameter_in`, the one place proofs read it

Form: Run + iff (`ParameterInRun`, `parameter_in_effect`).

`parameter_in` answers whether the message carries a valid configuration
parameter `code`: a configuration code (`values.configuration_code`) the
index holds (`dhcp.Index.has`), located in the payload (`dhcp.locate`,
which may join it into the scratch slice), whose value is valid
(`values.valid`). `parameter_in_effect` states a run as `ParameterInRun`.
It is the only proof that unfolds `parameter_in`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (asRef : core.convert.AsRef B (Slice U8))

/-- A run of `parameter_in`: one constructor per outcome. -/
inductive ParameterInRun (idx : dhcp.Index) (sc : Slice U8) (m : Received B) (code : U8) :
    Bool × Slice U8 → Prop
  | not_config (config : values.configuration_code code = ok false) :
      ParameterInRun idx sc m code (false, sc)
  | not_held (config : values.configuration_code code = ok true)
      (has : dhcp.Index.has idx code = ok false) :
      ParameterInRun idx sc m code (false, sc)
  | absent {sl sc₁ : Slice U8} (config : values.configuration_code code = ok true)
      (has : dhcp.Index.has idx code = ok true) (bytes : asRef.as_ref m.payload = ok sl)
      (locate : dhcp.locate sl m.reading.overload idx code sc = ok (.Absent, sc₁)) :
      ParameterInRun idx sc m code (false, sc₁)
  | no_room {sl sc₁ : Slice U8} (config : values.configuration_code code = ok true)
      (has : dhcp.Index.has idx code = ok true) (bytes : asRef.as_ref m.payload = ok sl)
      (locate : dhcp.locate sl m.reading.overload idx code sc = ok (.NoRoom, sc₁)) :
      ParameterInRun idx sc m code (false, sc₁)
  | short {sl sc₁ : Slice U8} {pos n : Usize}
      (config : values.configuration_code code = ok true)
      (has : dhcp.Index.has idx code = ok true) (bytes : asRef.as_ref m.payload = ok sl)
      (locate : dhcp.locate sl m.reading.overload idx code sc = ok (.At pos n, sc₁))
      (gone : option_bytes sl pos n = ok none) :
      ParameterInRun idx sc m code (false, sc₁)
  | at_ {sl sc₁ s : Slice U8} {pos n : Usize} {b : Bool}
      (config : values.configuration_code code = ok true)
      (has : dhcp.Index.has idx code = ok true) (bytes : asRef.as_ref m.payload = ok sl)
      (locate : dhcp.locate sl m.reading.overload idx code sc = ok (.At pos n, sc₁))
      (value : option_bytes sl pos n = ok (some s))
      (valid : values.valid code s = ok b) :
      ParameterInRun idx sc m code (b, sc₁)
  | held {sl sc₁ s : Slice U8} {n : Usize} {b : Bool}
      (config : values.configuration_code code = ok true)
      (has : dhcp.Index.has idx code = ok true) (bytes : asRef.as_ref m.payload = ok sl)
      (locate : dhcp.locate sl m.reading.overload idx code sc = ok (.Held n, sc₁))
      (value : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sc₁
        { «end» := n } = ok s)
      (valid : values.valid code s = ok b) :
      ParameterInRun idx sc m code (b, sc₁)

/-- The effect lemma of `parameter_in`. -/
theorem parameter_in_effect (idx : dhcp.Index) (sc : Slice U8) (m : Received B) (code : U8)
    (r : Bool × Slice U8) :
    parameter_in asRef idx sc m code = ok r ↔ ParameterInRun asRef idx sc m code r := by
  unfold parameter_in
  constructor
  · intro h
    obtain ⟨b, hc, h⟩ := bind_eq_ok.mp h
    cases b with
    | false => rw [← ok_inj h]; exact .not_config hc
    | true =>
      obtain ⟨b1, hh, h⟩ := bind_eq_ok.mp h
      cases b1 with
      | false => rw [← ok_inj h]; exact .not_held hc hh
      | true =>
        obtain ⟨sl, hs, h⟩ := bind_eq_ok.mp h
        obtain ⟨⟨l, sc₁⟩, hl, h⟩ := bind_eq_ok.mp h
        cases l with
        | Absent => rw [← ok_inj h]; exact .absent hc hh hs hl
        | NoRoom => rw [← ok_inj h]; exact .no_room hc hh hs hl
        | At pos n =>
          obtain ⟨o, hv, h⟩ := bind_eq_ok.mp h
          cases o with
          | none => rw [← ok_inj h]; exact .short hc hh hs hl hv
          | some s =>
            obtain ⟨b2, hb, h⟩ := bind_eq_ok.mp h
            rw [← ok_inj h]
            exact .at_ hc hh hs hl hv hb
        | Held n =>
          obtain ⟨s, hv, h⟩ := bind_eq_ok.mp h
          obtain ⟨b2, hb, h⟩ := bind_eq_ok.mp h
          rw [← ok_inj h]
          exact .held hc hh hs hl hv hb
  · intro run
    cases run with
    | not_config hc => exact bind_eq_ok.mpr ⟨_, hc, rfl⟩
    | not_held hc hh => exact bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hh, rfl⟩⟩
    | absent hc hh hs hl =>
      exact bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hh, bind_eq_ok.mpr ⟨_, hs,
        bind_eq_ok.mpr ⟨_, hl, rfl⟩⟩⟩⟩
    | no_room hc hh hs hl =>
      exact bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hh, bind_eq_ok.mpr ⟨_, hs,
        bind_eq_ok.mpr ⟨_, hl, rfl⟩⟩⟩⟩
    | short hc hh hs hl hv =>
      simp only [hc, hh, hs, hl, hv, bind_ok, uncurry_apply_pair, ↓reduceIte]
    | at_ hc hh hs hl hv hb =>
      simp only [hc, hh, hs, hl, hv, hb, bind_ok, uncurry_apply_pair, ↓reduceIte]
    | held hc hh hs hl hv hb =>
      exact bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hh, bind_eq_ok.mpr ⟨_, hs,
        bind_eq_ok.mpr ⟨_, hl, bind_eq_ok.mpr ⟨_, hv, bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩⟩⟩⟩⟩

end DhcpEffect
