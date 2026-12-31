import DhcpEngine.Lemmas.Server.Lib

/-! # `config::param_sound`, the one place proofs read it

`param_sound config code value`: a configured parameter is a configuration code other than T1
and T2, at most 255 octets, valid for its code (`option_valid` of its `octets`) and, for option
43, as `vendor_value_sound` asks; the answer says the first of these that fails.

Form: `ParamRun`, one constructor per answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `param_sound` answers, and why. -/
inductive ParamRun (c : server.config.Config) (code : U8) (value : server.config.Span) :
    core.result.Result Unit server.builder.ParameterError → Prop
  | code (h : values.configuration_code code = ok false) : ParamRun c code value (.Err .Code)
  | long (h : 255 < value.length.val) :
      ParamRun c code value (.Err (.Long value.length server.config.PARAMETER_MOST))
  | value (s) (octets : server.config.octets c.values value = ok s)
      (h : dhcp.option_valid code s = ok false) : ParamRun c code value (.Err .Value)
  | vendor (s) (octets : server.config.octets c.values value = ok s)
      (h : server.config.vendor_value_sound c.rules.several_vendor_items code s = ok false) :
      ParamRun c code value (.Err .VendorItems)
  | sound (s) (config : values.configuration_code code = ok true) (short : value.length.val ≤ 255)
      (octets : server.config.octets c.values value = ok s)
      (valid : dhcp.option_valid code s = ok true)
      (vendor : server.config.vendor_value_sound c.rules.several_vendor_items code s = ok true) :
      ParamRun c code value (.Ok ())

/-- The effect lemma of `config::param_sound`. -/
theorem param_sound_run {c : server.config.Config} {code : U8} {value : server.config.Span} {r}
    (h : server.config.param_sound c code value = ok r) : ParamRun c code value r := by
  unfold server.config.param_sound at h
  have hmost : server.config.PARAMETER_MOST.val = 255 := by simp [server.config.PARAMETER_MOST]
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .code hb
  simp only [↓reduceIte] at h
  split at h
  · rename_i hl
    cases ok_inj h
    exact .long (hmost ▸ hl)
  rename_i hl
  obtain ⟨s, hs, h⟩ := bind_ok_iff.1 h
  obtain ⟨b, hv, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .value s hs hv
  obtain ⟨b, hi, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .vendor s hs hi
  cases ok_inj h
  exact .sound s hb (hmost ▸ Nat.le_of_not_lt hl) hs hv hi

end DhcpServerEffect
