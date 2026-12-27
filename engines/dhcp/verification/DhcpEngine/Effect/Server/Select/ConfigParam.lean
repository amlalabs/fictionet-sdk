import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Table.SameKey
import DhcpEngine.Effect.Values.Decode

/-! # `select::config_param`, the one place proofs read it

`config_param code`: a configuration code, or the renewal and rebinding
times (`timer_code`; `isConfigParam`, RFC 2132 sections 3 to 9.12). `selected`: the codes
`parameters` carries, configuration codes but T1 and T2.

Form: straight-line (one outcome). `config_param_spec` is its equation
lemma, `timer_code_eq` that of `timer_code`; `config_param_sel` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerRecorded

/-- `select::timer_code`: T1 or T2. -/
theorem timer_code_eq (code : U8) :
    server.select.timer_code code = ok (decide (code = 58#u8) || decide (code = 59#u8)) := rfl

/-- `select::config_param` is the spec's `isConfigParam`. -/
theorem config_param_spec (code : U8) :
    server.select.config_param code = ok (Dhcp.isConfigParam (oct code)) := by
  unfold server.select.config_param
  rw [DhcpEngineValues.configuration_code_spec, bind_ok, timer_code_eq]
  by_cases h58 : code = 58#u8
  · subst h58; rfl
  by_cases h59 : code = 59#u8
  · subst h59; rfl
  have h58' : ((⟨code.bv⟩ : UInt8) != 58) = true := by
    simp only [bne_iff_ne, ne_eq]
    exact fun h => h58 (DhcpServerEffect.oct_inj (y := 58#u8) h)
  have h59' : ((⟨code.bv⟩ : UInt8) != 59) = true := by
    simp only [bne_iff_ne, ne_eq]
    exact fun h => h59 (DhcpServerEffect.oct_inj (y := 59#u8) h)
  rw [h58', h59', Bool.and_true, Bool.and_true]
  change (if Dhcp.isConfigParam (oct code) = true then ok true
    else ok (decide (code = 58#u8) || decide (code = 59#u8))) = _
  cases Dhcp.isConfigParam (oct code)
  · simp [h58, h59]
  · rfl

end DhcpServerRecorded

namespace DhcpServerParams

/-- The codes `parameters` carries: configuration codes but T1 and T2. -/
def selected (code : U8) : Bool :=
  Dhcp.isConfigParam (oct code) && code != 58#u8 && code != 59#u8

theorem config_param_sel (code : U8) :
    ∃ b, server.select.config_param code = ok b ∧
      (b && code != 58#u8 && code != 59#u8) = selected code :=
  ⟨_, DhcpServerRecorded.config_param_spec code, rfl⟩

end DhcpServerParams
