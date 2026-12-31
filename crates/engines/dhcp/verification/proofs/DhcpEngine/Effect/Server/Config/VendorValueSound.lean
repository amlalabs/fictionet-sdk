import FictionetEngineDhcp

/-! # `config::vendor_value_sound`, the one place proofs read it

`vendor_value_sound several code value`: an option 43 value of a server that
sends several vendor items is a run of encapsulated options
(`encapsulated`); any other value passes.

Form: straight-line (one outcome). `vendor_value_sound_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::vendor_value_sound`. -/
theorem vendor_value_sound_eq (several : Bool) (code : U8) (value : Slice U8) :
    server.config.vendor_value_sound several code value =
      if code = 43#u8 ∧ several = true then dhcp.encapsulated value else ok true := by
  unfold server.config.vendor_value_sound
  by_cases h : code = 43#u8 <;> cases several <;> simp [h]

end DhcpServerEffect
