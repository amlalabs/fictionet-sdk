import FictionetEngineDhcp

/-! # `config::vendor_value_sound`, the one place proofs read it

`vendor_value_sound items code value`: an option 43 value of a server that
sends several vendor items is a run of encapsulated options
(`encapsulated`); any other value passes.

Form: straight-line (one outcome). `vendor_value_sound_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What an option 43 value must be: anything for a server that sends one
vendor item, encapsulated options for one that sends several. -/
def vendorValueCheck (items : server.config.VendorItems) (value : Slice U8) : Result Bool :=
  match items with
  | .One => ok true
  | .Several => dhcp.encapsulated value

/-- The effect lemma of `config::vendor_value_sound`. -/
theorem vendor_value_sound_eq (items : server.config.VendorItems) (code : U8) (value : Slice U8) :
    server.config.vendor_value_sound items code value =
      if code = 43#u8 then vendorValueCheck items value else ok true := by
  unfold server.config.vendor_value_sound
  by_cases h : code = 43#u8 <;> cases items <;> simp [h, vendorValueCheck]

end DhcpServerEffect
