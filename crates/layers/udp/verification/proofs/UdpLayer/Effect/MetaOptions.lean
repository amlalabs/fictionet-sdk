import FictionetLayerUdp

/-! # Effect of `Meta::options`

`options` is how many octets of IP options an entry's data starts with: those
a datagram is sent with, or the count the IP layer gave for one received.
`options_eq` states it as `optionsOf`. It is the only proof that unfolds
`Meta.options`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpQueue

/-- The octets of IP options the entry `m`'s data starts with. -/
def optionsOf (m : Meta) : Usize :=
  match m.entry with
  | .Outbound _ _ _ _ _ options => UScalar.cast .Usize options.len
  | .Datagram _ _ options => options

/-- `options` answers `optionsOf`. -/
theorem options_eq (m : Meta) : Meta.options m = ok (optionsOf m) := by
  unfold Meta.options optionsOf
  cases m.entry <;> rfl

end UdpQueue
