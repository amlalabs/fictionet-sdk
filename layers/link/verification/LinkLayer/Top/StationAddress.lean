import FictionetLayerLink

/-! # The addresses an Ethernet station cannot have

The condition the link's hardware address statements are written with. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Pure Ethernet-address validity check performed by `Link.new`. -/
def isInvalidEthAddress (medium : Medium) (address : Std.Array U8 6#usize) : Bool :=
  let isEth := match medium with | .Ethernet => true | .Ip => false
  let b0 := address.val[0]'(by rw [address.property]; decide)
  let b1 := address.val[1]'(by rw [address.property]; decide)
  let b2 := address.val[2]'(by rw [address.property]; decide)
  let b3 := address.val[3]'(by rw [address.property]; decide)
  let b4 := address.val[4]'(by rw [address.property]; decide)
  let b5 := address.val[5]'(by rw [address.property]; decide)
  let lowBit := b0 &&& 1#u8
  let allOr := ((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5
  isEth && ((lowBit != 0#u8) || decide (allOr = 0#u8))

end LinkEffect
