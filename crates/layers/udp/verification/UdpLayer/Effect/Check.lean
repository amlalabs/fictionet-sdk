import FictionetLayerUdp
import UdpLayer.Effect.Holds

/-! # `check`, the one place proofs read it

`check source4 source6 addresses a` is the source check of a datagram from
`a`: `Held` when `a` is one of the host's valid local addresses (`holds`),
or, for an unspecified `a`, when the interface has a valid address of its
family to send from; `Unchecked` otherwise (RFC 1122 sections 3.2.1.3,
3.3.4.2, 4.1.3.6).

`check_eq` states its answer from what the addresses read as (`ReadsAs`).
This is the only file that unfolds `check`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether the source check of `x` holds. -/
def checkHeld (source4 : U32) (source6 : U128) (a : AddressLists) :
    fictionet_core.addresses.Address → Bool
  | .V4 o =>
    if core.num.U32.from_be_bytes o = 0#u32 then (source4 != 0#u32) && (¬ isGroup4 source4)
    else holdsOf source4 source6 a (.V4 o)
  | .V6 o =>
    if core.num.U128.from_be_bytes o = 0#u128 then (source6 != 0#u128) && (¬ isGroup6 source6)
    else holdsOf source4 source6 a (.V6 o)

/-- The source check of `x`. -/
def checkOf (source4 : U32) (source6 : U128) (a : AddressLists)
    (x : fictionet_core.addresses.Address) : SourceCheck :=
  if checkHeld source4 source6 a x then .Held else .Unchecked

/-- `check` answers `checkOf` of what the addresses read as. -/
theorem check_eq {AD : Type} {inst : memory.AddressList AD} {ad : AD} {a : AddressLists}
    (reads : ReadsAs inst ad a) (source4 : U32) (source6 : U128)
    (x : fictionet_core.addresses.Address) :
    check inst source4 source6 ad x = ok (checkOf source4 source6 a x) := by
  unfold check checkOf checkHeld
  cases x with
  | V4 o =>
    simp only [lift, bind_ok]
    split
    · simp only [group4_eq, bind_ok]
      split <;> rfl
    · simp only [holds_eq reads, bind_ok]
      split <;> rfl
  | V6 o =>
    simp only [lift, bind_ok]
    split
    · simp only [group6_eq, bind_ok]
      split <;> rfl
    · simp only [holds_eq reads, bind_ok]
      split <;> rfl

end UdpEffect
