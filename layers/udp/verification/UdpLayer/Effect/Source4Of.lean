import FictionetLayerUdp
import UdpLayer.Effect.AddressList
import UdpLayer.Effect.SliceAny
import UdpLayer.Effect.Group4

/-! # `source4_of`, the one place proofs read it

`source4_of source4 addresses` is the interface's IPv4 source address:
`source4`, or while that is `0` the first of the host's IPv4 addresses that
is neither `0` nor a group address, or `0` when there is none (RFC 1122
section 3.2.1.3 (a)).

`source4_of_eq` states its answer from what the addresses read as
(`ReadsAs`). This is the only file that unfolds `source4_of` and
`source4_of_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- An IPv4 address the interface may take as its source: not `0`, not a
group address. -/
def source4Test (x : U32) : Bool := (x != 0#u32) && (¬ isGroup4 x)

/-- The interface's IPv4 source address for `source4` and the host's
addresses `a`. -/
def source4Of (source4 : U32) (a : AddressLists) : U32 :=
  if source4 != 0#u32 then source4 else (a.v4.val.find? source4Test).getD 0#u32

/-- `source4_of` answers `source4Of` of what the addresses read as. -/
theorem source4_of_eq {AD : Type} {inst : memory.AddressList AD} {ad : AD} {a : AddressLists}
    (reads : ReadsAs inst ad a) (source4 : U32) :
    source4_of inst source4 ad = ok (source4Of source4 a) := by
  have loop := find_loop_eq a.v4 source4Test 0#u32 (source4_of_loop a.v4)
    (fun i past => by
      rw [source4_of_loop]
      have : ¬ i < Slice.len a.v4 := by simpa [Slice.len_val] using past
      simp only [this, ↓reduceIte])
    (fun i i1 x below read inc => by
      conv_lhs => rw [source4_of_loop]
      have : i < Slice.len a.v4 := by simpa [Slice.len_val] using below
      simp only [this, ↓reduceIte, read, bind_ok, group4_eq, source4Test, inc]
      split <;> simp_all) 0#usize
  unfold source4_of source4Of
  split
  · rfl
  · rw [reads.ipv4, bind_ok, loop]
    rfl

end UdpEffect
