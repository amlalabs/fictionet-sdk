import FictionetLayerUdp.Groups.source_ok
import UdpLayer.Effect.Group4
import UdpLayer.Effect.Group6
import Library

/-! # Effect of `source_ok`

Whether the interface's own address may be a datagram's source: the interface
has one of the remote's version, it is not a group address, and the datagram
names it or leaves the source open. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- To an IPv4 remote, from an IPv4 address. -/
theorem source_ok_v4 (l r : Std.Array U8 4#usize) (s4 : U32) (s6 : U128) :
    ∃ b, source_ok (.V4 l) (.V4 r) s4 s6 = ok b ∧
      (b = true ↔ s4 ≠ 0#u32 ∧ group4 s4 = ok false ∧
        (core.num.U32.from_be_bytes l = 0#u32 ∨ core.num.U32.from_be_bytes l = s4)) := by
  unfold source_ok
  simp only [lift, bind_ok, group4_eq]
  exact ⟨_, rfl, by simp [and_assoc]⟩

/-- To an IPv6 remote, from an IPv6 address. -/
theorem source_ok_v6 (l r : Std.Array U8 16#usize) (s4 : U32) (s6 : U128) :
    ∃ b, source_ok (.V6 l) (.V6 r) s4 s6 = ok b ∧
      (b = true ↔ s6 ≠ 0#u128 ∧ group6 s6 = ok false ∧
        (core.num.U128.from_be_bytes l = 0#u128 ∨ core.num.U128.from_be_bytes l = s6)) := by
  unfold source_ok
  simp only [lift, bind_ok, group6_eq]
  exact ⟨_, rfl, by simp [and_assoc]⟩

/-- Addresses of two versions never pass. -/
theorem source_ok_mixed46 (l : Std.Array U8 4#usize) (r : Std.Array U8 16#usize)
    (s4 : U32) (s6 : U128) : source_ok (.V4 l) (.V6 r) s4 s6 = ok false := by
  unfold source_ok
  rfl

/-- Addresses of two versions never pass. -/
theorem source_ok_mixed64 (l : Std.Array U8 16#usize) (r : Std.Array U8 4#usize)
    (s4 : U32) (s6 : U128) : source_ok (.V6 l) (.V4 r) s4 s6 = ok false := by
  unfold source_ok
  rfl

end UdpEffect
