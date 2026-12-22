import FictionetLayerUdp.Groups.resolved
import CoreProofs.Effect.Addresses.V4
import CoreProofs.Effect.Addresses.V6
import Library

/-! # Effect of `resolved`

The source a queued datagram leaves from: the interface's address of its
version when it names the unspecified one, the address it names otherwise. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- 0.0.0.0 stands for the interface's IPv4 address. -/
theorem resolved_unspecified4 {a : Std.Array U8 4#usize} (s4 : U32) (s6 : U128)
    (h : core.num.U32.from_be_bytes a = 0#u32) :
    resolved (.V4 a) s4 s6 = ok (.V4 (core.num.U32.to_be_bytes s4)) := by
  unfold resolved
  simp [lift, h, CoreEffect.Addresses.v4_eq]

/-- `::` stands for the interface's IPv6 address. -/
theorem resolved_unspecified6 {a : Std.Array U8 16#usize} (s4 : U32) (s6 : U128)
    (h : core.num.U128.from_be_bytes a = 0#u128) :
    resolved (.V6 a) s4 s6 = ok (.V6 (core.num.U128.to_be_bytes s6)) := by
  unfold resolved
  simp [lift, h, CoreEffect.Addresses.v6_eq]

/-- A specified IPv4 address stands for itself. -/
theorem resolved_specified4 {a : Std.Array U8 4#usize} (s4 : U32) (s6 : U128)
    (h : core.num.U32.from_be_bytes a ≠ 0#u32) :
    resolved (.V4 a) s4 s6 = ok (.V4 a) := by
  unfold resolved
  simp [lift, h]

/-- A specified IPv6 address stands for itself. -/
theorem resolved_specified6 {a : Std.Array U8 16#usize} (s4 : U32) (s6 : U128)
    (h : core.num.U128.from_be_bytes a ≠ 0#u128) :
    resolved (.V6 a) s4 s6 = ok (.V6 a) := by
  unfold resolved
  simp [lift, h]

end UdpEffect
