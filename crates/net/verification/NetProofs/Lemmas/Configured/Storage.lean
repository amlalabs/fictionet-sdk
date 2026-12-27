import LinkLayer.Inv.State.Invariant
import StackProofs.Effect.Stack.New

/-! # The storage and the first IP configuration of the `net` stack -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetTopCore

abbrev LinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

abbrev ArrayLink := LinkLayerState.ArrayLink

abbrev ArrayLinkArenas := LinkLayerState.ArrayArenas

abbrev IpMem (R MB : Usize) := StackEffect.stackMem R MB

abbrev ArrayIp (R MB : Usize) := StackEffect.StackIp R MB

/-- The empty address and group lists `Ip.build` starts from. -/
def emptySlice (α : Type) : Slice α :=
  Slice.from [] (by simp)

/-- Configured zeroed IP arenas. -/
abbrev stackIpArenas (R MB : Usize) := StackEffect.stackIpArenas R MB

/-- Initial IP configuration after applying the device capability, with the key of the IPv4 Identifications. -/
def stackIpConfig (mtu : Usize) (loopback : Bool) (ipv4Key : Std.Array U8 32#usize) : fictionet_layer_ip.Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := mtu
    path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS)
    reassembly_timeout_ms := 60000#u64
    any_ip := false, loopback, ipv4_id_key := ipv4Key }

end NetTopCore
