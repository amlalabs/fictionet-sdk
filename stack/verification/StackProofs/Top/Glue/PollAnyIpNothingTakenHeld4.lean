import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec

/-! # A held IPv4 datagram at any device MTU, when the host takes in no address -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4}

/-- `v4_held_native_spec` for a host that takes in no IPv4 address. -/
theorem v4_held_native_none_taken {host : StackHost R MB} (valid : NativeConfigOk c e4 e6 g4 g6)
    (config : host.config = c) (routes : host.routes4.val.take host.routes4_len.val = r4)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (addr4 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok a ∧
      host.v4_len.val ≤ a.length ∧ a.val.take host.v4_len.val = e4)
    (addr6 : ∃ a, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok a ∧
      host.v6_len.val ≤ a.length ∧ a.val.take host.v6_len.val = e6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8) (whole : Whole4 (wire unit.val)) :
    ∃ ou, v4.held (ipMem R MB) host cast unit = ok ou ∧
      match ou with
      | some u => V4HeldDelivered c e4 e6 g4 g6 cast unit u
      | none => (¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)) ∨
          (v4Protocol (wire unit.val) = 1 ∧
            RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none) := by
  obtain ⟨a, read, fits, taken⟩ := addr4
  have off : NativeConfigOk { c with any_ip := false } e4 e6 g4 g6 :=
    { mtu_ge := valid.mtu_ge, mtu_le := valid.mtu_le, hop_limit_pos := valid.hop_limit_pos
      reassembly_timeout_pos := valid.reassembly_timeout_pos, any_ip_off := rfl
      addrs4_ok := valid.addrs4_ok, addrs6_ok := valid.addrs6_ok
      groups4_ok := valid.groups4_ok, groups6_ok := valid.groups6_ok }
  obtain ⟨ou, run, post⟩ := v4_held_native_spec { c with any_ip := false } e4 e6 g4 g6 (anyIpOff host)
    (by rw [← config]; rfl) off rfl a read fits taken groupsLen groups cast unit whole
  refine ⟨ou, (held_none_taken valid.toConfigOkWithMtu1280 config routes plain4 ⟨a, read, fits, taken⟩ addr6 groupsLen
    groups cast unit).trans run, ?_⟩
  cases ou with
  | none => exact post
  | some u => exact V4HeldDelivered.of_any_ip_off post

#print axioms v4_held_native_none_taken

end StackGlue.Poll
