import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f4d41eff4a1c01bb
import CallTime
import Library

/-! # What IP does when the link gave a next hop up

`Ip::unreachable` forgets the hop. When its router was silent, the clock of the host moves on and `Ip::pass_default` begins
the round of its default routes behind the one through that router. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- From `before` to `after` the host began its rounds of default routes elsewhere, and forgot its last IPv6 route if the
one for IPv6 moved. -/
structure DefaultsMoved (before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  host : after = { before with
    default4 := after.default4, default6 := after.default6, last6 := after.last6, last6_until := after.last6_until }
  last6 : (after.default6, after.last6, after.last6_until) = (before.default6, before.last6, before.last6_until) ∨
    after.last6 = (0#u128, 0#u128, none) ∧ after.last6_until = core.num.U64.MAX

theorem pass_default_moved {hop : fictionet_core.addresses.Address} (run : Ip.pass_default mem ip hop = ok ip') :
    ∃ host, ip' = { ip with host } ∧ DefaultsMoved ip.host host := by
  unfold Ip.pass_default at run
  cases hop <;>
    (iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
     cases Library.ok_inj run)
  exacts [⟨_, rfl, rfl, .inl rfl⟩, ⟨_, rfl, rfl, .inr ⟨rfl, rfl⟩⟩]

/-- Whether an unreachable notice means the next hop did not answer. -/
def isNoAnswer : fictionet_interface_packets.UnreachableReason → Bool
  | .NoAnswer => true
  | .NoSource | .PlaceNeeded => false

/-- What IP does besides when the router of the hop it gave up was silent. -/
def afterSilence (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (silent : Bool) (now : U64)
    (hop : fictionet_core.addresses.Address) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Result (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  if silent then do
    let host ← Host.set_now mem ip.host (Machines.callNow now)
    Ip.pass_default mem { ip with host } hop
  else ok ip

theorem arrive_unreachable_effect (notice : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem ip now (.Unreachable notice) = (do
        let given ← Ip.unreachable mem ip notice.next_hop
        let left ← afterSilence mem (isNoAnswer notice.reason) now notice.next_hop given
        let reached ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem left
        ok (.Done, reached)) := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [Machines.call_time_eq, Std.bind_ok]
  cases h : notice.reason <;> simp [h, isNoAnswer, afterSilence]

theorem arrive_unreachable_ran {notice : fictionet_interface_packets.AddressUnreachable (Slice U8)} {taken}
    (run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem ip now (.Unreachable notice) = ok (taken, ip')) :
    ∃ given left, Ip.unreachable mem ip notice.next_hop = ok given ∧
      afterSilence mem (isNoAnswer notice.reason) now notice.next_hop given = ok left ∧
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem left = ok ip' ∧
      taken = .Done := by
  rw [arrive_unreachable_effect] at run
  obtain ⟨given, first, run⟩ := Library.bind_ok_inv run
  obtain ⟨left, next, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, last, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨given, left, first, next, last, rfl⟩

end IpEffect
