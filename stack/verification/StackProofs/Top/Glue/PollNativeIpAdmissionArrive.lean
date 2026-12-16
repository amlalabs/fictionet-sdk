import StackProofs.Top.Glue.PollNativeIpAdmissionApply6
import StackProofs.Top.Glue.PollNativeIpAdmissionCalls
import StackProofs.Top.Glue.PollNativeIpAdmissionGather6

/-! Whatever the link hands to IP: a datagram or packet, a report of an address, the link's
parameters, a next hop it cannot reach, or a failure. The book of owed messages goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {clocks : U64 → Prop} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- What `call_time` makes of a clock of a call is a clock of that call. -/
theorem IpCallClock.cut (asked start : U64) : IpClocksCut (IpCallClock asked start) := by
  intro now time clock cutting
  rw [Machines.call_time_eq] at cutting
  have value : clock.val = min now.val (U64.max - 1) := by
    rw [← Library.ok_inj cutting]; exact Machines.callNow_val now
  rcases time with rfl | rfl | is | is
  · exact .inr (.inr (.inl value))
  · exact .inr (.inr (.inr value))
  · exact .inr (.inr (.inl (by rw [value, is]; omega)))
  · exact .inr (.inr (.inr (by rw [value, is]; omega)))

/-- IP's own retry marks are no part of the host. -/
theorem lower_progress_host
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem R MB) ip =
      ok done) : done.host = ip.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at run
    rw [← Library.ok_inj run]
  · rw [← Library.ok_inj run]

theorem IpOwedKept.address6 {now : U64} (time : clocks now) {report : fictionet_interface_packets.AddressReport}
    (run : Ip.address6 (ipMem R MB) ip now report = ok done) : IpOwedKept clocks ip.host done.host := by
  have applied {six : Configured6} {changed : Bool}
      (run : (if changed = true then
          Ip.apply6 (ipMem R MB) { ip with host := { ip.host with six := six } } now
        else ok { ip with host := { ip.host with six := six } }) = ok done) : IpOwedKept clocks ip.host done.host := by
    refine (IpOwedQuiet.six ip.host six).kept.trans ?_
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · exact .apply6 time run
    · rw [← Library.ok_inj run]; exact .refl _ _
  have deprecated {address : U128} {on : Bool}
      (run : Ip.deprecate6 (ipMem R MB) ip now address on = ok done) : IpOwedKept clocks ip.host done.host := by
    unfold Ip.deprecate6 at run
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    exact applied run
  unfold Ip.address6 at run
  cases report with
  | Deprecated _ => exact deprecated run
  | Preferred _ => exact deprecated run
  | Assigned _ => obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run; exact applied run
  | Duplicate _ _ => obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run; exact applied run
  | Invalid _ => obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run; exact applied run

theorem IpOwedKept.router6 {now : U64} (time : clocks now) {router : U128}
    (run : Ip.router6 (ipMem R MB) ip now router = ok done) : IpOwedKept clocks ip.host done.host := by
  unfold Ip.router6 at run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (IpOwedQuiet.six ip.host { ip.host.six with router := router }).kept.trans
      (.apply6 (ip := { ip with host := { ip.host with six := { ip.host.six with router := router } } }) time run)
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- Only the IPv6 size limits of the link are written. -/
theorem IpOwedQuiet.limits6 (host : StackDifftest.StackHost R MB) (payload : U32 × U32) (mtu : U32) :
    IpOwedQuiet clocks host { host with payload_max := payload, link_mtu6 := mtu } :=
  .of_fields (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem IpOwedKept.link_parameters {parameters : fictionet_interface_packets.LinkParameters}
    (run : Host.link_parameters (ipMem R MB) host parameters = ok after) : IpOwedKept clocks host after := by
  unfold Host.link_parameters at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact (IpOwedQuiet.limits6 host _ _).kept
  · rw [← Library.ok_inj run]; exact .refl _ _

theorem IpOwedKept.unreachable {hop : fictionet_core.addresses.Address} {resolution : U64}
    (run : Ip.unreachable (ipMem R MB) ip hop resolution = ok done) : IpOwedKept clocks ip.host done.host := by
  unfold Ip.unreachable at run
  obtain ⟨ring, dropped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩ <;> rw [← Library.ok_inj run] <;> exact .drop_to dropped

/-- A datagram that the IPv6 fragment `below` completes goes where the fragment goes. -/
def CompletedNamed6 (ip : StackEffect.StackIp R MB) (now : U64) (packet : Slice U8) : Prop :=
  ∀ host clock link header at_ middle slot,
    fictionet_core.layer.call_time now = ok clock →
    (if (ip.host.routes6_len != 0#usize) = true then Host.set_now (ipMem R MB) ip.host clock else ok ip.host) =
      ok host →
    fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
      packet = ok (.Ok header) →
    Completes6 { ip with host := host } middle clock link packet header at_ slot →
    WholeNamed6 middle slot header.destination

/-- Every arrival keeps the book. -/
theorem IpCallKeeps.arrive {now : U64} {below : fictionet_interface_packets.ToIp (Slice U8)} {answer : _}
    (whole : ∀ packet multicast, below = .Packet (.Ipv6 packet multicast) → CompletedNamed6 ip now packet)
    (run : (ipTakes R MB).arrive ip now below = ok (answer, done)) : IpCallKeeps now ip done := by
  have cut := IpCallClock.cut now ip.host.now
  replace run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (ipMem R MB) ip now below = ok (answer, done) := run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
  obtain ⟨clock, cutting, run⟩ := Library.bind_ok_inv run
  have time : IpCallClock now ip.host.now clock := cut now (.inl rfl) clock cutting
  have again : fictionet_core.layer.call_time clock = ok clock := by
    rw [Machines.call_time_eq] at cutting ⊢
    refine congrArg ok (UScalar.eq_of_val_eq ?_)
    rw [← Library.ok_inj cutting, Machines.callNow_val, Machines.callNow_val]; omega
  unfold IpCallKeeps
  cases below with
  | Packet input =>
    cases input with
    | Ipv4 packet link => exact .arrive4 cut time run
    | Failure _ => exact .lastIp run (.refl _ _)
    | Ipv6 packet multicast =>
      obtain ⟨host, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨link, _, run⟩ := Library.bind_ok_inv run
      have named := whole packet multicast rfl host clock link
      have step : IpOwedKept (IpCallClock now ip.host.now) ip.host host ∧ IpFresh6 host clock := by
        rcases branch_inv moved with ⟨_, moved⟩ | ⟨none, moved⟩
        · refine ⟨(IpOwedQuiet.set_now cut time moved).kept, again, .inr ?_⟩
          unfold Host.set_now at moved
          obtain ⟨set, setting, moved⟩ := Library.bind_ok_inv moved
          cases Library.ok_inj (again.symm.trans setting)
          obtain ⟨⟨_, _⟩, _, moved⟩ := Library.bind_ok_inv moved
          rcases branch_inv moved with ⟨_, moved⟩ | ⟨_, moved⟩ <;> rw [← Library.ok_inj moved]
        · rw [← Library.ok_inj moved]
          exact ⟨.refl _ _, again, .inl (UScalar.eq_of_val_eq (by simpa using none))⟩
      exact step.1.trans (.arrive6 (ip := { ip with host := host }) cut time step.2
        (fun header at_ middle slot parse completes => named header at_ middle slot cutting moved parse completes) run)
  | Address report =>
    obtain ⟨_, reported, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (by rw [lower_progress_host progressed]; exact .address6 time reported)
  | Unreachable notice =>
    obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (by rw [lower_progress_host progressed]; exact .unreachable dropped)
  | Parameters parameters =>
    obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, routed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    refine .lastIp run ?_
    rw [lower_progress_host progressed]
    exact (IpOwedKept.link_parameters set).trans (.router6 (ip := { ip with host := host }) time routed)

#print axioms IpCallKeeps.arrive

end StackGlue.Poll
