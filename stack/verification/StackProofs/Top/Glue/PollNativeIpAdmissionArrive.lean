import StackProofs.Top.Glue.PollNativeIpAdmissionApply6
import StackProofs.Top.Glue.PollNativeIpAdmissionCalls
import StackProofs.Top.Glue.PollNativeIpAdmissionCompleted
import StackProofs.Top.Glue.PollNativeIpAdmissionGather6

/-! Whatever the link hands to IP: a datagram or packet, a report of an address, the link's
parameters, a next hop it cannot reach, or a failure. The book of owed messages goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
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

/-- A report that changes nothing writes the record as it was. -/
theorem IpOwedKept.unreported {six : Configured6} (ends : { ip.host with six := six } = call.after.host) :
    IpOwedKept call ip.host { ip.host with six := six } :=
  (IpOwedQuiet.returned (host := ip.host) ends rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).kept

theorem IpOwedKept.address6 {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now) (mine : ip = call.before)
    {report : fictionet_interface_packets.AddressReport} {said : _} (op : call.op = .arrive (.Address report) said)
    (ends : done.host = call.after.host)
    (run : Ip.address6 (ipMem R MB) ip now report = ok done) : IpOwedKept call ip.host done.host := by
  have starts : ReportStart call ip.host := .inl ⟨report, said, op, by rw [mine]⟩
  have applied {six : Configured6} {changed : Bool} (wrote : changed = true → SixReported ip.host.six call.op six)
      (run : (if changed = true then
          Ip.apply6 (ipMem R MB) { ip with host := { ip.host with six := six } } now
        else ok { ip with host := { ip.host with six := six } }) = ok done) : IpOwedKept call ip.host done.host := by
    rcases branch_inv run with ⟨is, run⟩ | ⟨_, run⟩
    · exact .apply6 asked starts (wrote is) ends run
    · cases Library.ok_inj run; exact .unreported ends
  unfold Ip.address6 at run
  cases report with
  | Deprecated address =>
    change Ip.deprecate6 (ipMem R MB) ip now address true = ok done at run
    unfold Ip.deprecate6 at run
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (fun is => by rw [op]; exact .deprecated (by rw [wrote, is])) run
  | Preferred address =>
    change Ip.deprecate6 (ipMem R MB) ip now address false = ok done at run
    unfold Ip.deprecate6 at run
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (fun is => by rw [op]; exact .preferred (by rw [wrote, is])) run
  | Assigned _ =>
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (fun is => by rw [op]; exact .assigned (by rw [wrote, is])) run
  | Duplicate _ _ =>
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (fun is => by rw [op]; exact .duplicate (by rw [wrote, is])) run
  | Invalid _ =>
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (fun is => by rw [op]; exact .invalid (by rw [wrote, is])) run

theorem IpOwedKept.router6 {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now)
    {parameters : fictionet_interface_packets.LinkParameters} {said : _}
    (op : call.op = .arrive (.Parameters parameters) said) (starts : ReportStart call ip.host)
    (ends : done.host = call.after.host)
    (run : Ip.router6 (ipMem R MB) ip now parameters.router = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.router6 at run
  rcases branch_inv run with ⟨new, run⟩ | ⟨_, run⟩
  · exact .apply6 asked starts (six := { ip.host.six with router := parameters.router })
      (by rw [op]; exact .router (by simpa using new)) ends run
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- The link's parameters: only the IPv6 size limits are written. -/
theorem IpOwedKept.link_parameters {parameters : fictionet_interface_packets.LinkParameters} {said : _}
    (op : call.op = .arrive (.Parameters parameters) said)
    (run : Host.link_parameters (ipMem R MB) call.before.host parameters = ok after) :
    IpOwedKept call call.before.host after := by
  have stage := IpOwedPause.parameters op run
  unfold Host.link_parameters at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact (IpOwedQuiet.of_fields stage (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).kept
  · rw [← Library.ok_inj run]; exact .refl _ _

theorem IpOwedKept.unreachable {hop : fictionet_core.addresses.Address} {resolution : U64}
    (op : ∃ notice answer, call.op = .arrive (.Unreachable notice) answer ∧ notice.next_hop = hop)
    (run : Ip.unreachable (ipMem R MB) ip hop resolution = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.unreachable at run
  obtain ⟨ring, dropped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩ <;> rw [← Library.ok_inj run] <;> exact .drop_to op dropped

/-- Every arrival keeps the book. Only an IPv6 packet asks anything of the slots. -/
theorem IpCallKeeps.arrive_of {now : U64} {below : fictionet_interface_packets.ToIp (Slice U8)} {answer : _}
    (named : ∀ packet multicast, below = .Packet (.Ipv6 packet multicast) → ReasmNamed6 ip)
    (run : (ipTakes R MB).arrive ip now below = ok (answer, done)) :
    IpCallKeeps (.arrive below answer) now ip done := by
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
  have op : (⟨.arrive below answer, now, ip, done⟩ : IpCallAt R MB).op = .arrive below answer := rfl
  cases below with
  | Packet input =>
    cases input with
    | Ipv4 packet link => exact .arrive4 cut cutting rfl op run
    | Failure _ => exact .lastIp run (.refl _ _)
    | Ipv6 packet multicast =>
      obtain ⟨host, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨link, framed, run⟩ := Library.bind_ok_inv run
      have named := completedNamed6 (named packet multicast rfl) now packet host clock link
      have step : IpOwedKept ⟨.arrive (.Packet (.Ipv6 packet multicast)) answer, now, ip, done⟩ ip.host host ∧ IpFresh6 host clock := by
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
        (by exact ⟨cutting, host, moved, rfl⟩) op framed
        (fun header at_ middle slot parse tail completes =>
          named header at_ middle slot cutting moved parse tail completes) run)
  | Address report =>
    obtain ⟨_, reported, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    have last := lower_progress_host progressed
    cases (Library.ok_pair_inj run).1
    cases (Library.ok_pair_inj run).2
    rw [last]; exact .address6 cutting rfl op last.symm reported
  | Unreachable notice =>
    obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (by rw [lower_progress_host progressed]; exact .unreachable ⟨notice, answer, op, rfl⟩ dropped)
  | Parameters parameters =>
    obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, routed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    have last := lower_progress_host progressed
    cases (Library.ok_pair_inj run).1
    cases (Library.ok_pair_inj run).2
    rw [last]
    exact (IpOwedKept.link_parameters op set).trans (.router6 (ip := { ip with host := host }) cutting op
      (.inr ⟨parameters, _, op, set⟩) last.symm routed)

/-- Every arrival keeps the book, on slots that kept first fragments of their own keys. -/
theorem IpCallKeeps.arrive {now : U64} {below : fictionet_interface_packets.ToIp (Slice U8)} {answer : _} (named : ReasmNamed6 ip)
    (run : (ipTakes R MB).arrive ip now below = ok (answer, done)) :
    IpCallKeeps (.arrive below answer) now ip done :=
  .arrive_of (fun _ _ _ => named) run

#print axioms IpCallKeeps.arrive

end StackGlue.Poll
