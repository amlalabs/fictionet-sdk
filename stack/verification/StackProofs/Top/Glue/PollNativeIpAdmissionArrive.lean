import StackProofs.Top.Glue.PollNativeIpAdmissionApply6
import StackProofs.Top.Glue.PollNativeIpAdmissionCalls
import StackProofs.Top.Glue.PollNativeIpAdmissionCompleted
import StackProofs.Top.Glue.PollNativeIpAdmissionGather6
import StackProofs.Top.Glue.PollNativeIpAdmissionLearns
import IpLayer.Top.LaterClock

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

/-- A report that changes nothing writes its record back. -/
theorem IpOwedKept.unreported {six : Configured6} (starts : ReportStart call ip.host)
    (report : SixReported ip.host.six call.op six false) : IpOwedKept call ip.host { ip.host with six := six } :=
  (IpOwedQuiet.of_fields (.unreported starts report) (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).kept

/-- One report is read once: what it writes, and whether that is a change. -/
theorem SixReported.one {six first second : Configured6} {op : IpOp} {a b : Bool} (one : SixReported six op first a)
    (two : SixReported six op second b) : a = b := by
  cases one with
  | router => cases two; rfl
  | assigned run | duplicate run | invalid run | deprecated run | preferred run =>
    cases two
    rename_i again
    have same := Library.ok_inj (run.symm.trans again)
    simp only [Prod.mk.injEq] at same
    exact same.2.2.2.2.2.2.2

/-- The check a report makes: of IPv6 when it changed something, else none. -/
def ReportChecks (call : IpCallAt R MB) (six : Configured6) (checks : List IpOwedCheck) : Prop :=
  ((∃ next, SixReported six call.op next true) ∧ checks = [.family .V6]) ∨
    ((¬ ∃ next, SixReported six call.op next true) ∧ checks = [])

theorem IpOwedKept.address6 {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now) (mine : ip = call.before)
    {report : fictionet_interface_packets.AddressReport} {said : _} (op : call.op = .arrive (.Address report) said)
    (ends : done.host = call.after.host)
    (run : Ip.address6 (ipMem R MB) ip now report = ok done) :
    ∃ checks, ReportChecks call ip.host.six checks ∧ IpOwedKept call ip.host done.host checks := by
  have starts : ReportStart call ip.host := .inl ⟨report, said, op, by rw [mine]⟩
  have applied {six : Configured6} {changed : Bool} (wrote : SixReported ip.host.six call.op six changed)
      (run : (if changed = true then
          Ip.apply6 (ipMem R MB) { ip with host := { ip.host with six := six } } now
        else ok { ip with host := { ip.host with six := six } }) = ok done) :
      ∃ checks, ReportChecks call ip.host.six checks ∧ IpOwedKept call ip.host done.host checks := by
    cases changed with
    | true => exact ⟨_, .inl ⟨⟨_, wrote⟩, rfl⟩, .apply6 asked starts wrote ends run⟩
    | false =>
      cases Library.ok_inj run
      exact ⟨_, .inr ⟨fun ⟨_, other⟩ => Bool.noConfusion (wrote.one other), rfl⟩, .unreported starts wrote⟩
  unfold Ip.address6 at run
  cases report with
  | Deprecated address =>
    change Ip.deprecate6 (ipMem R MB) ip now address true = ok done at run
    unfold Ip.deprecate6 at run
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (by rw [op]; exact .deprecated wrote) run
  | Preferred address =>
    change Ip.deprecate6 (ipMem R MB) ip now address false = ok done at run
    unfold Ip.deprecate6 at run
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (by rw [op]; exact .preferred wrote) run
  | Assigned _ =>
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (by rw [op]; exact .assigned wrote) run
  | Duplicate _ _ =>
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (by rw [op]; exact .duplicate wrote) run
  | Invalid _ =>
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, wrote, run⟩ := Library.bind_ok_inv run
    exact applied (by rw [op]; exact .invalid wrote) run

theorem IpOwedKept.router6 {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now)
    {parameters : fictionet_interface_packets.LinkParameters} {said : _}
    (op : call.op = .arrive (.Parameters parameters) said) (starts : ReportStart call ip.host)
    (ends : done.host = call.after.host)
    (run : Ip.router6 (ipMem R MB) ip now parameters.router = ok done) :
    ∃ checks, ReportChecks call ip.host.six checks ∧ IpOwedKept call ip.host done.host checks := by
  unfold Ip.router6 at run
  rcases branch_inv run with ⟨new, run⟩ | ⟨old, run⟩
  · have report : SixReported ip.host.six call.op { ip.host.six with router := parameters.router } true := by
      rw [op]; exact .router (by simpa using new)
    exact ⟨_, .inl ⟨⟨_, report⟩, rfl⟩, .apply6 asked starts report ends run⟩
  · rw [← Library.ok_inj run]
    refine ⟨_, .inr ⟨fun ⟨_, report⟩ => ?_, rfl⟩, .refl _ _⟩
    rw [op] at report
    cases report with
    | router new => exact old (by simpa using new)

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

theorem IpOwedKept.unreachable {hop : fictionet_core.addresses.Address} {resolution : U64} (mine : ip = call.before)
    (op : ∃ notice answer, call.op = .arrive (.Unreachable notice) answer ∧ notice.next_hop = hop)
    (run : Ip.unreachable (ipMem R MB) ip hop resolution = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.unreachable at run
  obtain ⟨ring, dropped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩ <;> rw [← Library.ok_inj run] <;> exact .drop_to op (by rw [mine]) dropped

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
  have op : (⟨.arrive below answer, now, ip, done⟩ : IpCallAt R MB).op = .arrive below answer := rfl
  cases below with
  | Packet input =>
    cases input with
    | Ipv4 packet link =>
      obtain ⟨host, moved, run⟩ := Library.bind_ok_inv run
      have enters : Entered4 (⟨.arrive (.Packet (.Ipv4 packet link)) answer, now, ip, done⟩ : IpCallAt R MB) clock
          { ip with host := host } := ⟨cutting, host, moved, rfl⟩
      have step : IpOwedKept ⟨.arrive (.Packet (.Ipv4 packet link)) answer, now, ip, done⟩ ip.host host := by
        rcases branch_inv moved with ⟨_, moved⟩ | ⟨_, moved⟩
        · exact (IpOwedQuiet.set_now cut time moved).kept
        · rw [← Library.ok_inj moved]; exact .refl _ _
      by_cases learns : ∃ host sender message,
          Redirected (⟨.arrive (.Packet (.Ipv4 packet link)) answer, now, ip, done⟩ : IpCallAt R MB) host sender message
      · obtain ⟨other, sender, message, of⟩ := learns
        exact .of (checks := [.redirect sender message]) (.inl ⟨other, sender, message, of, rfl⟩)
          (step.trans (.arrive4_redirect cut enters op of run))
      · exact .of (checks := []) (.inr ⟨learns, rfl⟩) (step.trans (.arrive4 cut enters op learns run))
    | Failure _ => exact .of (checks := []) rfl (.lastIp run (.refl _ _))
    | Ipv6 packet multicast =>
      obtain ⟨host, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨link, framed, run⟩ := Library.bind_ok_inv run
      have named := completedNamed6 (named packet multicast rfl) now packet host clock link
      have step : IpOwedKept ⟨.arrive (.Packet (.Ipv6 packet multicast)) answer, now, ip, done⟩ ip.host host ∧ IpFresh6 host clock := by
        rcases branch_inv moved with ⟨_, moved⟩ | ⟨none, moved⟩
        · refine ⟨(IpOwedQuiet.set_now cut time moved).kept, ⟨.inr ?_⟩⟩
          unfold Host.set_now at moved
          obtain ⟨set, setting, moved⟩ := Library.bind_ok_inv moved
          cases Library.ok_inj (again.symm.trans setting)
          obtain ⟨installed, pick, moved⟩ := Library.bind_ok_inv moved
          have later := IpLayerHost.later_clock_val pick
          obtain ⟨⟨_, _⟩, _, moved⟩ := Library.bind_ok_inv moved
          rcases branch_inv moved with ⟨_, moved⟩ | ⟨_, moved⟩ <;> rw [← Library.ok_inj moved] <;>
            (dsimp only; omega)
        · rw [← Library.ok_inj moved]
          exact ⟨.refl _ _, ⟨.inl (routes6_none (UScalar.eq_of_val_eq (by simpa using none)))⟩⟩
      refine .of (checks := []) rfl ?_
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
    obtain ⟨checks, all, kept⟩ := IpOwedKept.address6 (call := ⟨.arrive (.Address report) .Done, now, ip, done⟩) cutting rfl op
      last.symm reported
    exact .of all (by rw [last]; exact kept)
  | Unreachable notice =>
    obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    refine .of (checks := []) rfl ?_
    exact .lastIp run (by rw [lower_progress_host progressed]; exact .unreachable rfl ⟨notice, answer, op, rfl⟩ dropped)
  | Parameters parameters =>
    obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, routed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, progressed, run⟩ := Library.bind_ok_inv run
    have last := lower_progress_host progressed
    cases (Library.ok_pair_inj run).1
    cases (Library.ok_pair_inj run).2
    obtain ⟨checks, all, kept⟩ := IpOwedKept.router6 (call := ⟨.arrive (.Parameters parameters) .Done, now, ip, done⟩)
      (ip := { ip with host := host }) cutting op (.inr ⟨parameters, _, op, set⟩) last.symm routed
    have six : host.six = ip.host.six := by
      unfold Host.link_parameters at set
      obtain ⟨_, _, set⟩ := Library.bind_ok_inv set
      rcases branch_inv set with ⟨_, set⟩ | ⟨_, set⟩
      · iterate 3 obtain ⟨_, _, set⟩ := Library.bind_ok_inv set
        obtain ⟨⟨_, _⟩, _, set⟩ := Library.bind_ok_inv set
        rw [← Library.ok_inj set]
      · rw [← Library.ok_inj set]
    exact .of (by change ReportChecks _ host.six checks at all; rw [six] at all; exact all)
      (by rw [last]; exact (IpOwedKept.link_parameters op set).trans kept)

/-- Every arrival keeps the book, on slots that kept first fragments of their own keys. -/
theorem IpCallKeeps.arrive {now : U64} {below : fictionet_interface_packets.ToIp (Slice U8)} {answer : _} (named : ReasmNamed6 ip)
    (run : (ipTakes R MB).arrive ip now below = ok (answer, done)) :
    IpCallKeeps (.arrive below answer) now ip done :=
  .arrive_of (fun _ _ _ => named) run

#print axioms IpCallKeeps.arrive

end StackGlue.Poll
