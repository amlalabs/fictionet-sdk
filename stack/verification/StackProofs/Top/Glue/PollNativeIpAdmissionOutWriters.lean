import StackProofs.Top.Glue.PollNativeIpAdmissionOut
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive4
import StackProofs.Top.Glue.PollNativeIpAdmissionReply6
import StackProofs.Top.Glue.PollNativeIpAdmissionGroup
import StackProofs.Effect.SetLoopback
import StackProofs.Effect.SetReassemblyTimeout
import IpLayer.Top.Multicast.JoinGroup6

/-! The book over the calls outside an arrival that can make a message: a datagram the layer
above refused, at once or on release, and a group joined or left. And over the two settings no
message is checked against. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host done : StackDifftest.StackHost R MB}
  {ip after : StackDriven.IpState R MB}

theorem IpOwedKept.refused4 {now : U64} {cast : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    {why : Refused} (of : Refusing call host now cast packet why)
    (run : v4.refused (ipMem R MB) host now cast packet why = ok done) : IpOwedKept call host done :=
  IpAdmissionMade.kept (writing := .refused4 now cast packet why) of run fun reads => made_v4_refused ipMem_laws reads run

theorem IpOwedKept.refused6 {now : U64} {cast : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    {why : Refused} (of : Refusing call host now cast packet why)
    (run : v6.refused (ipMem R MB) host now cast packet why = ok done) : IpOwedKept call host done :=
  IpAdmissionMade.kept (writing := .refused6 now cast packet why) of run fun reads => made_v6_refused ipMem_laws reads run

theorem IpOwedKept.refused {now : U64} {why : _} (op : call.op = .refused why) (mine : ip = call.before)
    (asked : now = call.now) (cut : IpClocksCut call.clock) (time : call.clock now)
    (run : (ipTakes R MB).refused ip now why = ok after) : IpOwedKept call ip.host after.host := by
  dsimp only [ipTakes] at run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at run
  obtain ⟨refusal, reading, run⟩ := Library.bind_ok_inv run
  cases refusal with
  | none => cases Library.ok_inj run; exact .refl _ _
  | some pair =>
    obtain ⟨datagram, which⟩ := pair
    obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    refine (IpOwedQuiet.tick cut time ticked).kept.trans ?_
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, refused, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .refused6 ⟨mine ▸ asked ▸ ticked, .inl ⟨why, datagram, op, reading, rfl, rfl⟩⟩ refused
    · obtain ⟨_, refused, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .refused4 ⟨mine ▸ asked ▸ ticked, .inl ⟨why, datagram, op, reading, rfl, rfl⟩⟩ refused

/-- `release`: the held datagram is let go, and refused if the layer above says so. -/
theorem IpOwedKept.release {now : U64} {why : Option (Option Refused)} (op : call.op = .release why)
    (mine : ip = call.before) (asked : now = call.now) (cut : IpClocksCut call.clock) (time : call.clock now)
    (run : (ipTakes R MB).HoldsInst.release ip now why = ok after) : IpOwedKept call ip.host after.host := by
  dsimp only [ipTakes] at run
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at run
  obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  split at told
  · obtain ⟨slot, finding, told⟩ := Library.bind_ok_inv told
    obtain ⟨unit, reading, told⟩ := Library.bind_ok_inv told
    rcases why with _ | _ | which
    · cases Library.ok_inj told; exact .refl _ _
    · cases Library.ok_inj told; exact .refl _ _
    · obtain ⟨⟨_, _⟩, ticked, told⟩ := Library.bind_ok_inv told
      simp only [Std.uncurry_apply_pair] at told
      refine (IpOwedQuiet.tick cut time ticked).kept.trans ?_
      rw [mine] at finding reading
      cases family : slot.key.version <;> simp only [family] at told
      · exact .refused4 ⟨mine ▸ asked ▸ ticked, .inr ⟨slot, op, finding, reading, rfl⟩⟩ told
      · exact .refused6 ⟨mine ▸ asked ▸ ticked, .inr ⟨slot, op, finding, reading, rfl⟩⟩ told
  · cases Library.ok_inj told; exact .refl _ _

section Stack

variable {before next : Stack R MB}

/-- Group lists are no settings an owed message is checked against. -/
private theorem IpOwedQuiet.groups4 (stage : IpOwedPause call host done) {group : U32} {changed : Bool}
    (run : Host.join_group4 (ipMem R MB) host group = ok (changed, done) ∨
      Host.leave_group4 (ipMem R MB) host group = ok (changed, done)) : IpOwedQuiet call host done := by
  rcases run with run | run <;>
  · first | unfold Host.join_group4 at run | unfold Host.leave_group4 at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := (Library.ok_pair_inj run).2
    exact .of_fields stage (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem IpOwedQuiet.groups6 (stage : IpOwedPause call host done) {group : U128} {changed : Bool}
    (run : Host.join_group6 (ipMem R MB) host group = ok (changed, done) ∨
      Host.leave_group6 (ipMem R MB) host group = ok (changed, done)) : IpOwedQuiet call host done := by
  rcases run with run | run
  · obtain ⟨_, _, rfl⟩ := (IpLayerMulticast.host_join_group6_run run).others
    exact .of_fields stage (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · unfold Host.leave_group6 at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := (Library.ok_pair_inj run).2
    exact .of_fields stage (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem IpOwedKept.join4 {group : U32} {joined : Bool}
    (op : call.op = .join4 group joined) (mine : before.ip = call.before) (run : Stack.join_group4 before group = ok (joined, next)) :
    IpOwedKept call before.ip.host next.ip.host := by
  unfold Stack.join_group4 at run
  obtain ⟨⟨_, _⟩, listed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  refine (IpOwedQuiet.groups4 (by rw [mine] at listed ⊢; exact IpOwedPause.joined4 op listed) (.inl listed)).kept.trans ?_
  split at run
  · obtain ⟨⟨_, _⟩, reported, run⟩ := Library.bind_ok_inv run
    rw [← (Library.ok_pair_inj run).2]
    exact IpAdmissionMade.kept (writing := .igmpReport group) ⟨_, _, op, mine ▸ listed⟩ ⟨_, reported⟩ fun reads => made_igmp_report ipMem_laws reads reported
  · rw [← (Library.ok_pair_inj run).2]; exact .refl _ _

theorem IpOwedKept.leave4 {group : U32} {left : Bool}
    (op : call.op = .leave4 group left) (mine : before.ip = call.before) (run : Stack.leave_group4 before group = ok (left, next)) :
    IpOwedKept call before.ip.host next.ip.host := by
  unfold Stack.leave_group4 at run
  obtain ⟨⟨_, _⟩, listed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  refine (IpOwedQuiet.groups4 (by rw [mine] at listed ⊢; exact IpOwedPause.left4 op listed) (.inr listed)).kept.trans ?_
  split at run
  · obtain ⟨⟨_, _⟩, reported, run⟩ := Library.bind_ok_inv run
    rw [← (Library.ok_pair_inj run).2]
    exact IpAdmissionMade.kept (writing := .igmpLeave group) ⟨_, _, op, mine ▸ listed⟩ ⟨_, reported⟩ fun reads => made_igmp_leave ipMem_laws reads reported
  · rw [← (Library.ok_pair_inj run).2]; exact .refl _ _

theorem IpOwedKept.join6 {group : U128} {joined : Bool}
    (op : call.op = .join6 group joined) (mine : before.ip = call.before) (run : Stack.join_group6 before group = ok (joined, next)) :
    IpOwedKept call before.ip.host next.ip.host := by
  unfold Stack.join_group6 at run
  obtain ⟨⟨_, _⟩, listed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  refine (IpOwedQuiet.groups6 (by rw [mine] at listed ⊢; exact IpOwedPause.joined6 op listed) (.inl listed)).kept.trans ?_
  split at run
  · obtain ⟨⟨_, _⟩, reported, run⟩ := Library.bind_ok_inv run
    rw [← (Library.ok_pair_inj run).2]
    exact IpAdmissionMade.kept (writing := .mldReport group true) ⟨_, _, op, mine ▸ listed⟩ ⟨_, reported⟩ fun reads => made_mld_report ipMem_laws reads reported
  · rw [← (Library.ok_pair_inj run).2]; exact .refl _ _

theorem IpOwedKept.leave6 {group : U128} {left : Bool}
    (op : call.op = .leave6 group left) (mine : before.ip = call.before) (run : Stack.leave_group6 before group = ok (left, next)) :
    IpOwedKept call before.ip.host next.ip.host := by
  unfold Stack.leave_group6 at run
  obtain ⟨⟨_, _⟩, listed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  refine (IpOwedQuiet.groups6 (by rw [mine] at listed ⊢; exact IpOwedPause.left6 op listed) (.inr listed)).kept.trans ?_
  split at run
  · obtain ⟨⟨_, _⟩, reported, run⟩ := Library.bind_ok_inv run
    rw [← (Library.ok_pair_inj run).2]
    exact IpAdmissionMade.kept (writing := .mldReport group false) ⟨_, _, op, mine ▸ listed⟩ ⟨_, reported⟩ fun reads => made_mld_report ipMem_laws reads reported
  · rw [← (Library.ok_pair_inj run).2]; exact .refl _ _

/-- A change of the settings that leaves `any_ip` and both default routers. -/
private theorem IpOwedKept.config (host : StackDifftest.StackHost R MB) {config : Config}
    (plain : call.op.Plain) (mine : host = call.before.host)
    (ends : { host with config := config } = call.after.host)
    (any : config.any_ip = host.config.any_ip) (gateway4 : config.gateway4 = host.config.gateway4)
    (gateway6 : config.gateway6 = host.config.gateway6) : IpOwedKept call host { host with config } :=
  IpOwedQuiet.kept ⟨by subst mine; rw [ends]; exact .whole plain, rfl, rfl, rfl, fun family => by
    cases family
    · exact ⟨any.symm, rfl, rfl, gateway4.symm⟩
    · exact ⟨any.symm, rfl, rfl, gateway6.symm⟩, .inl rfl, .inl rfl⟩

theorem IpOwedKept.loopback {on : Bool} (plain : call.op.Plain) (mine : before.ip.host = call.before.host)
    (ends : next.ip.host = call.after.host) (run : Stack.set_loopback before on = ok next) :
    IpOwedKept call before.ip.host next.ip.host := by
  rw [StackEffect.set_loopback_eq] at run
  cases Library.ok_inj run; exact .config _ plain mine ends rfl rfl rfl

theorem IpOwedKept.reassembly_timeout {timeout : time.Duration} {accepted : Bool} (plain : call.op.Plain)
    (mine : before.ip.host = call.before.host) (ends : next.ip.host = call.after.host)
    (run : Stack.set_reassembly_timeout before timeout = ok (accepted, next)) :
    IpOwedKept call before.ip.host next.ip.host := by
  rcases StackEffect.set_reassembly_timeout_cases run with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact .config _ plain mine ends rfl rfl rfl
  · exact .config (config := next.ip.host.config) _ plain mine ends rfl rfl rfl

end Stack

#print axioms IpOwedKept.refused
#print axioms IpOwedKept.release
#print axioms IpOwedKept.join4
#print axioms IpOwedKept.leave4
#print axioms IpOwedKept.join6
#print axioms IpOwedKept.leave6
#print axioms IpOwedKept.loopback
#print axioms IpOwedKept.reassembly_timeout

end StackGlue.Poll
