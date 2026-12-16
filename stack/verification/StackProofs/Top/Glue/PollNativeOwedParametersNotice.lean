import StackProofs.Top.Glue.PollNativeStackPullNotices
import StackProofs.Top.Glue.PollNativeOwedCheckRecordsV6
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Effect.Stack.DrainNotice

/-! Literal parameter notices and the IPv6 owed-route recheck they can run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets
open StackEffect (StackIp DrainLink DrainRun takeResolutionFailure)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {Kind U : Type}

/-- The native router callback skips an unchanged router or applies the
new IPv6 settings to the exact stack with that router installed. -/
inductive NativeOwedRouter6 (before : StackIp R MB) (now : U64) (router : U128) :
    StackIp R MB → Prop
  | same (unchanged : before.host.six.router = router) :
      NativeOwedRouter6 before now router before
  | apply {after : StackIp R MB} (changed : before.host.six.router ≠ router)
      (run : Ip.apply6 (ipMem R MB) { before with host := { before.host with
        six := { before.host.six with router } } } now = ok after) :
      NativeOwedRouter6 before now router after

theorem native_owed_router6 {before after : StackIp R MB} {now : U64} {router : U128}
    (ran : Ip.router6 (ipMem R MB) before now router = ok after) :
    NativeOwedRouter6 before now router after := by
  unfold Ip.router6 at ran
  split at ran
  · rename_i changed
    exact .apply (by simpa using changed) ran
  · rename_i same
    cases Library.ok_inj ran
    exact .same (UScalar.eq_of_val_eq (by simpa using same))

private theorem link_parameters_only {before after : StackHost R MB} {p : LinkParameters}
    (ran : Host.link_parameters (ipMem R MB) before p = ok after) :
    after = { before with payload_max := after.payload_max, link_mtu6 := after.link_mtu6 } := by
  unfold Host.link_parameters at ran
  simp only [lift, bind_ok] at ran
  split at ran
  · iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    rfl
  · cases Library.ok_inj ran
    rfl

/-- The parameter report's actual intermediate host and router callback,
followed by the lower-progress notification on the returned IP. -/
structure NativeOwedParametersNotice (before delivered : StackIp R MB) (now : U64)
    (params : LinkParameters) : Prop where
  stages : ∃ (host : StackHost R MB) (routed : StackIp R MB),
    Host.link_parameters (ipMem R MB) before.host params = ok host ∧
    host = { before.host with payload_max := host.payload_max, link_mtu6 := host.link_mtu6 } ∧
    Ip.router6 (ipMem R MB) { before with host } (Machines.callNow now) params.router = ok routed ∧
    NativeOwedRouter6 { before with host } (Machines.callNow now) params.router routed ∧
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (StackEffect.stackMem R MB) routed = ok delivered ∧
    delivered.host = routed.host

theorem native_link_parameters_notice {before delivered : StackIp R MB} {now : U64}
    {params : LinkParameters} {took : Bool}
    (ran : deliver_link_up_notice before now (.Parameters params) = ok (took, delivered)) :
    took = true ∧ NativeOwedParametersNotice before delivered now params := by
  rw [StackDifftest.deliver_parameters_eq] at ran
  obtain ⟨host, parameters, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨routed, router, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, progressed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨taken, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨_, progress, same, _⟩ := StackDifftest.lower_progress_frame routed
  have hostSame := congrArg (fun ip : StackIp R MB => ip.host) (Library.ok_inj (progressed.symm.trans progress))
  exact ⟨taken.symm, ⟨host, routed, parameters, link_parameters_only parameters,
    router, native_owed_router6 router, progressed, hostSame.trans same⟩⟩

/-- An actual parameter notice keeps the existing checks if no V6 recheck
runs. Otherwise it reads the precise routed host and preserves original IDs
and the IPv4 check records through the IPv6-only revalidation. -/
theorem NativeOwedParametersNotice.recheck {before delivered : StackIp R MB}
    {now : U64} {params : LinkParameters}
    (notice : NativeOwedParametersNotice before delivered now params)
    (current : NativeOwedCheckedQueue Kind) (reached : current.journal.At before)
    (fits4 : before.host.v4_len.val ≤ 4)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max) :
    current.journal.At delivered ∨
    ∃ (routed checked : StackHost R MB),
      routed.icmp = before.host.icmp ∧ routed.icmp.len ≠ 0#usize ∧
      Host.revalidate_owed (ipMem R MB) routed (Machines.callNow now) .V6 = ok checked ∧
      delivered.host.icmp = checked.icmp ∧
      (current.afterV6Check (ipAdmissionView routed)
        (core.cmp.impls.OrdU64.max (Machines.callNow now) routed.now)).journal.At delivered := by
  obtain ⟨host, _, _, paramFrame, _, routed, _, hostEq⟩ := notice.stages
  let adjusted : StackHost R MB :=
    { before.host with
      payload_max := host.payload_max
      link_mtu6 := host.link_mtu6 }
  have paramEq : host = adjusted := paramFrame
  have ring : host.icmp = before.host.icmp :=
    (congrArg (fun h : StackHost R MB => h.icmp) paramEq).trans (show adjusted.icmp = _ from rfl)
  have addresses : host.v4_len = before.host.v4_len :=
    (congrArg (fun h : StackHost R MB => h.v4_len) paramEq).trans (show adjusted.v4_len = _ from rfl)
  cases routed with
  | same _ =>
    left
    change IpLayerQueue.Owes _ delivered.host.icmp _
    rw [hostEq, show ({ before with host } : StackIp R MB).host.icmp = host.icmp from rfl, ring]
    exact reached
  | apply _ call =>
    have owed := current.apply6 StackDriven.ipMem_laws
      (by change host.v4_len.val ≤ 4; rw [addresses]; exact fits4) (Machines.callNow now)
      (by show IpLayerQueue.Owes _ host.icmp _; rw [ring]; exact reached)
      (by change host.icmp.count.val + host.icmp.count.val ≤ Usize.max; rw [ring]; exact countBound) call
    rcases owed with ⟨_, kept⟩ | ⟨saved, checked, sameRing, nonempty, checkedRun, result, still⟩
    · exact Or.inl (by show IpLayerQueue.Owes _ delivered.host.icmp _; rw [hostEq]; exact kept)
    · exact Or.inr ⟨saved, checked, sameRing.trans ring, nonempty, checkedRun,
        by rw [hostEq]; exact result,
        by show IpLayerQueue.Owes _ delivered.host.icmp _; rw [hostEq]; exact still⟩

/-- The selected position is the very call that receives these parameters. -/
theorem NativeDrainNotices.parameters_at {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    {run : DrainRun upperInst clock link ip upper out} {records : List (NativeIpNotice R MB)}
    (ordered : NativeDrainNotices upperInst clock run records)
    {index : Nat} {step : NativeIpNotice R MB} (selected : records[index]? = some step)
    {params : LinkParameters} (record : step.record = .Parameters params) :
    NativeOwedParametersNotice step.before step.delivered clock params ∧
      step.after = { step.delivered with failed_v6 := 0#u64 } := by
  obtain ⟨delivered, read⟩ := ordered.read_at selected
  rw [record] at delivered
  have exactNotice := (native_link_parameters_notice delivered).2
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
    (ipMem R MB) step.delivered = _ at read
  rw [IpEffect.ip_take_failed_v6_effect] at read
  exact ⟨exactNotice, (Library.ok_pair_inj read).2.symm⟩

#print axioms native_link_parameters_notice
#print axioms NativeOwedParametersNotice.recheck
#print axioms NativeDrainNotices.parameters_at

end StackGlue.Poll
