import StackProofs.Top.Glue.PollPublicMulticastApplicationEmit
import StackProofs.Top.Glue.PollPublicMulticastApplicationGroups4
import StackProofs.Top.Glue.PollPublicMulticastApplicationGroups6

/-! Each public group call is a table change and then, when it answers `true`, one queueing call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem _root_.IpLayerTop.GroupJoin.reportable {α : Type} {reportable : Prop} {group : α} {room : Nat}
    {old new : List α} (change : GroupJoin reportable group room old true new) : reportable := by
  cases change <;> assumption

theorem _root_.IpLayerTop.GroupLeave.reportable {α : Type} {reportable : Prop} {group : α} {old new : List α}
    (change : GroupLeave reportable group old true new) : reportable := by
  cases change; assumption

/-- A call that answered `false` changed nothing. -/
theorem receipt_refused {s : Stack R MB} {owed : List StackBoundary.Frame}
    {call : MulticastCall} (ready : MulticastReady s.ip owed) {run : Result (Bool × Stack R MB)}
    (runEq : run = ok (false, s)) (groups : call.Groups s.ip s.ip false) :
    ∃ joined out after, run = ok (joined, out) ∧
      MulticastReceipt call s owed joined out after ∧ MulticastReady out.ip after :=
  ⟨false, s, owed, runEq, .refused groups, ready⟩

/-- After the table changed to the one in `ip`, the queueing call gives one of the other two
cases. -/
theorem receipt_joined {s : Stack R MB} {ip : StackDriven.IpState R MB}
    {owed : List StackBoundary.Frame} {call : MulticastCall}
    (fits4 : ip.host.groups4_len.val ≤ 8) (fits6 : ip.host.groups6_len.val ≤ 8)
    (ready : MulticastReady s.ip owed)
    (table : ip = { s.ip with host := { s.ip.host with
      groups4 := ip.host.groups4, groups4_len := ip.host.groups4_len
      groups6 := ip.host.groups6, groups6_len := ip.host.groups6_len } })
    (groups : call.Groups s.ip ip true)
    {emit : Result (Bool × _)} (queued : ControlQueued call ip owed emit)
    {run : Result (Bool × Stack R MB)}
    (runEq : ∀ sent host, emit = ok (sent, host) →
      run = ok (true, { s with ip := { s.ip with host := host } })) :
    ∃ joined out after, run = ok (joined, out) ∧
      MulticastReceipt call s owed joined out after ∧ MulticastReady out.ip after := by
  have icmp : ip.host.icmp = s.ip.host.icmp := by rw [table]
  have frame : call.frame ip = call.frame s.ip := by rw [table]; cases call <;> rfl
  have octets : call.octets ip = call.octets s.ip := by rw [table]; cases call <;> rfl
  have v4 : ip.host.v4_len = s.ip.host.v4_len := by rw [table]
  have v6 : ip.host.v6_len = s.ip.host.v6_len := by rw [table]
  cases queued with
  | full isFull emitEq =>
    refine ⟨true, { s with ip := { s.ip with host := ip.host } }, owed, runEq _ _ emitEq,
      .ringFull _ ?_ ?_ ?_ icmp, ?_⟩
    · cases call <;> exact groups
    · unfold MulticastKept
      conv_lhs => rw [table]
      rw [icmp]
    · rw [← icmp]; exact isFull
    · exact ⟨fits4, fits6, by show ip.host.v4_len.val ≤ 4; rw [v4]; exact ready.addresses4,
        by show ip.host.v6_len.val ≤ 4; rw [v6]; exact ready.addresses6,
        by rw [icmp]; exact ready.countHalf, by rw [icmp]; exact ready.slot,
        by rw [icmp]; exact ready.owes⟩
  | queued ring emitEq owes appended =>
    have added := appended { s.ip with host := { ip.host with icmp := ring } } rfl
    have slots : nextControlSlot ip = nextControlSlot s.ip := by unfold nextControlSlot; rw [icmp]
    rw [octets] at added
    rw [frame] at owes
    have added' : ControlAppended s.ip { s.ip with host := { ip.host with icmp := ring } } call.hop
        (call.octets s.ip) := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := added
      rw [slots] at a7 a8 a9 a10
      rw [icmp] at a1 a2 a3 a4 a5 a6 a8 a9 a10
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    refine ⟨true, { s with ip := { s.ip with host := { ip.host with icmp := ring } } }, _, runEq _ _ emitEq,
      .queued _ ?_ ?_ added', ?_⟩
    · cases call <;> exact groups
    · unfold MulticastKept
      conv_lhs => rw [table]
    · exact ⟨fits4, fits6, by show ip.host.v4_len.val ≤ 4; rw [v4]; exact ready.addresses4,
        by show ip.host.v6_len.val ≤ 4; rw [v6]; exact ready.addresses6,
        by rw [added'.count_eq]; exact ready.countHalf, by rw [added'.size_eq]; exact ready.slot,
        owes⟩

/-- Every group call returns, in one of the three cases. -/
theorem multicast_call_spec {s : Stack R MB} {owed : List StackBoundary.Frame}
    (ready : MulticastReady s.ip owed) (call : MulticastCall) :
    ∃ joined out after, call.run s = ok (joined, out) ∧
      MulticastReceipt call s owed joined out after ∧ MulticastReady out.ip after := by
  cases call with
  | join4 group =>
    obtain ⟨joined, groups, len, table, change⟩ := host_join4 s.ip ready.groups4 group
    cases joined with
    | false =>
      obtain ⟨rfl, rfl⟩ := table.kept rfl
      refine receipt_refused (call := .join4 group) ready ?_ ⟨change, rfl, rfl⟩
      show Stack.join_group4 s group = _
      unfold Stack.join_group4
      rw [table.run_eq, bind_ok]
      rfl
    | true =>
      have yes := change.reportable
      have next : MulticastReady { s.ip with host := { s.ip.host with
          groups4_len := len, groups4 := groups } } owed :=
        { ready with groups4 := table.len_le }
      refine receipt_joined (call := .join4 group) next.groups4 next.groups6 ready
        rfl ⟨change, rfl, rfl⟩
        (emit_join4 next group yes) ?_
      intro sent host emitEq
      show Stack.join_group4 s group = _
      unfold Stack.join_group4
      rw [table.run_eq, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [emitEq, bind_ok]
      rfl
  | leave4 group =>
    obtain ⟨joined, groups, len, table, change⟩ := host_leave4 s.ip ready.groups4 group
    cases joined with
    | false =>
      obtain ⟨rfl, rfl⟩ := table.kept rfl
      refine receipt_refused (call := .leave4 group) ready ?_ ⟨change, rfl, rfl⟩
      show Stack.leave_group4 s group = _
      unfold Stack.leave_group4
      rw [table.run_eq, bind_ok]
      rfl
    | true =>
      have yes := change.reportable
      have next : MulticastReady { s.ip with host := { s.ip.host with
          groups4_len := len, groups4 := groups } } owed :=
        { ready with groups4 := table.len_le }
      refine receipt_joined (call := .leave4 group) next.groups4 next.groups6 ready
        rfl ⟨change, rfl, rfl⟩
        (emit_leave4 next group yes) ?_
      intro sent host emitEq
      show Stack.leave_group4 s group = _
      unfold Stack.leave_group4
      rw [table.run_eq, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [emitEq, bind_ok]
      rfl
  | join6 group =>
    obtain ⟨joined, groups, len, table, change⟩ := host_join6 s.ip ready.groups6 group
    cases joined with
    | false =>
      obtain ⟨rfl, rfl⟩ := table.kept rfl
      refine receipt_refused (call := .join6 group) ready ?_ ⟨change, rfl, rfl⟩
      show Stack.join_group6 s group = _
      unfold Stack.join_group6
      rw [table.run_eq, bind_ok]
      rfl
    | true =>
      have yes := change.reportable
      have next : MulticastReady { s.ip with host := { s.ip.host with
          groups6_len := len, groups6 := groups } } owed :=
        { ready with groups6 := table.len_le }
      refine receipt_joined (call := .join6 group) next.groups4 next.groups6 ready
        rfl ⟨change, rfl, rfl⟩
        (emit_mld next group yes.2 true) ?_
      intro sent host emitEq
      show Stack.join_group6 s group = _
      unfold Stack.join_group6
      rw [table.run_eq, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [emitEq, bind_ok]
      rfl
  | leave6 group =>
    obtain ⟨joined, groups, len, table, change⟩ := host_leave6 s.ip ready.groups6 group
    cases joined with
    | false =>
      obtain ⟨rfl, rfl⟩ := table.kept rfl
      refine receipt_refused (call := .leave6 group) ready ?_ ⟨change, rfl, rfl⟩
      show Stack.leave_group6 s group = _
      unfold Stack.leave_group6
      rw [table.run_eq, bind_ok]
      rfl
    | true =>
      have yes := change.reportable
      have next : MulticastReady { s.ip with host := { s.ip.host with
          groups6_len := len, groups6 := groups } } owed :=
        { ready with groups6 := table.len_le }
      refine receipt_joined (call := .leave6 group) next.groups4 next.groups6 ready
        rfl ⟨change, rfl, rfl⟩
        (emit_mld next group yes false) ?_
      intro sent host emitEq
      show Stack.leave_group6 s group = _
      unfold Stack.leave_group6
      rw [table.run_eq, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [emitEq, bind_ok]
      rfl

end StackGlue.Poll
