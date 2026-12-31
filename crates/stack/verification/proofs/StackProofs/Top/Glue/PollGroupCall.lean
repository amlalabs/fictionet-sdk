import FictionetStack.Groups.Stack_join_group4
import FictionetStack.Groups.Stack_leave_group4
import FictionetStack.Groups.Stack_join_group6
import FictionetStack.Groups.Stack_leave_group6
import IpLayer.Top.Form.Settings
import IpLayer.Top.Multicast.ReportsAt
import StackProofs.Top.Glue.PollEntryIpConfigNative

/-! # The four group calls of the stack are the ones of IP's host

What such a call answers, and what it leaves to report, are IP's facts (`GroupCallAnswers`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The IPv4 groups joined, in table order. -/
def liveGroups4 (ip : StackDriven.IpState im) : List U32 := groups4Of ip.host

/-- The IPv6 groups joined, in table order. -/
def liveGroups6 (ip : StackDriven.IpState im) : List U128 := groups6Of ip.host

/-- The native call. -/
def _root_.IpLayerTop.MulticastCall.run (s : stackOn! lm im) : MulticastCall → Result (Bool × stackOn! lm im)
  | .join4 group => Stack.join_group4 lm.mem im.mem s group
  | .leave4 group => Stack.leave_group4 lm.mem im.mem s group
  | .join6 group => Stack.join_group6 lm.mem im.mem s group
  | .leave6 group => Stack.leave_group6 lm.mem im.mem s group

/-- The stack `out` is `s` but for IP's two group tables and the reports it still has to send. -/
def MulticastKept (s out : stackOn! lm im) : Prop :=
  out = { s with ip := { s.ip with host := { s.ip.host with
    groups4 := out.ip.host.groups4, groups4_len := out.ip.host.groups4_len
    groups6 := out.ip.host.groups6, groups6_len := out.ip.host.groups6_len
    reports := out.ip.host.reports } } }

private theorem run_host (s : stackOn! lm im) (call : MulticastCall) :
    call.run s = (do
      let (answer, host) ← call.onHost (ipMem im) s.ip.host
      ok (answer, { s with ip := { s.ip with host } })) := by
  cases call <;>
    simp only [MulticastCall.run, MulticastCall.onHost, MulticastCall.onTables, MulticastCall.report, Stack.join_group4,
      Stack.leave_group4, Stack.join_group6, Stack.leave_group6, Std.bind_assoc] <;>
    congr 1 <;> funext ⟨answer, host⟩ <;> cases answer <;> simp

/-- **Every group call returns**, with IP's answer. -/
theorem group_call_returns {s : stackOn! lm im} {due : List MulticastCall} (at_ : ReportsAt s.ip.host due)
    (call : MulticastCall) : ∃ answer out, call.run s = ok (answer, out) ∧
      GroupCallAnswers s.ip.host call answer out.ip.host ∧ MulticastKept s out := by
  obtain ⟨answer, host, run, answers⟩ := group_call_answers (ipMem im) at_.tables call
  refine ⟨answer, { s with ip := { s.ip with host } }, by simp [run_host, run], answers, ?_⟩
  unfold MulticastKept
  conv_lhs => rw [answers.others]

/-- What a group call that returned answered, and what it left. -/
theorem group_call_ran {s out : stackOn! lm im} {due : List MulticastCall} {call : MulticastCall} {answer : Bool}
    (at_ : ReportsAt s.ip.host due) (run : call.run s = ok (answer, out)) :
    GroupCallAnswers s.ip.host call answer out.ip.host ∧ MulticastKept s out := by
  obtain ⟨_, _, ran, told⟩ := group_call_returns at_ call
  cases Library.ok_inj (run.symm.trans ran)
  exact told

/-- The event of a native group call. -/
def groupCallOf (call : MulticastCall) (out : stackOn! lm im) (answer : Bool) : IpGroupCall where
  call := call
  answer := answer
  groups4 := liveGroups4 out.ip
  groups6 := liveGroups6 out.ip

#print axioms group_call_returns
#print axioms group_call_ran

end StackGlue.Poll
