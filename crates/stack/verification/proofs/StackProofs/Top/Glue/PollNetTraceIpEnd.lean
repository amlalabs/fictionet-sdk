import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEgressEnd
import StackProofs.Top.Glue.PollNetTraceIpOp

/-! # What the end of a phase of egress asks of IP

The end tells IP that it may send, when lookups were put off and nothing else goes on. It asks nothing more of IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {s out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr}

/-- The calls on IP that the end of a phase makes. -/
def EgressEnd.ipCalls (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr) (ended : EgressEnd) : Result (List (IpCallAt R MB)) := do
  let goes ← match ended with
    | .full => ok false
    | .again => ok true
    | .quiet asked => StackEffect.goesOn udp s.ifaceState.stack s.sockets.udp.udp asked
  if goes = false ∧ s.ifaceState.stack.lookups = .PutOff then
    let ip ← (StackDriven.ipTakes R MB).LayerInst.unblocked s.ifaceState.stack.ip
    ok [⟨.unblocked, s.ifaceState.stack.last_now, s.ifaceState.stack.ip, ip⟩]
  else ok []

/-- There is one at most, and it tells IP that it may send. -/
theorem EgressEnd.ipCalls_told {ended : EgressEnd} {calls : List (IpCallAt R MB)} (made : ended.ipCalls udp s = ok calls) :
    calls = [] ∨ ∃ ip, calls = [⟨.unblocked, s.ifaceState.stack.last_now, s.ifaceState.stack.ip, ip⟩] := by
  obtain ⟨_, -, made⟩ := Library.bind_ok_inv made
  split at made
  · obtain ⟨ip, -, made⟩ := Library.bind_ok_inv made
    exact .inr ⟨ip, (Library.ok_inj made).symm⟩
  · exact .inl (Library.ok_inj made).symm

theorem EgressEnd.settle_calls {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (run : ended.settle tcp udp s marked = ok (answer, out)) :
    ∃ calls, ended.ipCalls udp s = ok calls ∧ IpCallsRan calls s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  have told {lookups : Lookups} {stack : stackOn! lm R MB} {set}
      (took : Stack.link_took lm.mem (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
        { s.ifaceState.stack with lookups } s.sockets = ok (stack, set)) :
      ∃ calls, (do
        let ip ← (StackDriven.ipTakes R MB).LayerInst.unblocked s.ifaceState.stack.ip
        ok [⟨.unblocked, s.ifaceState.stack.last_now, s.ifaceState.stack.ip, ip⟩] : Result (List (IpCallAt R MB))) =
          ok calls ∧ IpCallsRan calls s.ifaceState.stack.ip stack.ip := by
    obtain ⟨ip, heard, _, rfl⟩ := StackEffect.link_took_ran took
    have heard : (StackDriven.ipTakes R MB).LayerInst.unblocked s.ifaceState.stack.ip = ok ip := heard
    exact ⟨_, by rw [heard, Std.bind_ok], .one (.unblocked heard)⟩
  cases ended with
  | again => cases Library.ok_inj run; exact ⟨[], by simp [ipCalls], .none _⟩
  | quiet asked =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨on, -, rfl, rfl⟩ | ⟨on, off, _, took, -, rfl⟩ | ⟨on, off, -, rfl, rfl⟩ := StackEffect.quiet_ran ran
    · exact ⟨[], by simp [ipCalls, on], .none _⟩
    · simpa [ipCalls, on, off] using told took
    · exact ⟨[], by simp [ipCalls, on, off], .none _⟩
  | full =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rw [StackEffect.full_eq] at ran
    obtain ⟨⟨stack, _⟩, took, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    split at took
    · rename_i off; simpa [ipCalls, off] using told took
    · rename_i on; cases Library.ok_inj took; exact ⟨[], by simp [ipCalls, on], .none _⟩

end StackGlue.Poll
