import StackProofs.Top.Glue.PollEgressEnd
import StackProofs.Top.Glue.PollNetTraceIpPartsRan

/-! # What the end of a phase of egress asks of IP

The end tells IP that it may send, when lookups were put off and nothing else goes on. It asks nothing more of IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The calls on IP that the end of a phase makes. -/
def EgressEnd.ipCalls (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (ended : EgressEnd) : Result (List (IpCallAt im)) := do
  let tells ← match ended with
    | .full => ok (decide (s.ifaceState.stack.lookups ≠ .Last))
    | .again => ok false
    | .spent => do
      let goes ← StackEffect.goesOn udp s.ifaceState.stack s.sockets.udp.udp false
      ok (!goes && StackEffect.Tx.putOff s.ifaceState.stack.lookups)
    | .quiet asked => do
      let goes ← StackEffect.goesOn udp s.ifaceState.stack s.sockets.udp.udp asked
      ok (!goes && StackEffect.Tx.putOff s.ifaceState.stack.lookups)
  if tells then
    let ip ← (StackDriven.ipTakes im).LayerInst.unblocked s.ifaceState.stack.ip
    ok [⟨.unblocked, s.ifaceState.stack.last_now, s.ifaceState.stack.ip, ip⟩]
  else ok []

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {s out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}

/-- There is one at most, and it tells IP that it may send. -/
theorem EgressEnd.ipCalls_told {ended : EgressEnd} {calls : List (IpCallAt im)} (made : ended.ipCalls udp s = ok calls) :
    calls = [] ∨ ∃ ip, calls = [⟨.unblocked, s.ifaceState.stack.last_now, s.ifaceState.stack.ip, ip⟩] := by
  obtain ⟨_, -, made⟩ := Library.bind_ok_inv made
  split at made
  · obtain ⟨ip, -, made⟩ := Library.bind_ok_inv made
    exact .inr ⟨ip, (Library.ok_inj made).symm⟩
  · exact .inl (Library.ok_inj made).symm

private theorem told_calls {lookups : Lookups} {stack : stackOn! lm im} {set}
    (took : Stack.link_took lm.mem im.mem (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      { s.ifaceState.stack with lookups } s.sockets = ok (stack, set)) :
    ∃ calls, (do
      let ip ← (StackDriven.ipTakes im).LayerInst.unblocked s.ifaceState.stack.ip
      ok [⟨.unblocked, s.ifaceState.stack.last_now, s.ifaceState.stack.ip, ip⟩] : Result (List (IpCallAt im))) =
        ok calls ∧ IpCallsRan calls s.ifaceState.stack.ip stack.ip := by
  obtain ⟨ip, heard, _, rfl⟩ := StackEffect.link_took_ran took
  have heard : (StackDriven.ipTakes im).LayerInst.unblocked s.ifaceState.stack.ip = ok ip := heard
  exact ⟨_, by rw [heard, Std.bind_ok], .one (.unblocked heard)⟩

private theorem quiet_calls {asked marked : Bool} {answer : Bool × Bool}
    (run : (EgressEnd.quiet asked).settle tcp udp s marked = ok (answer, out)) :
    ∃ calls, (EgressEnd.quiet asked).ipCalls udp s = ok calls ∧
      IpCallsRan calls s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨on, -, rfl, rfl⟩ | ⟨on, off, _, took, -, rfl⟩ | ⟨on, off, -, rfl, rfl⟩ := StackEffect.quiet_ran ran
  · exact ⟨[], by simp [EgressEnd.ipCalls, on], .none _⟩
  · simpa [EgressEnd.ipCalls, on, off] using told_calls took
  · exact ⟨[], by simp [EgressEnd.ipCalls, on, off], .none _⟩

private theorem full_calls {marked : Bool} {answer : Bool × Bool}
    (run : EgressEnd.full.settle tcp udp s marked = ok (answer, out)) :
    ∃ calls, EgressEnd.full.ipCalls udp s = ok calls ∧
      IpCallsRan calls s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rw [StackEffect.full_eq] at ran
  obtain ⟨⟨_, _⟩, ends, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  unfold StackEffect.lookupsEnd at ends
  split at ends
  · rename_i last; cases Library.ok_inj ends; exact ⟨[], by simp [EgressEnd.ipCalls, last], .none _⟩
  · rename_i off
    obtain ⟨_, took, ends⟩ := Library.bind_ok_inv ends
    rw [(StackEffect.Tx.takePlace_ran took).frame] at ends
    simpa [EgressEnd.ipCalls, off] using
      told_calls (s := { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with link := _, link_due := _, lookup_at := _ } } }) ends

/-- **The end of a phase made the calls listed for it.** -/
theorem EgressEnd.settle_calls {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (run : ended.settle tcp udp s marked = ok (answer, out)) :
    ∃ calls, ended.ipCalls udp s = ok calls ∧ IpCallsRan calls s.ifaceState.stack.ip out.ifaceState.stack.ip := by
  cases ended with
  | again => cases Library.ok_inj run; exact ⟨[], by simp [ipCalls], .none _⟩
  | quiet => exact quiet_calls run
  | full => exact full_calls run
  | spent =>
    obtain ⟨-, goes⟩ | ⟨_, _, stops, run⟩ := spent_ran run
    · exact quiet_calls goes
    obtain ⟨off, on, rfl⟩ := quiet_stops stops
    obtain ⟨calls, listed, ran⟩ := full_calls run
    obtain rfl : calls = [] := by simpa [ipCalls] using listed.symm
    exact ⟨[], by simp [ipCalls, off, on], ran⟩

end StackGlue.Poll
