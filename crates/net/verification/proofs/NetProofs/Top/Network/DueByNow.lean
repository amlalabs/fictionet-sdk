import NetProofs.Acceptance.NetworkCalls
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.Stands
import NetProofs.Top.Calls.Poll
import StackProofs.Top.Glue.PollWakeInTime

/-! # `Net::poll_at` answers no later than now when the stack's wake is not past its clock

A time below zero counts as zero, so for one the answer is zero at the latest. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {now : time.Instant}

/-- The answer for a wake that is not past the clock is the time counted from. -/
private theorem at_the_clock {clock wake : U64} {due : Option time.Instant} {delay : Option time.Duration}
    (read : PublicWakeAnswer clock now wake due delay) (most : clock.val ≤ facade.MAX_INSTANT_MS.val)
    (early : wake.val ≤ clock.val) : ∃ at_, due = some at_ ∧ at_.micros.val = readMicros clock now := by
  rw [max_instant_ms_val] at most
  cases read with
  | never isMax => rw [isMax] at early; exact absurd (early.trans most) (by decide)
  | dueNow _ _ same _ => exact ⟨_, rfl, same⟩
  | future _ later _ _ =>
    unfold readMicros instantMicros at later
    split at later <;> omega

/-- For a time not before the interface's own, the time counted from is that one, or zero. -/
private theorem counted_from_now (reached : ∃ m, PublicReached p (stateOf n dev) m)
    (after : n.iface.core.now.micros.val ≤ now.micros.val) :
    readMicros n.iface.core.stack.last_now now ≤ max now.micros.val 0 := by
  obtain ⟨_, reached⟩ := reached
  obtain ⟨_, read, value⟩ := CoreClock.micros_to_ms_spec n.iface.core.now.micros
  obtain rfl := Library.ok_inj (read.symm.trans reached.lower.timeRead)
  unfold readMicros instantMicros
  split
  · change n.iface.core.stack.last_now.val = _ at value
    omega
  · exact le_max_left _ _

theorem due_by_now {s : Settings} {k : Nat} {m : PublicModel p} {g : Program} {r : Records}
    (stood : Stood codeOffsets s k (stateOf n dev) m g r) (live : ∃ dev : p.D, Live (stateOf n dev))
    (early : ∀ wake, PublicWakeSelected p.tcp p.udp n.iface.core n.sockets wake → PublicWakeInTime p (stateOf n dev) m wake →
      wake.val ≤ n.iface.core.stack.last_now.val)
    (after : n.iface.core.now.micros.val ≤ now.micros.val) :
    ∃ due left, nativeNetwork.pollAt p n now = ok (some due, left) ∧ due.micros.val ≤ max now.micros.val 0 := by
  have reached := stood.with_.reached
  obtain ⟨_, _, -, tables⟩ := live
  obtain ⟨wake, selected, reads, inTime⟩ := reached.wake_in_time tables.tcp.ready
  obtain ⟨_, _, run, -, answer⟩ := reads now
  obtain ⟨due, rfl, same⟩ := at_the_clock answer reached.lower.maxTime (early wake selected inTime)
  refine ⟨due, n, ?_, same.trans_le (counted_from_now ⟨m, reached⟩ after)⟩
  change iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp n.iface.core now n.sockets = _ at run
  change fictionet_net.net.Net.poll_at p.tcp p.udp p.link.mem p.ip.mem n now = _
  rw [NetCalls.poll_at_eq, run, Std.bind_ok]
  rfl

#print axioms due_by_now

end NetAccept
