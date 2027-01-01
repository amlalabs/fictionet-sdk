import NetProofs.Acceptance.NetworkCalls
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.Stands
import NetProofs.Top.Calls.Poll
import StackProofs.Top.Glue.PollWakeInTime

/-! # `Net::poll_at` answers no later than now when the stack's wake is not past its clock -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {now : fictionet_core.Time}

/-- The answer for a wake that is not past the clock is the time counted from. -/
private theorem at_the_clock {clock wake : U64} {due : Option fictionet_core.Time} {delay : Option core.time.Duration}
    (read : PublicWakeAnswer clock now wake due delay) (most : clock.val ≤ U64.max / 1000)
    (early : wake.val ≤ clock.val) : ∃ at_, due = some at_ ∧ at_.micros.val = readMicros clock now := by
  rw [U64.max_eq] at most
  cases read with
  | never isMax => rw [isMax] at early; exact absurd (early.trans most) (by decide)
  | dueNow _ _ same _ => exact ⟨_, rfl, same⟩
  | future _ later _ _ =>
    unfold readMicros instantMicros at later
    split at later <;> omega

/-- For a time not before the interface's own, the time counted from is that one. -/
private theorem counted_from_now (reached : ∃ m, PublicReached p (stateOf n dev) m)
    (after : n.iface.core.now.micros.val ≤ now.micros.val) :
    readMicros n.iface.core.stack.last_now now ≤ now.micros.val := by
  obtain ⟨_, reached⟩ := reached
  obtain ⟨_, read, value⟩ := Machines.as_millis_spec n.iface.core.now
  obtain rfl := Library.ok_inj (read.symm.trans reached.lower.timeRead)
  unfold readMicros instantMicros
  split
  · change n.iface.core.stack.last_now.val = _ at value
    omega
  · exact le_rfl

theorem due_by_now {s : Settings} {k : Nat} {m : PublicModel p} {g : Program} {r : Records}
    (stood : Stood codeOffsets s k (stateOf n dev) m g r) (live : ∃ dev : p.D, Live (stateOf n dev))
    (early : ∀ wake, PublicWakeSelected p.tcp p.udp n.iface.core n.sockets wake → PublicWakeInTime p (stateOf n dev) m wake →
      wake.val ≤ n.iface.core.stack.last_now.val)
    (after : n.iface.core.now.micros.val ≤ now.micros.val) :
    ∃ due, nativeNetwork.pollAt p n now = ok (some due) ∧ due.micros.val ≤ now.micros.val := by
  have reached := stood.with_.reached
  obtain ⟨_, _, -, tables⟩ := live
  obtain ⟨wake, selected, reads, inTime⟩ := reached.wake_in_time tables.tcp.ready
  obtain ⟨_, _, run, -, answer⟩ := reads now
  obtain ⟨due, rfl, same⟩ := at_the_clock answer reached.lower.maxTime (early wake selected inTime)
  refine ⟨due, run, same.trans_le (counted_from_now ⟨m, reached⟩ after)⟩

#print axioms due_by_now

end NetAccept
