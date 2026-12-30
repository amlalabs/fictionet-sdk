import NetProofs.Acceptance.WakeTime
import NetProofs.Top.Calls.Poll
import NetProofs.Top.Calls.PollParts
import StackProofs.Top.Glue.PollReturnsTrace
import StackProofs.Top.Glue.PollWakeInTime

/-! # `Net::poll_at` and `Net::poll_delay` are never later than the first thing due

`wakes_are_in_time` proves `WakesAreInTime`; what it says, and what it does not, is there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open IpLayerTop StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {clock wake : U64} {asked : time.Instant} {due : Option time.Instant} {delay : Option time.Duration}

/-- The answer read from a wake that comes before every deadline is before each of them. -/
private theorem before_deadline (read : PublicWakeAnswer clock asked wake due delay) {E B U W D : Type}
    {r : Rfc E B U W D} {log : List E} (before : WakeBefore r log wake) (t : Nat) (deadline : Deadline r log t) :
    Before (readMicros clock asked) due t := by
  obtain ⟨some_, less⟩ := before deadline.1 t deadline.2
  have small : instantMicros wake ≤ (wake.val : Int) * 1000 := min_le_left _ _
  cases read with
  | never isMax => exact absurd (by rw [isMax]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl) some_
  | dueNow _ _ same _ => exact ⟨_, rfl, by split <;> omega⟩
  | future _ later same _ => exact ⟨_, rfl, by split <;> omega⟩

/-- The answer read from a wake of 0 is the time counted from. -/
private theorem at_once (read : PublicWakeAnswer clock asked wake due delay) (zero : wake.val = 0) :
    ∃ at_, due = some at_ ∧ at_.micros.val = readMicros clock asked := by
  cases read with
  | never isMax =>
    have : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    rw [isMax, this] at zero
    simp [U64.max, U64.numBits] at zero
  | dueNow _ _ same _ => exact ⟨_, rfl, same⟩
  | future _ later _ _ =>
    unfold readMicros instantMicros at later
    rw [max_instant_micros_val] at later
    split at later <;> omega

/-- **`Net::poll_at` and `Net::poll_delay` are in time**, on every network the constructors make, in
every state its public calls reach, asked at any time. -/
theorem wakes_are_in_time : WakesAreInTime := by
  intro p initial n dev start calls m reached asked
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨_, _, tables⟩ := calls.tablesKept first (start.tablesKept first)
  obtain ⟨wake, selected, reads, inTime⟩ := reached.wake_in_time tables.tcp.ready
  obtain ⟨due, delay, atRun, delayRun, read⟩ := reads asked
  change iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp n.iface.core asked n.sockets = ok (due, n.iface.core) at atRun
  change iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp n.iface.core asked n.sockets = ok (delay, n.iface.core) at delayRun
  refine ⟨due, delay, ?_, ?_, before_deadline read inTime.link,
    fun t due => before_deadline read inTime.ip t (ipRoutedExceptIds4_counted .. ▸ due), before_deadline read inTime.tcp,
    fun i sock busy free => at_once read (inTime.udp i sock busy free),
    wake, selected, read⟩
  · change fictionet_net.net.Net.poll_at p.tcp p.udp p.link.mem p.ip.mem n asked = _
    rw [NetCalls.poll_at_eq, atRun, Std.bind_ok]
  · change fictionet_net.net.Net.poll_delay p.tcp p.udp p.link.mem p.ip.mem n asked = _
    rw [NetCalls.poll_delay_eq, delayRun, Std.bind_ok]

#print axioms wakes_are_in_time

end NetAccept
