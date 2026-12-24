import StackProofs.Acceptance.LateWrong
import StackProofs.Acceptance.WholeStack

/-! # A stack that names no time for a poll while text waits

The program slept, gave 400 octets on a connection whose window is 300, and asks when the next poll is needed. No poll has
seen the octets yet. A stack that answers "none", or a time after the override timeout from now on is over, is refused by
`WakesFor.late`: a program that sleeps as long as it is told would never send them. It is said of the answer alone, for
every record that reads so: no theorem carries it to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.TcpAuditR3Witnesses

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r : Records} {g : Program} {step : Step} {from_ : Int}

/-- The answer is a time, and no later than the timeout from the question on. -/
theorem wakes_for_waiting {due : Option Int} {nm : fictionet_interface_streams.tcp.TcpName}
    (waiting : ConnectionNow o s r nm fun c log => c.agreed = agreed ∧ entries log = held ∧
      ¬ Held s r False (msOf from_ + 1002) (connectionPath r nm c))
    (settled : ∀ polled, g.settledAt = some polled → msOf polled ≤ msOf from_) (wakes : WakesFor o s r g step from_ due) :
    ∃ at_, due = some at_ ∧ at_ < max from_ (((msOf from_ + 1003 : Nat) : Int) * 1000) + 1 := by
  have late : Late o s r (g.polledAt ++ [(msOf from_, r)]) False (msOf from_ + 1002) := by
    refine .tcp nm ?_
    obtain ⟨cs, c, log, named, reads, now_, took, is, log_is, free⟩ := waiting
    refine ⟨cs, c, log, named, reads, now_, took, by rw [log_is]; decide +kernel, ?_, free⟩
    rw [log_is]
    refine .override (msOf from_) 5 (by decide) ?_ (.inl ⟨r, by simp, cs, c, log, named, reads, now_, took, log_is⟩) (by omega)
      (by rw [is]; exact held_free _)
    intro j low high
    obtain rfl : j = 5 := by change j ≤ 5 at high; omega
    rw [is]; exact held_waits
  obtain ⟨at_, isDue, before⟩ := wakes.late _ (fun polled at_ => (settled polled at_).trans (by omega)) late
  refine ⟨at_, isDue, ?_⟩
  push_cast at before ⊢
  split at before <;> omega

/-- **"None" is refused.** -/
theorem neverNamesATime_refuted {nm : fictionet_interface_streams.tcp.TcpName}
    (waiting : ConnectionNow o s r nm fun c log => c.agreed = agreed ∧ entries log = held ∧
      ¬ Held s r False (msOf from_ + 1002) (connectionPath r nm c))
    (settled : ∀ polled, g.settledAt = some polled → msOf polled ≤ msOf from_) : ¬ WakesFor o s r g step from_ none :=
  fun wakes => by obtain ⟨_, no, _⟩ := wakes_for_waiting waiting settled wakes; cases no

end StackAccept
