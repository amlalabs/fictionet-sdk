import StackProofs.Acceptance.HeldBack.Log
import StackProofs.Acceptance.WholeStack
import StackProofs.Acceptance.Written.Echo

/-! # A stack that names no time for a poll while text waits

The program slept, gave text on a connection, and asks when the next poll is needed. No poll has seen the text yet. A stack that
answers "none", or a time after the override timeout from now on is over, is refused by `WakesFor.late`: a program that sleeps as
long as it is told would never send the text. It is said of the answer alone, for every record that reads so (`text_waits` is
one): no theorem carries it to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_datagrams (IcmpMessage)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r : Records} {g : Program} {step : Step} {from_ : Int} {nm : TcpName}

/-- Text waits on the connection at `now`. The connection is established and has not ended, nothing is in flight, the window of
the peer is not zero, no ECN echo keeps the text back, and no layer below does. -/
def TextWaits (s : Settings) (r : Records) (nm : TcpName) (now : Nat) (c : Inc IcmpMessage)
    (log : List (Ev IcmpMessage)) : Prop :=
  ended (proj (entries log)) = false ∧ Waits c.agreed (entries log) ∧ 0 < queued c.agreed (entries log) ∧
    zeroWindowRegime c.agreed (proj (entries log)) = false ∧ ¬ EcnHeld c.agreed (entries log) now ∧
    ¬ Held s r False now (connectionPath r nm c)

/-- The answer is a time, and no later than the timeout from the question on. -/
theorem wakes_for_waiting {due : Option Int} (waiting : ConnectionNow o s r nm (TextWaits s r nm (msOf from_ + 1002)))
    (wakes : WakesFor o s r g step from_ due) :
    ∃ at_, due = some at_ ∧ at_ < max from_ (((msOf from_ + 1003 : Nat) : Int) * 1000) + 1 := by
  have late : Late o s r (g.polledAt ++ [(msOf from_, r)]) False False (msOf from_ + 1002) := by
    obtain ⟨cs, c, log, named, reads, now_, took, lives, waits, some_, opened, unechoed, free⟩ := waiting
    refine .tcp nm ⟨cs, c, log, named, reads, now_, took, lives, ?_, by rwa [or_self]⟩
    refine .override (msOf from_) (entries log).length le_rfl (fun j low high => ?_)
      (.inl ⟨r, by simp, cs, c, log, named, reads, now_, took, by rw [List.take_length]⟩) (by omega) unechoed
    rw [List.take_of_length_le low]
    exact ⟨waits, some_, opened⟩
  obtain ⟨at_, isDue, before⟩ := wakes.late _ (by omega) late
  refine ⟨at_, isDue, ?_⟩
  push_cast at before ⊢
  split at before <;> omega

/-- **"None" is refused.** -/
theorem neverNamesATime_refuted (waiting : ConnectionNow o s r nm (TextWaits s r nm (msOf from_ + 1002))) :
    ¬ WakesFor o s r g step from_ none :=
  fun wakes => by obtain ⟨_, no, _⟩ := wakes_for_waiting waiting wakes; cases no

open HeldBack Written in
/-- **Text waits at every time**, in a record that the rules allow: the program gave four octets after the handshake, and none
went. -/
theorem text_waits (now : Nat) : ConnectionNow offsets settings (records (steps false .none)) connName
    (TextWaits settings (records (steps false .none)) connName now) := by
  refine stands.now ?_
  rw [TextWaits, entries_log, path rfl]
  exact ⟨by decide +kernel, by unfold Waits; decide +kernel, by decide +kernel, by decide +kernel,
    not_held (by decide +kernel), free rfl rfl⟩

end StackAccept
