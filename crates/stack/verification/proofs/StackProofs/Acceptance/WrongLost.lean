import StackProofs.Acceptance.Sent
import StackProofs.Acceptance.Written.Record

/-! # A SYN lost to a next hop that did not answer

`Unsent.lost` holds till the retransmission timer is due, and no longer: a host that stays silent past that time is refused,
with the expiry on its record or without. No theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.R3Witnesses (sendMore1 recvMore1)

set_option autoImplicit false

namespace StackAccept

open Written
open HeldBack (agreed)

/-- The SYN went at 1 and was lost, and the timeout is a second. -/
def silentSteps : List Move := [.opens 1, .goes 1 1000 0 2]

/-- Then the timer ran out, and the SYN did not go again. -/
def expiredSteps : List Move := silentSteps ++ [.expired 1001]

/-- TCP's rules allow both logs: each can stand in a record (`Stands.now`). -/
theorem silent_stands : Stands silentSteps := by stands
theorem expired_stands : Stands expiredSteps := by stands

def lostSyn : Tx := goesTx 1 1000 0 2 [] false 65535

theorem lost_waits : WaitsForTimer agreed (logOf silentSteps) lostSyn sendMore1 1001 :=
  ⟨(logOf silentSteps).take 1, [], rfl, by decide, by simp, by decide +kernel⟩

/-- **A host with no expiry on record is refused** from a millisecond after the timer was due. -/
theorem lost_silent_refuted (now : Nat) (late : 1002 ≤ now) (x : Tx) (more : SendMore) :
    ¬ WaitsForTimer agreed (logOf silentSteps) x more now := by
  rintro ⟨before, after, is, -, -, soon⟩
  have mem : Entry.sent x more ∈ logOf silentSteps := by rw [is]; simp
  obtain ⟨rfl, rfl⟩ : x = lostSyn ∧ more = sendMore1 := by simpa [logOf, silentSteps, Move.entry, lostSyn] using mem
  have due : (lostSyn.t : Rat) + wholeRto tcpEndpointConfig.rto agreed (logOf silentSteps) + 1 = 1002 := by decide +kernel
  rw [due] at soon
  exact absurd late (Nat.not_le.mpr (by exact_mod_cast soon))

/-- **A host whose timer ran out, and that did not send the SYN again, is refused** at any time. -/
theorem expired_refuted (now : Nat) (x : Tx) (more : SendMore) : ¬ WaitsForTimer agreed (logOf expiredSteps) x more now := by
  rintro ⟨before, after, is, -, none_, -⟩
  have at_ : (logOf expiredSteps)[before.length]? = some (.sent x more) := by rw [is]; simp
  have rest : after = (logOf expiredSteps).drop (before.length + 1) := by rw [is]; simp
  have short : before.length < 3 := (List.getElem?_eq_some_iff.mp at_).1
  refine none_ 1001 (rest ▸ ?_)
  interval_cases before.length <;> cases at_
  exact List.mem_singleton_self _

end StackAccept

#print axioms StackAccept.lost_waits
#print axioms StackAccept.lost_silent_refuted
#print axioms StackAccept.expired_refuted
