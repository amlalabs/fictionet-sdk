import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `RecordsHold.crossed.udp`: UDP's record is allowed by UDP's rules

The clause is `Crossed.udp` (Acceptance/Rules.lean): `Kept (udpRules s) udpReading` of UDP's run and of
the ordinary items of its list. A reached state has it for the same form read by the reading of the
trace theorem (`PublicCrossed.udp`); the two readings are one.

The two equations on the settings are premises here: the start of the trace owes them
(`MadeAsAsked`), not the poll. -/

open fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The text's reading of UDP's items is the one the model is read by. -/
theorem udpReading_eq : udpReading = publicUdpReading := rfl

/-- UDP's record at a reached state is allowed by the text's UDP rules. -/
theorem crossed_udp {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {s : Settings}
    (facts : s.udpFacts = m.base.udpFacts) (start : s.udpStart = m.base.udpCfg) :
    Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog) := by
  unfold udpRules
  rw [facts, start, records.udpRun, records.udpLog.ordinary_eq, udpReading_eq]
  exact reached.crossed.udp

#print axioms crossed_udp

end StackAccept
