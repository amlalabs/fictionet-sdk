import TcpEngineSpec.ReceiveReach

/-!
# The SACK scoreboard stays separated (T0 03:40, for T9 (D))

RFC 2018 section 5 and RFC 6675 section 3: the scoreboard records the
peer's SACK blocks as disjoint, non-touching ranges (`Scoreboard.Sep`).
`ReceiveReach.step_keeps` already proves every step keeps it; this file
states it as a TCB fact in the form `Tcb.Carried` takes, with its start.
-/

namespace TcpSpec

/-- The recorded SACK blocks are separated. -/
def Tcb.SacksSep (t : Tcb) : Prop := Scoreboard.Sep t.peerSacks

/-- Every step keeps it. -/
theorem step_sacksSep (t : Tcb) (c : Choice) (time : Tick) (e : Event) (h : t.SacksSep) :
    (step t c time e).1.SacksSep :=
  (ReceiveReach.step_keeps t c time e).2.2.1 h

/-- Moving the clock keeps it. -/
theorem advance_sacksSep (t : Tcb) (time : Tick) (h : t.SacksSep) : (advance t time).SacksSep := h

/-- The start has it. -/
theorem initial_sacksSep (config : Tcb) (recovery : Bool) : (initial config recovery).SacksSep :=
  Scoreboard.sep_nil

#print axioms step_sacksSep
#print axioms initial_sacksSep

end TcpSpec
