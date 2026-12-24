import StackProofs.Top.Accept.StandsAt
import StackProofs.Top.Accept.RunSettings
import StackProofs.Top.Glue.PollNetTraceStart

/-! # OPEN: the first ledger is true of a fresh network

NOT PROVED. `Replay.nil` starts with a ledger that holds only the receive limit and the clock. That the
state the constructors made holds what it says (`ProgramOf`) is the one part of what stands at the start
that no theorem gives. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

theorem programOf_start {initial : p.State} {start : PublicNetStart p initial} {s : Settings}
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m)
    (reached : PublicReached p initial m) :
    ProgramOf codeOffsets s initial { limit := s.receiveLimit, now := s.started } {} := sorry

end StackAccept.FinalOpen
