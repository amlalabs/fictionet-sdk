import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Glue.PollNetTraceStart

/-! # In a fresh network Link was told nothing -/

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile}

theorem NamedHeld.start {initial : p.State} {start : PublicNetStart p initial} {m : PublicModel p}
    (made : p.InitialModel start m) (g : Program) : NamedHeld m g := by
  constructor
  · intro _ _ _ there
    obtain ⟨_, is⟩ := made.linkStart.ticks _ there
    cases is
  · intro _ there
    rw [made.link] at there; cases there

#print axioms NamedHeld.start

end StackAccept
