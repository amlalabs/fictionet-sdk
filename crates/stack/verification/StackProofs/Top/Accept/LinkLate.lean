import LinkLayer.Top.Ahead
import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.LinkLog

/-! # What the text calls late is a deadline of Link's log that passed

`NdLate` of the whole-stack statement, read in the log the link keeps. -/

open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {l : List LinkConfigEv} {q : LinkHost} {t : Nat}

open Classical in
/-- A timer of Neighbor Discovery that is late at `t` is overdue at `t + 1`. With no frame refused, what the device put
off does not count. -/
theorem NdLate.not_ahead {noRoom : Prop} {read : (Nat → Option Bool) → Nat → Option Bool} (late : NdLate s noRoom q t)
    (reads : ∀ off, read off = if noRoom then off else fun _ => none) (allowed : (linkConfigRfc s.link).Allowed l)
    (runs : Runs (· = LinkHost.first s.link) (LinkStep s.link) (l.map .of) q) : ¬ AheadBy read s.link l (t + 1) := by
  intro ahead
  obtain ⟨_, runs'⟩ := allowed
  obtain ⟨cs, rfl, back⟩ := runs_back runs' runs
  have ahead := ahead _ back
  rw [reads] at ahead
  unfold NdLate at late
  split at late <;> simp_all only [↓reduceIte] <;> exact late.elim (ahead 1000) fun fast => ahead 0 fast.2

#print axioms NdLate.not_ahead

end StackAccept
