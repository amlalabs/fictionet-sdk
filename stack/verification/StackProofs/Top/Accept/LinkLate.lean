import LinkLayer.Top.Ahead
import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.LinkLog

/-! # What the text calls late is a deadline of Link's log that passed

`NdLate` of the whole-stack statement, read in the log the link keeps. -/

open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {l : List LinkConfigEv} {q : LinkHost} {t : Nat}

/-- When no frame was refused, a timer of Neighbor Discovery that is late at `t` is overdue at `t + 1`. -/
theorem NdLate.not_ahead (late : NdLate s False q t) (allowed : (linkConfigRfc s.link).Allowed l)
    (runs : Runs (· = LinkHost.first s.link) (LinkStep s.link) (l.map .of) q) : ¬ Ahead s.link l (t + 1) := by
  intro ahead
  obtain ⟨_, runs'⟩ := allowed
  obtain ⟨cs, rfl, read⟩ := runs_back runs' runs
  simp only [NdLate, ite_false] at late
  exact late.elim (ahead cs read 1000 fun _ => none) fun fast => ahead cs read 0 (fun _ => none) fast.2

#print axioms NdLate.not_ahead

end StackAccept
