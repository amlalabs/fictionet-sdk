import LinkLayer.Top.Ahead
import StackProofs.Acceptance.Late
import StackProofs.Acceptance.LinkLog

/-! # What the text calls late is a deadline of Link's log that passed

`NdLate` of the whole-stack statement, for a record in which every setting was made by a setter. -/

open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {l : List LinkConfigEv} {q : LinkHost} {t : Nat}

/-- When no frame was refused, a timer of Neighbor Discovery that is late at `t` is overdue at `t + 1`. -/
theorem NdLate.not_ahead (late : NdLate s False q t) (setters : BySetters l) (allowed : (linkConfigRfc s.link).Allowed l)
    (runs : Runs (· = LinkHost.first s.link) (LinkStep s.link) (l.map .of) q) : ¬ Ahead s.link l (t + 1) := by
  intro ahead
  obtain ⟨cs, runs'⟩ := allowed
  obtain ⟨broadcasts, station, agree⟩ := runs_agree (runs_of setters runs') runs
  have settings : q.settings s.link = effectiveConfig s.link cs := by
    change _ = (LinkHost.of cs).settings s.link
    simp only [LinkHost.settings, broadcasts, station]
  have moved : LinkLayerProgress.StateAgree { cs.state with nd := { cs.state.nd with deferrals := fun _ => none } }
      { q.state with nd := { q.state.nd with deferrals := fun _ => none } } := { agree with deferrals_eq := rfl }
  have none_ (slack : Nat) := fun overdue => ahead cs runs' slack (fun _ => none) ((moved.overdue_iff _).mpr overdue)
  simp only [NdLate, ite_false, settings] at late
  exact late.elim (none_ 1000) fun fast => none_ 0 fast.2

#print axioms NdLate.not_ahead

end StackAccept
