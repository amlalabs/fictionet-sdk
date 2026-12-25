import StackProofs.Acceptance.LinkLogKept
import StackProofs.Acceptance.WholeStack

/-! # What binds the link in time, under both forms the text of the whole stack asks

`linkDuties` counts a setting as a call from above. A log of the link is finished in time under it exactly when
it is under `linkRules`, since a setting never helps to finish one. -/

open Machines Machines.Calls LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {s : Settings}

theorem linkDuties_duties (s : Settings) : Duties s.link (linkDuties s) where
  finished := rfl
  time := rfl
  most e own := by
    obtain ⟨below, above⟩ := own
    refine ⟨below, ?_⟩
    change (if e.asked then [none] else ((linkRules s).above e).map some) = [] at above
    split at above
    · cases above
    · exact List.map_eq_nil_iff.mp above
  least e own := ⟨own.1, by change ((linkRules s).above (.rule e)).map some = []; rw [own.2]; rfl⟩

/-- Both forms read the times of a log as the link layer's own form does. -/
theorem duties_latest {W : Type}
    {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties s.link duties) (l : List LinkConfigEv) :
    duties.latest (l.map .of) = (linkConfigRfc s.link).latest l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, Machines.Rfc.latest, of_.time, time_of, ih]

end StackAccept
