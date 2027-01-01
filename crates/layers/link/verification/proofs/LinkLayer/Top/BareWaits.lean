import LinkLayer.Top.BareQuiet
import LinkLayer.Top.LookupOwed

/-! # On a bare IP link no lookup waits

Such a link opens no row of its table, and no row has asked for anything (`BareQuiet`). -/

open Aeneas.Std fictionet_layer_link
open LinkLayerForm LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

variable {link : lm.State}

theorem _root_.LinkLayerForm.BareQuiet.rows_due (quiet : BareQuiet link) : RowsDue link := by
  obtain ⟨_, _, inv⟩ := quiet
  exact fun _ row member open_ => absurd open_ (inv.nb_idle row member).1

theorem _root_.LinkLayerForm.BareQuiet.not_waits (quiet : BareQuiet link) {address : U32} {t : U64} :
    ¬ Waits4 link address t := by
  obtain ⟨_, _, inv⟩ := quiet
  rintro (⟨row, member, open_, -⟩ | rests)
  · exact (inv.nb_idle row member).1 open_
  · have first : link.neighbours.val[0]'inv.enough_places.neighbour ∈ link.neighbours.val := List.getElem_mem _
    have idle := inv.nb_idle _ first
    have rest := (rests _ first).2
    rw [restsUntil, ite_eq_right idle.1, idle.2.2] at rest
    exact Nat.not_lt_zero _ rest

#print axioms LinkLayerForm.BareQuiet.rows_due
#print axioms LinkLayerForm.BareQuiet.not_waits

end LinkLayerTop
