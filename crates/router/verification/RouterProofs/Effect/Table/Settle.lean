import FictionetRouter.Groups.table_Table_why_not_for_host
import FictionetRouter.Groups.table_Table_why_not_out
import FictionetRouter.Groups.table_Found
import RouterProofs.Effect.Table.Answerer

/-! # Effect of `Table::why_not_for_host` and `Table::settle`

This is the only file that unfolds `table.Table.why_not_for_host` and
`table.Table.settle`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::why_not_for_host` always returns an optional `Fate` whenever
`header.is_echo_request` and `Table::answerer` are total. -/
theorem why_not_for_host_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen)
    (hEcho : ∃ b : Bool, header.is_echo_request seen = ok b)
    (hAns : ∃ o : Option fictionet_core.addresses.Address,
      table.Table.answerer portRoom routeRoom t from_ seen = ok o) :
    ∃ out : Option table.Fate,
      table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen = ok out := by
  unfold table.Table.why_not_for_host
  cases is_made with
  | true =>
    cases t.has_net <;> exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, hb⟩ := hEcho
    rw [hb, bind_ok]
    cases b with
    | false => cases t.has_net <;> exact ⟨_, rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨o, ho⟩ := hAns
      rw [ho, bind_ok]
      cases o with
      | some me => exact ⟨some (.Answer me), rfl⟩
      | none => cases t.has_net <;> exact ⟨_, rfl⟩

/-- `Table::settle` always returns a `Fate` whenever `why_not_for_host` and
`why_not_out` are total. -/
theorem settle_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen) (found : table.Found) (hop : rules.Hop)
    (hHost : ∃ o : Option table.Fate,
      table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen = ok o)
    (hOut : ∀ arr port addr, ∃ o : Option table.Fate,
      table.Table.why_not_out portRoom routeRoom t arr seen port addr = ok o) :
    ∃ fate : table.Fate,
      table.Table.settle portRoom routeRoom t from_ is_made seen found hop = ok fate := by
  unfold table.Table.settle
  cases hop with
  | Host =>
    obtain ⟨why, hwhy⟩ := hHost
    rw [hwhy, bind_ok]
    cases why <;> exact ⟨_, rfl⟩
  | Port port address =>
    cases from_ with
    | Host =>
      obtain ⟨why, hwhy⟩ := hOut none port address
      dsimp only
      rw [hwhy, bind_ok]
      cases why <;> exact ⟨_, rfl⟩
    | Port arrival =>
      cases is_made with
      | true =>
        dsimp only
        simp only [↓reduceIte]
        obtain ⟨why, hwhy⟩ := hOut none port address
        rw [hwhy, bind_ok]
        cases why <;> exact ⟨_, rfl⟩
      | false =>
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨why, hwhy⟩ := hOut (some arrival) port address
        rw [hwhy, bind_ok]
        cases why <;> exact ⟨_, rfl⟩

end RouterProofs.Table
