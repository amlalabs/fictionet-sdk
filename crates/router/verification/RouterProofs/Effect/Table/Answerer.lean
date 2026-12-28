import FictionetRouter.Groups.table_Table_answerer
import FictionetRouter.Groups.table_Table_redirect_source
import FictionetRouter.Groups.table_Table_teller
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.SourceTowards

/-! # Effect of `Table::answerer`, `Table::redirect_source`, and `Table::teller`

This is the only file that unfolds `table.Table.answerer`,
`table.Table.redirect_source`, and `table.Table.teller`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::answerer` always returns an optional address whenever its
`interface` and `kinds` helpers are total. -/
theorem answerer_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hUni : ∀ (s : Slice (interface.Port D)) a, ∃ b : Bool, interface.has_unicast s a = ok b)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, ∃ b : Bool, interface.owns s from_ a = ok b)
    (hGrpR : ∀ a, ∃ b : Bool, kinds.is_group_of_routers a = ok b)
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option fictionet_core.addresses.Address, interface.source_for s p seen.source = ok o) :
    ∃ out : Option fictionet_core.addresses.Address,
      table.Table.answerer portRoom routeRoom t from_ seen = ok out := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  obtain ⟨b, hb⟩ := hUni ports seen.destination
  unfold table.Table.answerer
  rw [hall, bind_ok, hb, bind_ok]
  cases b with
  | true => exact ⟨some seen.destination, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b1, hb1⟩ := hOwns ports seen.destination
    rw [hb1, bind_ok]
    cases b1 with
    | true =>
      simp only [↓reduceIte]
      cases from_ with
      | Host => exact source_towards_ok hPorts routeRoom t .Host seen.source hSrc
      | Port port => exact hSrc ports port
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b2, hb2⟩ := hGrpR seen.destination
      rw [hb2, bind_ok]
      cases b2 with
      | false => exact ⟨none, rfl⟩
      | true =>
        simp only [↓reduceIte]
        cases from_ with
        | Host => exact source_towards_ok hPorts routeRoom t .Host seen.source hSrc
        | Port port => exact hSrc ports port

/-- `Table::redirect_source` always returns an optional address whenever
`interface.at` and `interface.Used.link_local` are total. -/
theorem redirect_source_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o)
    (hLL : ∀ u : interface.Used D,
      ∃ o : Option fictionet_core.addresses.Address, interface.Used.link_local u = ok o) :
    ∃ out : Option fictionet_core.addresses.Address,
      table.Table.redirect_source portRoom routeRoom t from_ = ok out := by
  unfold table.Table.redirect_source
  cases from_ with
  | Host => exact ⟨none, rfl⟩
  | Port port =>
    obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
    obtain ⟨o, ho⟩ := hAt s port
    dsimp only
    rw [hport, ho, bind_ok]
    cases o with
    | none => exact ⟨none, rfl⟩
    | some used => exact hLL used

/-- `Table::teller` always returns an optional address whenever
`interface.source_for`, `interface.at`, and `interface.Used.link_local` are
total. -/
theorem teller_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (hop : rules.Hop)
    (to_ : fictionet_core.addresses.Address) (report : message.Report)
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option fictionet_core.addresses.Address, interface.source_for s p to_ = ok o)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o)
    (hLL : ∀ u : interface.Used D,
      ∃ o : Option fictionet_core.addresses.Address, interface.Used.link_local u = ok o) :
    ∃ out : Option fictionet_core.addresses.Address,
      table.Table.teller portRoom routeRoom t from_ hop to_ report = ok out := by
  unfold table.Table.teller
  cases report with
  | Redirect n =>
    rcases n with ⟨addr, _⟩
    cases addr with
    | V4 _ => exact source_towards_ok hPorts routeRoom t hop to_ hSrc
    | V6 _ => exact redirect_source_ok hPorts routeRoom t from_ hAt hLL
  | _ => exact source_towards_ok hPorts routeRoom t hop to_ hSrc

end RouterProofs.Table
