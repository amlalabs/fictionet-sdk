import FictionetRouter.Groups.table_Table_broadcast_port_loop
import FictionetRouter.Groups.table_Table_is_for_many
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room

/-! # Effect of `Table::broadcast_port` and `Table::is_for_many`

This is the only file that unfolds `table.Table.broadcast_port_loop`,
`table.Table.broadcast_port`, and `table.Table.is_for_many`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::broadcast_port_loop` terminates for any port slice whenever
`interface.broadcasts` is total. -/
theorem broadcast_port_loop_ok {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (port : Usize)
    (hBcast : ∀ p : Usize, ∃ b : Bool, interface.broadcasts ports p to_ = ok b) :
    ∃ out : Option Usize, table.Table.broadcast_port_loop to_ ports port = ok out := by
  generalize hk : ports.length - port.val = k
  induction k generalizing port with
  | zero =>
    have hge : ¬ (port < Slice.len ports) := by
      show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; omega
    refine ⟨none, ?_⟩
    rw [table.Table.broadcast_port_loop]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : port.val < ports.length := by omega
    have hlt_s : port < Slice.len ports := by
      show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨b, hb⟩ := hBcast port
    rw [table.Table.broadcast_port_loop]
    simp only [hlt_s, ↓reduceIte, hb, bind_ok]
    cases b with
    | true =>
      exact ⟨some port, rfl⟩
    | false =>
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) (by
        rw [Slice.len_val]; exact hlt_len)
      obtain ⟨out, hrec⟩ := ih port1 (by omega)
      exact ⟨out, by rw [hport1, bind_ok]; exact hrec⟩

/-- `Table::broadcast_port` always returns an optional port whenever
`interface.broadcasts` is total. -/
theorem broadcast_port_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ b : Bool, interface.broadcasts s p to_ = ok b) :
    ∃ out : Option Usize, table.Table.broadcast_port portRoom routeRoom t to_ = ok out := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  obtain ⟨out, hloop⟩ := broadcast_port_loop_ok to_ ports 0#usize (hBcast ports)
  refine ⟨out, ?_⟩
  unfold table.Table.broadcast_port
  rw [hall, bind_ok, hloop]

/-- `Table::is_for_many` always returns a boolean whenever `kinds.is_group` and
`interface.broadcasts` are total. -/
theorem is_for_many_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (seen : header.Seen)
    (hGroup : ∃ b : Bool, kinds.is_group seen.destination = ok b)
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ b : Bool, interface.broadcasts s p seen.destination = ok b) :
    ∃ out : Bool, table.Table.is_for_many portRoom routeRoom t seen = ok out := by
  obtain ⟨b, hb⟩ := hGroup
  unfold table.Table.is_for_many
  rw [hb, bind_ok]
  cases b with
  | true => exact ⟨true, rfl⟩
  | false =>
    obtain ⟨o, ho⟩ := broadcast_port_ok hPorts routeRoom t seen.destination hBcast
    exact ⟨core.option.Option.is_some o, by simp only [Bool.false_eq_true, ↓reduceIte, ho, bind_ok]⟩

end RouterProofs.Table
