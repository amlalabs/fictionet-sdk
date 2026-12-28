import FictionetRouter.Groups.table_Table_busiest_loop
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Effect.Table.Waiting

/-! # Effect of `Table::busiest`

This is the only file that unfolds `table.Table.busiest_loop` and
`table.Table.busiest`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::busiest_loop` terminates for any port slice whenever
`interface.waiting` is total. -/
theorem busiest_loop_ok {D : Type} (busiest : rules.Origin) (most : Usize)
    (ports : Slice (interface.Port D)) (port : Usize)
    (hWait : ∀ p : Usize, ∃ n : Usize, interface.waiting ports p = ok n) :
    ∃ out : rules.Origin, table.Table.busiest_loop busiest most ports port = ok out := by
  generalize hk : ports.length - port.val = k
  induction k generalizing busiest most port with
  | zero =>
    have hge : ¬ (port < Slice.len ports) := by
      show ¬ (port.val < (Slice.len ports).val)
      rw [Slice.len_val]
      omega
    refine ⟨busiest, ?_⟩
    rw [table.Table.busiest_loop]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : port.val < ports.length := by omega
    have hlt_s : port < Slice.len ports := by
      show port.val < (Slice.len ports).val
      rw [Slice.len_val]
      exact hlt_len
    obtain ⟨w, hw⟩ := hWait port
    obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) (by
      rw [Slice.len_val]; exact hlt_len)
    by_cases hgt : w > most
    · obtain ⟨out, hrec⟩ := ih (rules.Origin.Port port) w port1 (by omega)
      refine ⟨out, ?_⟩
      rw [table.Table.busiest_loop]
      simp only [hlt_s, ↓reduceIte, hw, bind_ok, hgt, uncurry_apply_pair, hport1]
      exact hrec
    · obtain ⟨out, hrec⟩ := ih busiest most port1 (by omega)
      refine ⟨out, ?_⟩
      rw [table.Table.busiest_loop]
      simp only [hlt_s, ↓reduceIte, hw, bind_ok, hgt, uncurry_apply_pair, hport1]
      exact hrec

/-- `Table::busiest` always returns an origin whenever `interface.waiting` is
total. -/
theorem busiest_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hWait : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ n : Usize, interface.waiting s p = ok n) :
    ∃ out : rules.Origin, table.Table.busiest portRoom routeRoom t from_ = ok out := by
  obtain ⟨own, hown⟩ := waiting_spec hPorts routeRoom t from_ hWait
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  by_cases hgt : t.waiting > own
  · obtain ⟨out, hloop⟩ := busiest_loop_ok rules.Origin.Host t.waiting ports 0#usize (hWait ports)
    refine ⟨out, ?_⟩
    unfold table.Table.busiest
    simp only [hown, bind_ok, hgt, ↓reduceIte, uncurry_apply_pair, hall]
    exact hloop
  · obtain ⟨out, hloop⟩ := busiest_loop_ok from_ own ports 0#usize (hWait ports)
    refine ⟨out, ?_⟩
    unfold table.Table.busiest
    simp only [hown, bind_ok, hgt, ↓reduceIte, uncurry_apply_pair, hall]
    exact hloop

end RouterProofs.Table
