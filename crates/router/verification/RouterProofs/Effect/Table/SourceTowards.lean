import FictionetRouter.Groups.table_Table_source_towards_loop0
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room

/-! # Effect of `Table::source_towards`

This is the only file that unfolds `table.Table.source_towards_loop0`,
`table.Table.source_towards_loop1`, and `table.Table.source_towards`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::source_towards_loop0` terminates whenever `interface.source_for` is
total. -/
theorem source_towards_loop0_ok {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (port : Usize)
    (hSrc : ∀ p : Usize, ∃ o : Option fictionet_core.addresses.Address,
      interface.source_for ports p to_ = ok o) :
    ∃ out : Option fictionet_core.addresses.Address,
      table.Table.source_towards_loop0 to_ ports port = ok out := by
  generalize hk : ports.length - port.val = k
  induction k generalizing port with
  | zero =>
    have hge : ¬ (port < Slice.len ports) := by
      show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; omega
    refine ⟨none, ?_⟩
    rw [table.Table.source_towards_loop0]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : port.val < ports.length := by omega
    have hlt_s : port < Slice.len ports := by
      show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨src, hsrc⟩ := hSrc port
    rw [table.Table.source_towards_loop0]
    simp only [hlt_s, ↓reduceIte, hsrc, bind_ok]
    by_cases hs : core.option.Option.is_some src
    · exact ⟨src, by simp only [hs, ↓reduceIte]⟩
    · obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) (by
        rw [Slice.len_val]; exact hlt_len)
      obtain ⟨out, hrec⟩ := ih port1 (by omega)
      exact ⟨out, by simp only [hs, hport1, bind_ok]; exact hrec⟩

/-- `Table::source_towards_loop1` terminates whenever `interface.source_for` is
total. -/
theorem source_towards_loop1_ok {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (port : Usize)
    (hSrc : ∀ p : Usize, ∃ o : Option fictionet_core.addresses.Address,
      interface.source_for ports p to_ = ok o) :
    ∃ out : Option fictionet_core.addresses.Address,
      table.Table.source_towards_loop1 to_ ports port = ok out := by
  generalize hk : ports.length - port.val = k
  induction k generalizing port with
  | zero =>
    have hge : ¬ (port < Slice.len ports) := by
      show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; omega
    refine ⟨none, ?_⟩
    rw [table.Table.source_towards_loop1]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : port.val < ports.length := by omega
    have hlt_s : port < Slice.len ports := by
      show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨src, hsrc⟩ := hSrc port
    rw [table.Table.source_towards_loop1]
    simp only [hlt_s, ↓reduceIte, hsrc, bind_ok]
    by_cases hs : core.option.Option.is_some src
    · exact ⟨src, by simp only [hs, ↓reduceIte]⟩
    · obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) (by
        rw [Slice.len_val]; exact hlt_len)
      obtain ⟨out, hrec⟩ := ih port1 (by omega)
      exact ⟨out, by simp only [hs, hport1, bind_ok]; exact hrec⟩

/-- `Table::source_towards` always returns an optional source address whenever
`interface.source_for` is total. -/
theorem source_towards_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (hop : rules.Hop)
    (to_ : fictionet_core.addresses.Address)
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option fictionet_core.addresses.Address, interface.source_for s p to_ = ok o) :
    ∃ out : Option fictionet_core.addresses.Address,
      table.Table.source_towards portRoom routeRoom t hop to_ = ok out := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold table.Table.source_towards
  rw [hall, bind_ok]
  cases hop with
  | Host =>
    exact source_towards_loop0_ok to_ ports 0#usize (hSrc ports)
  | Port port _ =>
    obtain ⟨src, hsrc⟩ := hSrc ports port
    dsimp only
    rw [hsrc, bind_ok]
    by_cases hs : core.option.Option.is_some src
    · exact ⟨src, by simp only [hs, ↓reduceIte]⟩
    · simp only [hs]
      exact source_towards_loop1_ok to_ ports 0#usize (hSrc ports)

end RouterProofs.Table
