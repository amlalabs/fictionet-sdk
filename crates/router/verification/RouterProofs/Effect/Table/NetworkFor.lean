import FictionetRouter.Groups.table_Table_network_for_loop
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room

/-! # Effect of `Table::network_for`

This is the only file that unfolds `table.Table.network_for_loop` and
`table.Table.network_for`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::network_for_loop` terminates for any port slice whenever
`interface.network_of` is total. -/
theorem network_for_loop_ok {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (found : Usize) (longest : U8) (port : Usize)
    (hNet : ∀ p : Usize, ∃ o : Option U8, interface.network_of ports p to_ = ok o) :
    ∃ out : Usize × U8,
      table.Table.network_for_loop to_ ports found longest port = ok out := by
  generalize hk : ports.length - port.val = k
  induction k generalizing found longest port with
  | zero =>
    have hge : ¬ (port < Slice.len ports) := by
      show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; omega
    refine ⟨(found, longest), ?_⟩
    rw [table.Table.network_for_loop]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : port.val < ports.length := by omega
    have hlt_s : port < Slice.len ports := by
      show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨o, ho⟩ := hNet port
    obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) (by
      rw [Slice.len_val]; exact hlt_len)
    cases o with
    | none =>
      obtain ⟨out, hrec⟩ := ih found longest port1 (by omega)
      refine ⟨out, ?_⟩
      rw [table.Table.network_for_loop]
      simp only [hlt_s, ↓reduceIte, ho, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, hport1]
      exact hrec
    | some length1 =>
      by_cases hc : (found = Slice.len ports) || (length1 > longest)
      · obtain ⟨out, hrec⟩ := ih port length1 port1 (by omega)
        refine ⟨out, ?_⟩
        rw [table.Table.network_for_loop]
        simp only [hlt_s, ↓reduceIte, ho, bind_ok, uncurry_apply_pair, Bool.true_and, hc, hport1]
        exact hrec
      · obtain ⟨out, hrec⟩ := ih found longest port1 (by omega)
        refine ⟨out, ?_⟩
        rw [table.Table.network_for_loop]
        simp only [hlt_s, ↓reduceIte, ho, bind_ok, uncurry_apply_pair, Bool.true_and, hc, Bool.false_eq_true, hport1]
        exact hrec

/-- `Table::network_for` always returns an optional `(port, prefix_len)`
whenever `interface.network_of` is total. -/
theorem network_for_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    (hNet : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option U8, interface.network_of s p to_ = ok o) :
    ∃ out : Option (Usize × U8),
      table.Table.network_for portRoom routeRoom t to_ = ok out := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  obtain ⟨⟨found1, longest⟩, hloop⟩ :=
    network_for_loop_ok to_ ports (Slice.len ports) 0#u8 0#usize (hNet ports)
  unfold table.Table.network_for
  simp only [hall, bind_ok, hloop, uncurry_apply_pair]
  by_cases heq : found1 = Slice.len ports
  · exact ⟨none, by simp only [heq, ↓reduceIte]⟩
  · exact ⟨some (found1, longest), by simp only [heq, ↓reduceIte]⟩

end RouterProofs.Table
