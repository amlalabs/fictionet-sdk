import FictionetRouter.Groups.table_Table_route_for_loop
import CoreProofs.Lemmas.Loop.For
import CidrFacts
import RouterProofs.Inv.Room

/-! # Effect of `Table::route_for`

This is the only file that unfolds `table.Table.route_for_loop` and
`table.Table.route_for`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::route_for_loop` terminates with an index `found' ≤ routes.length`,
staying either equal to `routes.length` (none found) or strictly below
`routes.length`. -/
theorem route_for_loop_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (found : Usize) (longest : U8) (at_ : Usize)
    (hFound : found.val ≤ routes.length)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads portRoom routeRoom t port route to_ = ok b) :
    ∃ found' : Usize,
      table.Table.route_for_loop portRoom routeRoom t.ports t.routes t.now t.expiry
        t.has_net t.waiting t.limit t.identification to_ routes found longest at_ = ok found' ∧
      found'.val ≤ routes.length := by
  generalize hk : routes.length - at_.val = k
  induction k generalizing found longest at_ with
  | zero =>
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val)
      rw [Slice.len_val]
      omega
    refine ⟨found, ?_, hFound⟩
    rw [table.Table.route_for_loop]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : at_.val < routes.length := by omega
    have hlt_s : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val
      rw [Slice.len_val]
      exact hlt_len
    obtain ⟨⟨port, route⟩, hidx, _⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt_len)
    obtain ⟨b1, hb1⟩ := hLeads port route
    obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by
      rw [Slice.len_val]; exact hlt_len)
    have hleads_eq : table.Table.leads portRoom routeRoom
        { ports := t.ports, routes := t.routes, now := t.now, expiry := t.expiry,
          has_net := t.has_net, waiting := t.waiting, limit := t.limit,
          identification := t.identification } port route to_ = ok b1 := hb1
    by_cases hc : ((found = Slice.len routes) || (route.cidr.length > longest)) && b1
    · obtain ⟨found', hrec, hFound'⟩ := ih at_ route.cidr.length at1 (by omega) (by omega)
      refine ⟨found', ?_, hFound'⟩
      rw [table.Table.route_for_loop]
      simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hleads_eq, hc, hat1]
      exact hrec
    · obtain ⟨found', hrec, hFound'⟩ := ih found longest at1 hFound (by omega)
      refine ⟨found', ?_, hFound'⟩
      rw [table.Table.route_for_loop]
      simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hleads_eq, hc, Bool.false_eq_true, hat1]
      exact hrec

/-- `Table::route_for` always returns a route option whenever `Table::leads` is
total. -/
theorem route_for_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads portRoom routeRoom t port route to_ = ok b) :
    ∃ out : Option (Usize × fictionet_net.iface.types.Route),
      table.Table.route_for portRoom routeRoom t to_ = ok out := by
  obtain ⟨routes, hall, _, hlen, _⟩ := Room.all_spec hRoutes t.routes
  have hfound0 : (Slice.len routes).val ≤ routes.length := by rw [Slice.len_val]
  obtain ⟨found1, hloop, hle⟩ :=
    route_for_loop_ok portRoom routeRoom t to_ routes (Slice.len routes) 0#u8 0#usize hfound0 hLeads
  unfold table.Table.route_for
  simp only [hall, bind_ok, hloop]
  by_cases heq : found1 = Slice.len routes
  · exact ⟨none, by simp only [heq, ↓reduceIte]⟩
  · have hlt : found1.val < routes.length := by
      have hne : found1.val ≠ (Slice.len routes).val :=
        fun h => heq (UScalar.eq_of_val_eq h)
      rw [Slice.len_val] at hne
      omega
    obtain ⟨p, hidx, _⟩ := Library.ok_of_spec (Slice.index_usize_spec routes found1 hlt)
    exact ⟨some p, by simp only [heq, ↓reduceIte, hidx, bind_ok]⟩

end RouterProofs.Table
