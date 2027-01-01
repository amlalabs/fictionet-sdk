import FictionetRouter.Groups.table_Table_default_port
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.RouteFor

/-! # Effect of `Table::default_port`

This is the only file that unfolds `table.Table.default_port`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::default_port` always returns an optional port whenever `Table::leads`
and `interface.at` are total. -/
theorem default_port_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route)
      (to_ : fictionet_core.addresses.Address),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o) :
    ∃ out : Option (interface.Used D),
      table.Table.default_port portRoom routeRoom t = ok out := by
  have hv4 : ∃ a4, fictionet_core.addresses.Address.v4 0#u32 = ok a4 := by
    unfold fictionet_core.addresses.Address.v4
    exact ⟨_, by simp only [lift, bind_ok]; rfl⟩
  have hv6 : ∃ a6, fictionet_core.addresses.Address.v6 0#u128 = ok a6 := by
    unfold fictionet_core.addresses.Address.v6
    exact ⟨_, by simp only [lift, bind_ok]; rfl⟩
  obtain ⟨a4, ha4⟩ := hv4
  obtain ⟨o4, ho4⟩ := route_for_ok portRoom hRoutes t a4 (fun p r => hLeads p r a4)
  unfold table.Table.default_port
  rw [ha4, bind_ok, ho4, bind_ok]
  cases o4 with
  | none =>
    obtain ⟨a6, ha6⟩ := hv6
    obtain ⟨o6, ho6⟩ := route_for_ok portRoom hRoutes t a6 (fun p r => hLeads p r a6)
    dsimp only
    rw [ha6, bind_ok, ho6, bind_ok]
    cases o6 with
    | none => exact ⟨none, rfl⟩
    | some p =>
      rcases p with ⟨port, _⟩
      obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
      obtain ⟨u, hu⟩ := hAt s port
      exact ⟨u, by simp only [uncurry_apply_pair, hport, hu]⟩
  | some p =>
    rcases p with ⟨port, _⟩
    obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
    obtain ⟨u, hu⟩ := hAt s port
    exact ⟨u, by simp only [bind_ok, uncurry_apply_pair, hport, hu]⟩

end RouterProofs.Table
