import FictionetRouter.Groups.table_Table_way
import FictionetRouter.Groups.table_Table_still_finds
import RouterProofs.Effect.Table.Leads
import RouterProofs.Effect.Table.RouteFor
import RouterProofs.Effect.Table.BroadcastPort
import RouterProofs.Effect.Table.NetworkFor
import CidrFacts

/-! # Effect of `Table::way` and `Table::still_finds`

This is the only file that unfolds `table.Table.way` and
`table.Table.still_finds`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::way` always returns a `Way` whenever its `kinds`, `interface`, and
`Table::leads` callees are total. -/
theorem way_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (to_ : fictionet_core.addresses.Address)
    (hLL : ∀ a, ∃ b : Bool, kinds.is_link_local a = ok b)
    (hV4 : ∀ a, ∃ b : Bool, kinds.is_v4 a = ok b)
    (hGrp : ∀ a, ∃ b : Bool, kinds.is_group a = ok b)
    (hGrpL : ∀ a, ∃ b : Bool, kinds.is_group_of_link a = ok b)
    (hUni : ∀ a, ∃ b : Bool, kinds.is_unicast a = ok b)
    (hOwns : ∀ (s : Slice (interface.Port D)) f a, ∃ b : Bool, interface.owns s f a = ok b)
    (hLeads : ∀ p r, ∃ b : Bool, table.Table.leads portRoom routeRoom t p r to_ = ok b)
    (hBcast : ∀ (s : Slice (interface.Port D)) p, ∃ b : Bool, interface.broadcasts s p to_ = ok b)
    (hNet : ∀ (s : Slice (interface.Port D)) p, ∃ o : Option U8, interface.network_of s p to_ = ok o) :
    ∃ out : table.Way, table.Table.way portRoom routeRoom t from_ is_made to_ = ok out := by
  obtain ⟨bLL, hbLL⟩ := hLL to_
  unfold table.Table.way
  rw [hbLL, bind_ok]
  cases bLL with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨s, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
    obtain ⟨b1, hb1⟩ := hOwns s from_ to_
    rw [hall, bind_ok, hb1, bind_ok]
    cases b1 with
    | true => exact ⟨.Hop .Host, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases from_ with
      | Host => exact ⟨.Never, rfl⟩
      | Port port =>
        obtain ⟨b2, hb2⟩ := hV4 to_
        dsimp only
        rw [hb2, bind_ok]
        by_cases hc : is_made || (¬ b2)
        · simp only [hc, ↓reduceIte]
          exact ⟨_, out_of_eq port to_⟩
        · exact ⟨.Never, by rw [ite_eq_right hc]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbind : ∀ {α β : Type} (m : Result α) (f : α → Result β),
        (∃ a, m = ok a) → (∀ a, ∃ b, f a = ok b) → ∃ b, Std.bind m f = ok b := by
      intro _ _ m f ⟨a, ha⟩ hf
      rw [ha, bind_ok]
      exact hf a
    apply hbind
    · cases from_ <;> cases is_made <;> exact ⟨_, rfl⟩
    · intro here
      obtain ⟨bGrp, hbGrp⟩ := hGrp to_
      rw [hbGrp, bind_ok]
      cases bGrp with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨ro, hro⟩ := route_for_ok portRoom hRoutes t to_ hLeads
        rw [hro, bind_ok]
        cases ro with
        | none => exact ⟨here, rfl⟩
        | some p =>
          rcases p with ⟨port, route⟩
          obtain ⟨b2, hb2⟩ := hGrpL to_
          obtain ⟨b3, hb3⟩ := hGrp route.cidr.address
          simp only [uncurry_apply_pair, hb2, bind_ok, CidrFacts.address_eq, hb3]
          by_cases hc : (¬ b2) && b3
          · simp only [hc, ↓reduceIte]
            exact ⟨_, out_of_eq port to_⟩
          · exact ⟨here, by rw [ite_eq_right hc]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨bUni, hbUni⟩ := hUni to_
        rw [hbUni, bind_ok]
        cases bUni with
        | false => exact ⟨.Never, rfl⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨s, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
          obtain ⟨b3, hb3⟩ := hOwns s from_ to_
          rw [hall, bind_ok, hb3, bind_ok]
          cases b3 with
          | true => exact ⟨.Hop .Host, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨route, hroute⟩ := route_for_ok portRoom hRoutes t to_ hLeads
            obtain ⟨bo, hbo⟩ := broadcast_port_ok hPorts routeRoom t to_ hBcast
            rw [hroute, bind_ok, hbo, bind_ok]
            cases bo with
            | none =>
              obtain ⟨no, hno⟩ := network_for_ok hPorts routeRoom t to_ hNet
              rw [hno, bind_ok]
              cases no with
              | none =>
                cases route with
                | none => exact ⟨.NoRoute, rfl⟩
                | some p =>
                  rcases p with ⟨port, route1⟩
                  obtain ⟨b4, hb4⟩ := hOwns s (.Port port) route1.via_router
                  simp only [uncurry_apply_pair, hb4, bind_ok]
                  cases b4 with
                  | true => exact ⟨.Hop .Host, rfl⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨_, out_of_eq port route1.via_router⟩
              | some p =>
                rcases p with ⟨nport, nlen⟩
                cases route with
                | none =>
                  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, out_of_eq nport to_⟩
                | some p1 =>
                  rcases p1 with ⟨rport, rroute⟩
                  simp only [uncurry_apply_pair, CidrFacts.length_eq, bind_ok]
                  by_cases hgt : rroute.cidr.length > nlen
                  · rw [ite_eq_left hgt]
                    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                    obtain ⟨b5, hb5⟩ := hOwns s (.Port rport) rroute.via_router
                    simp only [hb5, bind_ok]
                    cases b5 with
                    | true => exact ⟨.Hop .Host, rfl⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ⟨_, out_of_eq rport rroute.via_router⟩
                  · rw [ite_eq_right hgt]
                    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨_, out_of_eq nport to_⟩
            | some network =>
              cases route with
              | none =>
                cases from_ with
                | Host => exact ⟨.Never, rfl⟩
                | Port port =>
                  dsimp only
                  by_cases heq : port = network
                  · exact ⟨here, by rw [ite_eq_left heq]⟩
                  · exact ⟨.Never, by rw [ite_eq_right heq]⟩
              | some p =>
                rcases p with ⟨rport, rroute⟩
                simp only [uncurry_apply_pair, CidrFacts.length_eq, bind_ok]
                by_cases h32 : rroute.cidr.length = 32#u8
                · rw [ite_eq_left h32]
                  exact ⟨_, out_of_eq rport to_⟩
                · rw [ite_eq_right h32]
                  cases from_ with
                  | Host => exact ⟨.Never, rfl⟩
                  | Port port1 =>
                    dsimp only
                    by_cases heq : port1 = network
                    · exact ⟨here, by rw [ite_eq_left heq]⟩
                    · exact ⟨.Never, by rw [ite_eq_right heq]⟩

/-- `Table::still_finds` always returns a boolean whenever `Table::way` and
`kinds.same` are total. -/
theorem still_finds_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (held : memory.Held)
    (hWay : ∃ w : table.Way,
      table.Table.way portRoom routeRoom t from_ held.is_made held.stop = ok w)
    (hSame : ∀ x y, ∃ r : Bool, kinds.same x y = ok r) :
    ∃ out : Bool, table.Table.still_finds portRoom routeRoom t from_ held = ok out := by
  obtain ⟨w, hw⟩ := hWay
  unfold table.Table.still_finds
  rw [hw, bind_ok]
  cases w with
  | Hop hop => exact is_same_hop_ok hop held.found hSame
  | NoRoute => exact ⟨false, rfl⟩
  | Never => exact ⟨false, rfl⟩

end RouterProofs.Table
