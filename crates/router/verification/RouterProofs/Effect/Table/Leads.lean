import FictionetRouter.Groups.table_Table_leads
import FictionetRouter.Groups.table_is_same_hop
import FictionetRouter.Groups.table_leads_to
import FictionetRouter.Groups.table_Stop
import FictionetRouter.Groups.table_Stop_unreached
import FictionetRouter.Groups.table_Way
import RouterProofs.Effect.Table.IsLive
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Kinds.Total

/-! # Effect of `Table::leads` and small `table` helpers

This is the only file that unfolds `table.Table.leads`, `table.is_same_hop`,
`table.leads_to`, `table.Stop.at`, `table.Stop.unreached`, and `table.out_of`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `table::Stop::at` returns a non-strict, unfollowed stop at `address`. -/
theorem stop_at_eq (address : fictionet_core.addresses.Address) :
    table.Stop.at address = ok { address, is_strict := false, is_followed := false } := rfl

/-- `table::Stop::unreached` always returns a `Fate`. -/
theorem stop_unreached_eq (s : table.Stop) :
    table.Stop.unreached s =
      ok (if s.is_followed then .Tell .Unrouted .RouteFailed else .Tell .Unrouted .NoRoute) := by
  unfold table.Stop.unreached
  rcases s with ⟨_, _, fl⟩
  cases fl <;> rfl

/-- `table::out_of` returns `Way.Hop (Hop.Port port address)`. -/
theorem out_of_eq (port : Usize) (address : fictionet_core.addresses.Address) :
    table.out_of port address = ok (.Hop (.Port port address)) := rfl

/-- `table::is_same_hop` always returns a boolean whenever `kinds.same` is total. -/
theorem is_same_hop_ok (a b : rules.Hop)
    (hSame : ∀ x y, ∃ r : Bool, kinds.same x y = ok r) :
    ∃ out : Bool, table.is_same_hop a b = ok out := by
  unfold table.is_same_hop
  cases a with
  | Host =>
    cases b with
    | Host => exact ⟨true, rfl⟩
    | Port _ _ => exact ⟨false, rfl⟩
  | Port a1 x =>
    cases b with
    | Host => exact ⟨false, rfl⟩
    | Port b1 y =>
      obtain ⟨eq, heq⟩ := hSame x y
      exact ⟨(a1 = b1) && eq, by dsimp only; rw [heq, bind_ok]⟩

/-- `table::leads_to` always returns a boolean whenever `kinds.same` is total. -/
theorem leads_to_ok (hop : rules.Hop) (address : fictionet_core.addresses.Address)
    (hSame : ∀ x y, ∃ r : Bool, kinds.same x y = ok r) :
    ∃ out : Bool, table.leads_to hop address = ok out := by
  unfold table.leads_to
  cases hop with
  | Host => exact ⟨true, rfl⟩
  | Port _ next =>
    obtain ⟨eq, heq⟩ := hSame next address
    exact ⟨eq, heq⟩

/-- `Table::leads` always returns a boolean whenever `kinds.same_family` and
`interface.at` are total. -/
theorem leads_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (port : Usize)
    (route : fictionet_net.iface.types.Route) (to_ : fictionet_core.addresses.Address)
    (hFam : ∀ a b, ∃ r : Bool, kinds.same_family a b = ok r)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o) :
    ∃ out : Bool, table.Table.leads portRoom routeRoom t port route to_ = ok out := by
  obtain ⟨b, hb⟩ := Effect.Kinds.cidr_contains_ok route.cidr to_
  unfold table.Table.leads
  rw [hb, bind_ok]
  cases b with
  | false => exact ⟨false, rfl⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨b1, hb1⟩ := hFam route.via_router to_
    rw [hb1, bind_ok]
    cases b1 with
    | false => exact ⟨false, rfl⟩
    | true =>
      simp only [↓reduceIte, is_live_eq, bind_ok]
      cases hexp : route.expires_at with
      | none =>
        simp only [↓reduceIte]
        obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
        obtain ⟨o, ho⟩ := hAt s port
        exact ⟨core.option.Option.is_some o, by rw [hport, ho, bind_ok]⟩
      | some end_ =>
        by_cases hle : t.now.micros ≤ end_.micros
        · simp only [hle, decide_true, ↓reduceIte]
          obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
          obtain ⟨o, ho⟩ := hAt s port
          exact ⟨core.option.Option.is_some o, by rw [hport, ho, bind_ok]⟩
        · exact ⟨false, by simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]⟩

end RouterProofs.Table
