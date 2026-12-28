import FictionetRouter.Groups.table_End
import RouterProofs.Effect.Table.AddOne
import RouterProofs.Effect.Table.Port

/-! # Effect of `Table::count`

This is the only file that unfolds `table.Table.count`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::count` always succeeds and preserves `ports.length`, `routes`,
`now`, `expiry`, `has_net`, `waiting`, `limit`, and `identification`. -/
theorem count_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (end_ : table.End)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length) :
    ∃ t' : table.Table Ports Routes,
      table.Table.count portRoom routeRoom t from_ end_ = ok t' ∧
      (portsIn t'.ports).length = (portsIn t.ports).length ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
      t'.limit = t.limit ∧ t'.identification = t.identification := by
  unfold table.Table.count
  cases from_ with
  | Host =>
    exact ⟨t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, hpm, hback⟩ :=
      port_mut_spec hPorts routeRoom t port (fun s' => hAt s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      exact ⟨{ t with ports := all_back (at_back none) }, rfl, (hback none).2,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some used =>
      cases end_ <;>
        (simp only [bind_ok, uncurry_apply_pair]
         obtain ⟨nxt, hadd, _⟩ := add_one_spec _
         rw [hadd, bind_ok]
         exact ⟨_, rfl, (hback _).2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `Table::count` with full element-wise port frame: modifies only `counts`
on port `from_` and preserves `device`, `link`, `device_mtu`, `own`, `wake`,
`has_more` on every port. -/
theorem count_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (end_ : table.End)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧ AtMutFrame s p o at_back) :
    ∃ t' : table.Table Ports Routes,
      table.Table.count portRoom routeRoom t from_ end_ = ok t' ∧
      PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
      t'.limit = t.limit ∧ t'.identification = t.identification := by
  unfold table.Table.count
  cases from_ with
  | Host =>
    exact ⟨t, rfl, portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
      port_mut_frame hPorts routeRoom t port (fun s' => hAt s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact ⟨{ t with ports := all_back (at_back none) }, rfl,
        portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some used =>
      cases end_ <;>
        (simp only [bind_ok, uncurry_apply_pair]
         obtain ⟨nxt, hadd, _⟩ := add_one_spec _
         rw [hadd, bind_ok]
         obtain ⟨_, hlen, hne, heq⟩ := hback (some _)
         exact ⟨_, rfl,
           portsOnlyMeta_of_write ho hlen hne heq (Or.inr ⟨used, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end RouterProofs.Table
