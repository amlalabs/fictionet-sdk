import FictionetRouter.Groups.table_Table_impl_waiting
import FictionetRouter.Groups.table_Table_set_waiting
import FictionetRouter.Groups.table_Table_one_waits
import FictionetRouter.Groups.table_Table_one_goes
import RouterProofs.Effect.Table.Port

/-! # Effect of `Table::waiting`, `Table::set_waiting`, `Table::one_waits`, and `Table::one_goes`

This is the only file that unfolds `table.Table.impl.waiting`,
`table.Table.set_waiting`, `table.Table.one_waits`, and `table.Table.one_goes`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::waiting` returns `self.waiting` for `Host` and delegates to
`interface.waiting` for `Port`. -/
theorem waiting_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hWait : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ n : Usize, interface.waiting s p = ok n) :
    ∃ n : Usize, table.Table.impl.waiting portRoom routeRoom t from_ = ok n := by
  unfold table.Table.impl.waiting
  cases from_ with
  | Host => exact ⟨t.waiting, rfl⟩
  | Port port =>
    obtain ⟨s, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
    obtain ⟨n, hn⟩ := hWait s port
    exact ⟨n, by dsimp only; rw [hall, bind_ok, hn]⟩

/-- `Table::set_waiting` updates `waiting` for `from_` without changing
`ports.length`, `routes`, `now`, `expiry`, `has_net`, `limit`, or
`identification`. -/
theorem set_waiting_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (count : Usize)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length) :
    ∃ t' : table.Table Ports Routes,
      table.Table.set_waiting portRoom routeRoom t from_ count = ok t' ∧
      (portsIn t'.ports).length = (portsIn t.ports).length ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.limit = t.limit ∧
      t'.identification = t.identification := by
  unfold table.Table.set_waiting
  cases from_ with
  | Host =>
    exact ⟨{ t with waiting := count }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, hpm, hback⟩ :=
      port_mut_spec hPorts routeRoom t port (fun s' => hAt s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      exact ⟨{ t with ports := all_back (at_back none) }, rfl, (hback none).2,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some used =>
      exact ⟨{ t with ports := all_back (at_back (some { used with waiting := count })) }, rfl,
        (hback _).2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Table::one_waits` succeeds and preserves all non-waiting table metadata and
`ports.length`. -/
theorem one_waits_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hWait : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ n : Usize, interface.waiting s p = ok n)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length) :
    ∃ t' : table.Table Ports Routes,
      table.Table.one_waits portRoom routeRoom t from_ = ok t' ∧
      (portsIn t'.ports).length = (portsIn t.ports).length ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.limit = t.limit ∧
      t'.identification = t.identification := by
  obtain ⟨n, hn⟩ := waiting_spec hPorts routeRoom t from_ hWait
  obtain ⟨t', hset, hrest⟩ :=
    set_waiting_spec hPorts routeRoom t from_ (core.num.Usize.saturating_add n 1#usize) hAt
  refine ⟨t', ?_, hrest⟩
  unfold table.Table.one_waits
  rw [hn, bind_ok, lift, bind_ok, hset]

/-- `Table::one_goes` succeeds and preserves all non-waiting table metadata and
`ports.length`. -/
theorem one_goes_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hWait : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ n : Usize, interface.waiting s p = ok n)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length) :
    ∃ t' : table.Table Ports Routes,
      table.Table.one_goes portRoom routeRoom t from_ = ok t' ∧
      (portsIn t'.ports).length = (portsIn t.ports).length ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.limit = t.limit ∧
      t'.identification = t.identification := by
  obtain ⟨n, hn⟩ := waiting_spec hPorts routeRoom t from_ hWait
  obtain ⟨t', hset, hrest⟩ :=
    set_waiting_spec hPorts routeRoom t from_ (core.num.Usize.saturating_sub n 1#usize) hAt
  refine ⟨t', ?_, hrest⟩
  unfold table.Table.one_goes
  rw [hn, bind_ok, lift, bind_ok, hset]

/-- `Table::set_waiting` with full element-wise port frame: updates only
`waiting` and preserves `device`, `link`, `device_mtu`, `own`, `wake`,
`has_more` on every port. -/
theorem set_waiting_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (count : Usize)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧ AtMutFrame s p o at_back) :
    ∃ t' : table.Table Ports Routes,
      table.Table.set_waiting portRoom routeRoom t from_ count = ok t' ∧
      PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.limit = t.limit ∧
      t'.identification = t.identification := by
  unfold table.Table.set_waiting
  cases from_ with
  | Host =>
    exact ⟨{ t with waiting := count }, rfl, portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
      port_mut_frame hPorts routeRoom t port (fun s' => hAt s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact ⟨{ t with ports := all_back (at_back none) }, rfl,
        portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl),
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some used =>
      obtain ⟨_, hlen, hne, heq⟩ := hback (some { used with waiting := count })
      exact ⟨{ t with ports := all_back (at_back (some { used with waiting := count })) }, rfl,
        portsOnlyMeta_of_write ho hlen hne heq
          (Or.inr ⟨used, { used with waiting := count }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
        rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Table::one_waits` with full element-wise port frame. -/
theorem one_waits_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hWait : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ n : Usize, interface.waiting s p = ok n)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧ AtMutFrame s p o at_back) :
    ∃ t' : table.Table Ports Routes,
      table.Table.one_waits portRoom routeRoom t from_ = ok t' ∧
      PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.limit = t.limit ∧
      t'.identification = t.identification := by
  obtain ⟨n, hn⟩ := waiting_spec hPorts routeRoom t from_ hWait
  obtain ⟨t', hset, hrest⟩ :=
    set_waiting_frame hPorts routeRoom t from_ (core.num.Usize.saturating_add n 1#usize) hAt
  refine ⟨t', ?_, hrest⟩
  unfold table.Table.one_waits
  rw [hn, bind_ok, lift, bind_ok, hset]

/-- `Table::one_goes` with full element-wise port frame. -/
theorem one_goes_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hWait : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ n : Usize, interface.waiting s p = ok n)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧ AtMutFrame s p o at_back) :
    ∃ t' : table.Table Ports Routes,
      table.Table.one_goes portRoom routeRoom t from_ = ok t' ∧
      PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.limit = t.limit ∧
      t'.identification = t.identification := by
  obtain ⟨n, hn⟩ := waiting_spec hPorts routeRoom t from_ hWait
  obtain ⟨t', hset, hrest⟩ :=
    set_waiting_frame hPorts routeRoom t from_ (core.num.Usize.saturating_sub n 1#usize) hAt
  refine ⟨t', ?_, hrest⟩
  unfold table.Table.one_goes
  rw [hn, bind_ok, lift, bind_ok, hset]

end RouterProofs.Table
