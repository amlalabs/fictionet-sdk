import FictionetRouter.Groups.table_Table_mtu_by
import FictionetRouter.Groups.table_Table_may_tell
import FictionetRouter.Groups.table_Table_may_be_told
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.BroadcastPort

/-! # Effect of `Table::mtu_by`, `Table::may_tell`, and `Table::may_be_told`

This is the only file that unfolds `table.Table.mtu_by`, `table.Table.may_tell`,
and `table.Table.may_be_told`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::mtu_by` always succeeds whenever `interface.at` and
`interface.Used.mtu` are total. -/
theorem mtu_by_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (hop : rules.Hop) (most : Usize)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o)
    (hMtu : ∀ (u : interface.Used D) (a : fictionet_core.addresses.Address),
      ∃ m : U32, interface.Used.mtu u a = ok m) :
    ∃ out : Usize, table.Table.mtu_by portRoom routeRoom t hop most = ok out := by
  unfold table.Table.mtu_by
  cases hop with
  | Host => exact ⟨most, rfl⟩
  | Port port addr =>
    obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
    obtain ⟨o, ho⟩ := hAt s port
    dsimp only
    rw [hport, ho, bind_ok]
    cases o with
    | none => exact ⟨most, rfl⟩
    | some used =>
      obtain ⟨m, hm⟩ := hMtu used addr
      exact ⟨core.cmp.impls.OrdUsize.min most (UScalar.cast .Usize m), by
        dsimp only; rw [hm, bind_ok, lift, bind_ok]⟩

/-- `Table::may_tell` always succeeds and preserves `ports.length`, `routes`,
`now`, `expiry`, `has_net`, `waiting`, and `identification` whenever
`Limit.take` and `interface.at_mut` succeed. -/
theorem may_tell_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length)
    (hLim : ∀ (lim : fictionet_layer_ip.icmp.Limit) (ms : U64),
      ∃ b lim', fictionet_layer_ip.icmp.Limit.take lim ms = ok (b, lim')) :
    ∃ (b : Bool) (t' : table.Table Ports Routes),
      table.Table.may_tell portRoom routeRoom t from_ = ok (b, t') ∧
      (portsIn t'.ports).length = (portsIn t.ports).length ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
      t'.identification = t.identification := by
  obtain ⟨ms, hms, _⟩ := now_ms_spec portRoom routeRoom t
  unfold table.Table.may_tell
  rw [hms, bind_ok]
  cases from_ with
  | Host =>
    obtain ⟨b, l', hl⟩ := hLim t.limit ms
    exact ⟨b, { t with limit := l' }, by simp only [hl, bind_ok, uncurry_apply_pair],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, hpm, hback⟩ :=
      port_mut_spec hPorts routeRoom t port (fun s' => hAt s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      exact ⟨false, { t with ports := all_back (at_back none) }, rfl, (hback none).2,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some used =>
      obtain ⟨b, l', hl⟩ := hLim used.limit ms
      exact ⟨b, { t with ports := all_back (at_back (some { used with limit := l' })) },
        by simp only [hl, bind_ok, uncurry_apply_pair], (hback _).2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Table::may_be_told` always returns a boolean whenever `header.may_be_told`
and `interface.broadcasts` are total. -/
theorem may_be_told_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (seen : header.Seen)
    (hHdr : ∃ b : Bool, header.may_be_told seen = ok b)
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize)
      (a : fictionet_core.addresses.Address),
      ∃ b : Bool, interface.broadcasts s p a = ok b) :
    ∃ out : Bool, table.Table.may_be_told portRoom routeRoom t seen = ok out := by
  obtain ⟨b, hb⟩ := hHdr
  unfold table.Table.may_be_told
  rw [hb, bind_ok]
  cases b with
  | false => exact ⟨false, rfl⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨o1, ho1⟩ := broadcast_port_ok hPorts routeRoom t seen.source
      (fun s p => hBcast s p seen.source)
    rw [ho1, bind_ok]
    by_cases hn : core.option.Option.is_none o1
    · simp only [hn, ↓reduceIte]
      obtain ⟨o2, ho2⟩ := broadcast_port_ok hPorts routeRoom t seen.destination
        (fun s p => hBcast s p seen.destination)
      exact ⟨core.option.Option.is_none o2, by rw [ho2, bind_ok]⟩
    · exact ⟨false, by rw [ite_eq_right hn]⟩

/-- `Table::may_tell` with full element-wise port frame: updates only `limit`
on port `from_` and preserves `device`, `link`, `device_mtu`, `own`, `wake`,
`has_more` on every port. -/
theorem may_tell_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧ AtMutFrame s p o at_back)
    (hLim : ∀ (lim : fictionet_layer_ip.icmp.Limit) (ms : U64),
      ∃ b lim', fictionet_layer_ip.icmp.Limit.take lim ms = ok (b, lim')) :
    ∃ (b : Bool) (t' : table.Table Ports Routes),
      table.Table.may_tell portRoom routeRoom t from_ = ok (b, t') ∧
      PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
      t'.identification = t.identification := by
  obtain ⟨ms, hms, _⟩ := now_ms_spec portRoom routeRoom t
  unfold table.Table.may_tell
  rw [hms, bind_ok]
  cases from_ with
  | Host =>
    obtain ⟨b, l', hl⟩ := hLim t.limit ms
    exact ⟨b, { t with limit := l' }, by simp only [hl, bind_ok, uncurry_apply_pair],
      portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
      port_mut_frame hPorts routeRoom t port (fun s' => hAt s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact ⟨false, { t with ports := all_back (at_back none) }, rfl,
        portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl),
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some used =>
      obtain ⟨b, l', hl⟩ := hLim used.limit ms
      obtain ⟨_, hlen, hne, heq⟩ := hback (some { used with limit := l' })
      exact ⟨b, { t with ports := all_back (at_back (some { used with limit := l' })) },
        by simp only [hl, bind_ok, uncurry_apply_pair],
        portsOnlyMeta_of_write ho hlen hne heq
          (Or.inr ⟨used, { used with limit := l' }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
        rfl, rfl, rfl, rfl, rfl, rfl⟩

end RouterProofs.Table
