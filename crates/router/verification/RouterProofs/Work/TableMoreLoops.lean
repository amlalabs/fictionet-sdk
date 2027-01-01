import FictionetRouterCounted.table_Table_network_for_loop
import FictionetRouterCounted.table_Table_broadcast_port_loop
import FictionetRouterCounted.table_Table_source_towards_loop0
import FictionetRouterCounted.table_Table_default_port
import FictionetRouterCounted.table_Table_is_for_many
import FictionetRouterCounted.table_Table_may_be_told
import RouterProofs.Work.TableLoops

/-! # Counted work bounds for port-scanning `table` loops and wrappers

Linear step bounds for `Table::network_for`, `Table::broadcast_port`,
`Table::source_towards`, `Table::default_port`, `Table::is_for_many`, and
`Table::may_be_told`, parametric in constant bounds on the per-port `interface`
helpers. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

/-- `Table::network_for_loop` takes at most `(ports.length - port) * (1 + C)`
steps when each `interface.network_of` call takes at most `C` steps. -/
theorem table_network_for_loop_bounded {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (found : Usize) (longest : U8) (port : Usize)
    {C : Nat} (hNet : ∀ p, Bounded (Counted.interface.network_of ports p to_) C) :
    Bounded (Counted.table.Table.network_for_loop to_ ports found longest port)
      ((ports.length - port.val) * (1 + C)) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing found longest port with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.network_for_loop]
    by_cases hlt : port.val < ports.length
    · have hlt_s : port < Slice.len ports := by
        show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hstep : (1 + C) + (ports.length - (port.val + 1)) * (1 + C) ≤
          (ports.length - port.val) * (1 + C) := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (hNet port) (fun o _ _ => ?_) (by omega)
      have hhl : Bounded (match o with
          | none => _root_.Counted.C.pure (false, 0#u8)
          | some l => _root_.Counted.C.pure (true, l)) 0 := by
        cases o <;> exact Bounded.pure_le _ _
      refine Bounded.bind_sub hhl (fun hl _ _ => ?_) (by omega)
      rcases hl with ⟨has, length⟩
      dsimp only
      have hupd : Bounded (if has && ((found = Slice.len ports) || (length > longest))
          then _root_.Counted.C.pure (port, length)
          else _root_.Counted.C.pure (found, longest)) 0 := by
        by_cases hc : has && ((found = Slice.len ports) || (length > longest)) <;>
          simp only [hc, ↓reduceIte] <;> exact Bounded.pure_le _ _
      refine Bounded.bind_sub hupd (fun pair _ _ => ?_) (by omega)
      rcases pair with ⟨found1, longest1⟩
      dsimp only
      refine Bounded.bind_lift fun port1 hport1 => ?_
      have hport1v : port1.val = port.val + 1 := Library.add_val hport1
      exact (ih (ports.length - port1.val) (by omega) found1 longest1 port1 rfl).mono (by
        rw [hport1v]; omega)
    · have hlt_s : ¬ (port < Slice.len ports) := by
        show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::network_for` step bound. -/
theorem table_network_for_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    {C : Nat}
    (hNet : ∀ (s : Slice (interface.Port D)) (p : Usize),
      Bounded (Counted.interface.network_of s p to_) C) :
    Bounded (Counted.table.Table.network_for portRoom routeRoom t to_)
      (2 + (portsIn t.ports).length * (1 + C)) := by
  obtain ⟨ports, hall, _, hlen, _⟩ := Room.all_spec hPorts t.ports
  have h0 : (0#usize).val = 0 := by decide
  unfold Counted.table.Table.network_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  dsimp only
  refine Bounded.bind_sub (table_network_for_loop_bounded to_ ports (Slice.len ports) 0#u8 0#usize
      (hNet ports)) (fun pair _ _ => ?_) (by simp only [h0, Nat.sub_zero, hlen]; omega)
  rcases pair with ⟨found1, longest⟩
  dsimp only
  by_cases heq : found1 = Slice.len ports <;> simp only [heq, ↓reduceIte] <;> exact Bounded.pure_le _ _

/-- `Table::broadcast_port_loop` step bound. -/
theorem table_broadcast_port_loop_bounded {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (port : Usize)
    {C : Nat} (hBcast : ∀ p, Bounded (Counted.interface.broadcasts ports p to_) C) :
    Bounded (Counted.table.Table.broadcast_port_loop to_ ports port)
      ((ports.length - port.val) * (1 + C)) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.broadcast_port_loop]
    by_cases hlt : port.val < ports.length
    · have hlt_s : port < Slice.len ports := by
        show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hstep : (1 + C) + (ports.length - (port.val + 1)) * (1 + C) ≤
          (ports.length - port.val) * (1 + C) := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (hBcast port) (fun b _ _ => ?_) (by omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false =>
        refine Bounded.bind_lift fun port1 hport1 => ?_
        have hport1v : port1.val = port.val + 1 := Library.add_val hport1
        exact (ih (ports.length - port1.val) (by omega) port1 rfl).mono (by rw [hport1v]; omega)
    · have hlt_s : ¬ (port < Slice.len ports) := by
        show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::broadcast_port` step bound. -/
theorem table_broadcast_port_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    {C : Nat}
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize),
      Bounded (Counted.interface.broadcasts s p to_) C) :
    Bounded (Counted.table.Table.broadcast_port portRoom routeRoom t to_)
      (2 + (portsIn t.ports).length * (1 + C)) := by
  obtain ⟨ports, hall, _, hlen, _⟩ := Room.all_spec hPorts t.ports
  have h0 : (0#usize).val = 0 := by decide
  unfold Counted.table.Table.broadcast_port
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  exact (table_broadcast_port_loop_bounded to_ ports 0#usize (hBcast ports)).mono (by
    simp only [h0, Nat.sub_zero, hlen]; omega)

/-- `Table::source_towards_loop0` step bound. -/
theorem table_source_towards_loop0_bounded {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (port : Usize)
    {C : Nat} (hSrc : ∀ p, Bounded (Counted.interface.source_for ports p to_) C) :
    Bounded (Counted.table.Table.source_towards_loop0 to_ ports port)
      ((ports.length - port.val) * (1 + C)) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.source_towards_loop0]
    by_cases hlt : port.val < ports.length
    · have hlt_s : port < Slice.len ports := by
        show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hstep : (1 + C) + (ports.length - (port.val + 1)) * (1 + C) ≤
          (ports.length - port.val) * (1 + C) := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (hSrc port) (fun src _ _ => ?_) (by omega)
      by_cases hs : core.option.Option.is_some src
      · simp only [hs, ↓reduceIte]
        exact Bounded.pure_le _ _
      · simp only [hs]
        refine Bounded.bind_lift fun port1 hport1 => ?_
        have hport1v : port1.val = port.val + 1 := Library.add_val hport1
        exact (ih (ports.length - port1.val) (by omega) port1 rfl).mono (by rw [hport1v]; omega)
    · have hlt_s : ¬ (port < Slice.len ports) := by
        show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::source_towards_loop1` step bound. -/
theorem table_source_towards_loop1_bounded {D : Type} (to_ : fictionet_core.addresses.Address)
    (ports : Slice (interface.Port D)) (port : Usize)
    {C : Nat} (hSrc : ∀ p, Bounded (Counted.interface.source_for ports p to_) C) :
    Bounded (Counted.table.Table.source_towards_loop1 to_ ports port)
      ((ports.length - port.val) * (1 + C)) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.source_towards_loop1]
    by_cases hlt : port.val < ports.length
    · have hlt_s : port < Slice.len ports := by
        show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hstep : (1 + C) + (ports.length - (port.val + 1)) * (1 + C) ≤
          (ports.length - port.val) * (1 + C) := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (hSrc port) (fun src _ _ => ?_) (by omega)
      by_cases hs : core.option.Option.is_some src
      · simp only [hs, ↓reduceIte]
        exact Bounded.pure_le _ _
      · simp only [hs]
        refine Bounded.bind_lift fun port1 hport1 => ?_
        have hport1v : port1.val = port.val + 1 := Library.add_val hport1
        exact (ih (ports.length - port1.val) (by omega) port1 rfl).mono (by rw [hport1v]; omega)
    · have hlt_s : ¬ (port < Slice.len ports) := by
        show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::source_towards` step bound. -/
theorem table_source_towards_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (hop : rules.Hop) (to_ : fictionet_core.addresses.Address)
    {C : Nat}
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize),
      Bounded (Counted.interface.source_for s p to_) C) :
    Bounded (Counted.table.Table.source_towards portRoom routeRoom t hop to_)
      (2 + C + (portsIn t.ports).length * (1 + C)) := by
  obtain ⟨ports, hall, _, hlen, _⟩ := Room.all_spec hPorts t.ports
  have h0 : (0#usize).val = 0 := by decide
  unfold Counted.table.Table.source_towards
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  cases hop with
  | Host =>
    exact (table_source_towards_loop0_bounded to_ ports 0#usize (hSrc ports)).mono (by
      simp only [h0, Nat.sub_zero, hlen]; omega)
  | Port port _ =>
    refine Bounded.bind_sub (hSrc ports port) (fun src _ _ => ?_) (by omega)
    by_cases hs : core.option.Option.is_some src
    · simp only [hs, ↓reduceIte]
      exact Bounded.pure_le _ _
    · simp only [hs]
      exact (table_source_towards_loop1_bounded to_ ports 0#usize (hSrc ports)).mono (by
        simp only [h0, Nat.sub_zero, hlen]; omega)

/-- `Table::default_port` step bound. -/
theorem table_default_port_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn) (t : table.Table Ports Routes) :
    Bounded (Counted.table.Table.default_port portRoom routeRoom t)
      (1 + fictionet_core.Counted.addresses.Address.v4.cost +
        fictionet_core.Counted.addresses.Address.v6.cost +
        Counted.table.Table.port.cost +
        2 * (routeForBaseCost + (routesIn t.routes).length * routeForRoundCost)) := by
  unfold Counted.table.Table.default_port
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_core.Counted.addresses.Address.v4.bounded 0#u32)
    (fun a _ _ => ?_) (by omega)
  refine Bounded.bind_sub (table_route_for_bounded portRoom hRoutes t a)
    (fun o _ _ => ?_) (by omega)
  have hroute : Bounded (match o with
      | none =>
        _root_.Counted.C.bind (fictionet_core.Counted.addresses.Address.v6 0#u128) fun a1 =>
          Counted.table.Table.route_for portRoom routeRoom t a1
      | some _ => _root_.Counted.C.pure o)
      (fictionet_core.Counted.addresses.Address.v6.cost +
        (routeForBaseCost + (routesIn t.routes).length * routeForRoundCost)) := by
    cases o with
    | none =>
      exact Bounded.bind (fictionet_core.Counted.addresses.Address.v6.bounded 0#u128) fun a1 =>
        table_route_for_bounded portRoom hRoutes t a1
    | some _ => exact Bounded.pure_le _ _
  refine Bounded.bind_sub hroute (fun route _ _ => ?_) (by omega)
  cases route with
  | none => exact Bounded.pure_le _ _
  | some p =>
    rcases p with ⟨port, _⟩
    dsimp only
    exact (Counted.table.Table.port.bounded portRoom routeRoom t port).mono (by omega)

/-- `Table::is_for_many` step bound. -/
theorem table_is_for_many_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (seen : header.Seen) {C : Nat}
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize),
      Bounded (Counted.interface.broadcasts s p seen.destination) C) :
    Bounded (Counted.table.Table.is_for_many portRoom routeRoom t seen)
      (3 + Counted.kinds.is_group.cost + (portsIn t.ports).length * (1 + C)) := by
  unfold Counted.table.Table.is_for_many
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.kinds.is_group.bounded seen.destination)
    (fun b _ _ => ?_) (by omega)
  cases b with
  | true => exact Bounded.pure_le _ _
  | false =>
    refine Bounded.bind_sub (table_broadcast_port_bounded hPorts routeRoom t seen.destination hBcast)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)

/-- `Table::may_be_told` step bound. -/
theorem table_may_be_told_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (seen : header.Seen) {H C : Nat}
    (hHdr : Bounded (Counted.header.may_be_told seen) H)
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize)
      (a : fictionet_core.addresses.Address),
      Bounded (Counted.interface.broadcasts s p a) C) :
    Bounded (Counted.table.Table.may_be_told portRoom routeRoom t seen)
      (5 + H + 2 * ((portsIn t.ports).length * (1 + C))) := by
  unfold Counted.table.Table.may_be_told
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hHdr (fun b _ _ => ?_) (by omega)
  cases b with
  | false => exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub (table_broadcast_port_bounded (C := C) hPorts routeRoom t seen.source
      (fun s p => hBcast s p seen.source)) (fun o _ _ => ?_) (by omega)
    by_cases hn : core.option.Option.is_none o
    · simp only [hn, ↓reduceIte]
      refine Bounded.bind_sub (table_broadcast_port_bounded (C := C) hPorts routeRoom t seen.destination
        (fun s p => hBcast s p seen.destination)) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    · simp only [hn]
      exact Bounded.pure_le _ _

end RouterProofs.Work
