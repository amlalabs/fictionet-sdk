import FictionetRouterCounted.table_are_sound_loop
import FictionetRouterCounted.table_Table_find_expiry_loop
import FictionetRouterCounted.table_Table_busiest_loop
import FictionetRouterCounted.table_Table_route_for_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room

/-! # Counted work bounds for self-contained `table` loops

Linear step bounds for `table::are_sound`, `Table::find_expiry`,
`Table::busiest`, and `Table::route_for`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

/-- Per-round step bound of `table::are_sound_loop` given a step bound `U` on
`kinds::is_unicast`. -/
noncomputable abbrev areSoundRoundCost (U : Nat) : Nat :=
  1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
    Counted.kinds.same_family.cost +
    U +
    Counted.kinds.is_group.cost

/-- `table::are_sound_loop` takes at most `(routes.length - at_) * areSoundRoundCost U` steps. -/
theorem table_are_sound_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (ports at_ : Usize)
    {U : Nat} (hUni : ∀ a, Bounded (Counted.kinds.is_unicast a) U) :
    Bounded (Counted.table.are_sound_loop routes ports at_)
      ((routes.length - at_.val) * areSoundRoundCost U) := by
  generalize hk : routes.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Counted.table.are_sound_loop]
    by_cases hlt : at_.val < routes.length
    · have hlt_s : at_ < Slice.len routes := by
        show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hrc : areSoundRoundCost U =
          1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
            Counted.kinds.same_family.cost + U + Counted.kinds.is_group.cost := rfl
      have hstep : areSoundRoundCost U + (routes.length - (at_.val + 1)) * areSoundRoundCost U ≤
          (routes.length - at_.val) * areSoundRoundCost U := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun p _ => ?_
      rcases p with ⟨port, route⟩
      dsimp only
      by_cases hge : port ≥ ports
      · simp only [hge, ↓reduceIte]
        exact Bounded.pure_le _ _
      · simp only [hge, ↓reduceIte]
        refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded route.cidr)
          (fun to_ _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.kinds.same_family.bounded to_ route.via_router)
          (fun b _ _ => ?_) (by omega)
        refine Bounded.bind_sub (hUni route.via_router) (fun b1 _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.kinds.is_group.bounded to_)
          (fun b2 _ _ => ?_) (by omega)
        by_cases hbad : (¬ b) || (¬ (b1 || b2))
        · simp only [hbad, ↓reduceIte]
          exact Bounded.pure_le _ _
        · simp only [hbad]
          refine Bounded.bind_lift fun at1 hat1 => ?_
          have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
          exact (ih (routes.length - at1.val) (by omega) at1 rfl).mono (by rw [hat1v]; omega)
    · have hlt_s : ¬ (at_ < Slice.len routes) := by
        show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `table::are_sound` takes at most `1 + routes.length * areSoundRoundCost U` steps. -/
theorem table_are_sound_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (ports : Usize)
    {U : Nat} (hUni : ∀ a, Bounded (Counted.kinds.is_unicast a) U) :
    Bounded (Counted.table.are_sound routes ports) (1 + routes.length * areSoundRoundCost U) := by
  unfold Counted.table.are_sound
  have h0 : (0#usize).val = 0 := by decide
  refine Bounded.bind_tick ?_
  exact (table_are_sound_loop_bounded routes ports 0#usize hUni).mono (by
    simp only [h0, Nat.sub_zero]; exact Nat.le_refl _)

/-- Per-round step bound of `Table::find_expiry_loop`. -/
noncomputable abbrev findExpiryRoundCost : Nat :=
  1 + Counted.table.is_live.cost + fictionet_stack.Counted.time.Instant.total_micros.cost

/-- `Table::find_expiry_loop` takes at most `(routes.length - at_) * findExpiryRoundCost` steps. -/
theorem table_find_expiry_loop_bounded (now : fictionet_stack.time.Instant)
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (first : I64) (at_ : Usize) :
    Bounded (Counted.table.Table.find_expiry_loop now routes first at_)
      ((routes.length - at_.val) * findExpiryRoundCost) := by
  generalize hk : routes.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing first at_ with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.find_expiry_loop]
    by_cases hlt : at_.val < routes.length
    · have hlt_s : at_ < Slice.len routes := by
        show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hrc : findExpiryRoundCost =
          1 + Counted.table.is_live.cost + fictionet_stack.Counted.time.Instant.total_micros.cost := rfl
      have hstep : findExpiryRoundCost + (routes.length - (at_.val + 1)) * findExpiryRoundCost ≤
          (routes.length - at_.val) * findExpiryRoundCost := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun p _ => ?_
      rcases p with ⟨_, route⟩
      dsimp only
      have hbody : Bounded (match route.expires_at with
          | none => _root_.Counted.C.pure first
          | some end_ =>
            _root_.Counted.C.bind (Counted.table.is_live route now) fun b =>
              if b then
                _root_.Counted.C.bind (fictionet_stack.Counted.time.Instant.total_micros end_) fun i2 =>
                  if i2 < first then _root_.Counted.C.pure i2 else _root_.Counted.C.pure first
              else _root_.Counted.C.pure first)
          (Counted.table.is_live.cost + fictionet_stack.Counted.time.Instant.total_micros.cost) := by
        cases route.expires_at with
        | none => exact Bounded.pure_le _ _
        | some end_ =>
          refine Bounded.bind_sub (Counted.table.is_live.bounded route now) (fun b _ _ => ?_) (by omega)
          by_cases hb : b
          · simp only [hb, ↓reduceIte]
            refine Bounded.bind_sub (fictionet_stack.Counted.time.Instant.total_micros.bounded end_)
              (fun i2 _ _ => ?_) (by omega)
            by_cases hlt' : i2 < first <;> simp only [hlt', ↓reduceIte] <;> exact Bounded.pure_le _ _
          · simp only [hb]
            exact Bounded.pure_le _ _
      refine Bounded.bind_sub hbody (fun first1 _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun at1 hat1 => ?_
      have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
      exact (ih (routes.length - at1.val) (by omega) first1 at1 rfl).mono (by rw [hat1v]; omega)
    · have hlt_s : ¬ (at_ < Slice.len routes) := by
        show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::find_expiry` takes at most `2 + (routesIn t.routes).length * findExpiryRoundCost` steps. -/
theorem table_find_expiry_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn) (t : table.Table Ports Routes) :
    Bounded (Counted.table.Table.find_expiry portRoom routeRoom t)
      (2 + (routesIn t.routes).length * findExpiryRoundCost) := by
  obtain ⟨routes, hall, _, hlen, _⟩ := Room.all_spec hRoutes t.routes
  have h0 : (0#usize).val = 0 := by decide
  unfold Counted.table.Table.find_expiry
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  refine Bounded.bind_sub (table_find_expiry_loop_bounded t.now routes core.num.I64.MAX 0#usize)
    (fun _ _ _ => Bounded.pure_le _ _) (by simp only [h0, Nat.sub_zero, hlen]; omega)

/-- Per-round step bound of `Table::busiest_loop`. -/
noncomputable abbrev busiestRoundCost : Nat :=
  1 + Counted.interface.waiting.cost

/-- `Table::busiest_loop` takes at most `(ports.length - port) * busiestRoundCost` steps. -/
theorem table_busiest_loop_bounded {D : Type} (busiest : rules.Origin) (most : Usize)
    (ports : Slice (interface.Port D)) (port : Usize) :
    Bounded (Counted.table.Table.busiest_loop busiest most ports port)
      ((ports.length - port.val) * busiestRoundCost) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing busiest most port with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.busiest_loop]
    by_cases hlt : port.val < ports.length
    · have hlt_s : port < Slice.len ports := by
        show port.val < (Slice.len ports).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hrc : busiestRoundCost = 1 + Counted.interface.waiting.cost := rfl
      have hstep : busiestRoundCost + (ports.length - (port.val + 1)) * busiestRoundCost ≤
          (ports.length - port.val) * busiestRoundCost := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.interface.waiting.bounded ports port) (fun w _ _ => ?_) (by omega)
      have hupd : Bounded (if w > most
          then _root_.Counted.C.pure (rules.Origin.Port port, w)
          else _root_.Counted.C.pure (busiest, most)) 0 := by
        by_cases hgt : w > most <;> simp only [hgt, ↓reduceIte] <;> exact Bounded.pure_le _ _
      refine Bounded.bind_sub hupd (fun pair _ _ => ?_) (by omega)
      rcases pair with ⟨busiest1, most1⟩
      dsimp only
      refine Bounded.bind_lift fun port1 hport1 => ?_
      have hport1v : port1.val = port.val + 1 := Library.add_val hport1
      exact (ih (ports.length - port1.val) (by omega) busiest1 most1 port1 rfl).mono (by
        rw [hport1v]; omega)
    · have hlt_s : ¬ (port < Slice.len ports) := by
        show ¬ (port.val < (Slice.len ports).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::busiest` takes at most
`2 + Table.impl.waiting.cost + (portsIn t.ports).length * busiestRoundCost` steps. -/
theorem table_busiest_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) :
    Bounded (Counted.table.Table.busiest portRoom routeRoom t from_)
      (2 + Counted.table.Table.impl.waiting.cost + (portsIn t.ports).length * busiestRoundCost) := by
  obtain ⟨ports, hall, _, hlen, _⟩ := Room.all_spec hPorts t.ports
  have h0 : (0#usize).val = 0 := by decide
  unfold Counted.table.Table.busiest
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.table.Table.impl.waiting.bounded portRoom routeRoom t from_)
    (fun own _ _ => ?_) (by omega)
  have hinit : Bounded (if t.waiting > own
      then _root_.Counted.C.pure (rules.Origin.Host, t.waiting)
      else _root_.Counted.C.pure (from_, own)) 0 := by
    by_cases hgt : t.waiting > own <;> simp only [hgt, ↓reduceIte] <;> exact Bounded.pure_le _ _
  refine Bounded.bind_sub hinit (fun pair _ _ => ?_) (by omega)
  rcases pair with ⟨busiest, most⟩
  dsimp only
  refine Bounded.storage_known_sub hall ?_ (by omega)
  exact (table_busiest_loop_bounded busiest most ports 0#usize).mono (by
    simp only [h0, Nat.sub_zero, hlen]; omega)

/-- Per-round step bound of `Table::route_for_loop`. -/
noncomputable abbrev routeForRoundCost : Nat :=
  1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost + Counted.table.Table.leads.cost

/-- `Table::route_for_loop` takes at most `(routes.length - at_) * routeForRoundCost` steps. -/
theorem table_route_for_loop_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (p : Ports) (r : Routes) (now : fictionet_stack.time.Instant) (expiry : I64)
    (has_net : Bool) (waiting : Usize) (limit : fictionet_layer_ip.icmp.Limit)
    (ident : U16) (to_ : fictionet_core.addresses.Address)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (found : Usize) (longest : U8) (at_ : Usize) :
    Bounded (Counted.table.Table.route_for_loop portRoom routeRoom p r now expiry has_net
        waiting limit ident to_ routes found longest at_)
      ((routes.length - at_.val) * routeForRoundCost) := by
  generalize hk : routes.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing found longest at_ with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.route_for_loop]
    by_cases hlt : at_.val < routes.length
    · have hlt_s : at_ < Slice.len routes := by
        show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      have hrc : routeForRoundCost =
          1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost + Counted.table.Table.leads.cost := rfl
      have hstep : routeForRoundCost + (routes.length - (at_.val + 1)) * routeForRoundCost ≤
          (routes.length - at_.val) * routeForRoundCost := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun pr _ => ?_
      rcases pr with ⟨port, route⟩
      dsimp only
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.length.bounded route.cidr)
        (fun length _ _ => ?_) (by omega)
      refine Bounded.bind_sub (Counted.table.Table.leads.bounded portRoom routeRoom _ port route to_)
        (fun b1 _ _ => ?_) (by omega)
      have hupd : Bounded (if (((found = Slice.len routes) || (length > longest)) && b1)
          then _root_.Counted.C.pure (at_, length)
          else _root_.Counted.C.pure (found, longest)) 0 := by
        by_cases hc : ((found = Slice.len routes) || (length > longest)) && b1 <;>
          simp only [hc, ↓reduceIte] <;> exact Bounded.pure_le _ _
      refine Bounded.bind_sub hupd (fun pair _ _ => ?_) (by omega)
      rcases pair with ⟨found1, longest1⟩
      dsimp only
      refine Bounded.bind_lift fun at1 hat1 => ?_
      have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
      exact (ih (routes.length - at1.val) (by omega) found1 longest1 at1 rfl).mono (by
        rw [hat1v]; omega)
    · have hlt_s : ¬ (at_ < Slice.len routes) := by
        show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Table::route_for` takes at most `2 + (routesIn t.routes).length * routeForRoundCost` steps. -/
theorem table_route_for_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address) :
    Bounded (Counted.table.Table.route_for portRoom routeRoom t to_)
      (2 + (routesIn t.routes).length * routeForRoundCost) := by
  obtain ⟨routes, hall, _, hlen, _⟩ := Room.all_spec hRoutes t.routes
  have h0 : (0#usize).val = 0 := by decide
  unfold Counted.table.Table.route_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  dsimp only
  refine Bounded.bind_sub (table_route_for_loop_bounded portRoom routeRoom t.ports t.routes t.now
      t.expiry t.has_net t.waiting t.limit t.identification to_ routes (Slice.len routes) 0#u8 0#usize)
    (fun found1 _ _ => ?_) (by simp only [h0, Nat.sub_zero, hlen]; omega)
  by_cases heq : found1 = Slice.len routes
  · simp only [heq, ↓reduceIte]
    exact Bounded.pure_le _ _
  · simp only [heq, ↓reduceIte]
    exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _

end RouterProofs.Work
