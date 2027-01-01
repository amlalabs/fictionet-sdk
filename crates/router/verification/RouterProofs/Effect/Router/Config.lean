import FictionetRouter.Groups.router_Router_new
import FictionetRouter.Groups.router_Router_set_port
import FictionetRouter.Groups.router_Router_set_ip_addrs
import FictionetRouter.Groups.router_Router_set_routes
import FictionetRouter.Groups.router_Router_advance
import RouterProofs.Effect.Router.Basic
import RouterAcceptance.Native

/-! # Configuration and clock methods of `router::Router`

Totality for `new`, `set_port`, `set_ip_addrs`, `set_routes`, and `advance`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section Config

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

theorem new_ok (ports : Ports) (routes : Routes) (program : R) (slots : Slots)
    {sRoutes : Slice (Usize × fictionet_net.iface.types.Route)}
    {sPorts : Slice (interface.Port D)} {sSlots : Slice (memory.Slot MTU)}
    (hRoutes : routeRoom.all routes = ok sRoutes)
    (hPorts : portRoom.all ports = ok sPorts)
    (hSlots : slotRoom.all slots = ok sSlots)
    (hsound : ∃ r, table.are_sound sRoutes (Slice.len sPorts) = ok r)
    (hprep : ∀ t : table.Table Ports Routes,
      ∃ t', table.Table.prepare_routes portRoom routeRoom t = ok t')
    (hexpiry : ∀ t : table.Table Ports Routes,
      ∃ t', table.Table.find_expiry portRoom routeRoom t = ok t')
    (hqnew : 2 ≤ sSlots.length → ∃ q, queue.Queue.new slotRoom slots = ok q) :
    ∃ res, router.Router.new portRoom routeRoom slotRoom rule dev ports routes program slots = ok res := by
  unfold router.Router.new
  obtain ⟨rs, hrs⟩ := hsound
  simp only [hRoutes, hPorts, hrs, Std.bind_ok]
  cases rs with
  | Err e =>
    exact ⟨.Err e, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]⟩
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, hSlots, Std.bind_ok]
    by_cases hlt : Slice.len sSlots < 2#usize
    · rw [ite_eq_left hlt]
      exact ⟨.Err .Slots, rfl⟩
    · rw [ite_eq_right hlt]
      obtain ⟨bfit, hfit, _⟩ := all_fit_ok sPorts MTU
      rw [hfit, Std.bind_ok]
      cases bfit with
      | false => exact ⟨.Err .Slots, rfl⟩
      | true =>
        have hlen2 : 2 ≤ sSlots.length := by
          have h1 : ¬ (Slice.len sSlots).val < (2#usize : Usize).val := hlt
          have h2 : (Slice.len sSlots).val = sSlots.length := by simp [Slice.len]
          have h3 : (2#usize : Usize).val = 2 := rfl
          omega
        obtain ⟨q, hq⟩ := hqnew hlen2
        obtain ⟨t1, ht1⟩ := hprep
          { ports, routes, index := order.RouteIndex.EMPTY,
            now := { micros := 0#i64 }, expiry := core.num.I64.MAX,
            has_net := false, waiting := 0#usize,
            limit := { tokens := fictionet_layer_ip.icmp.BURST, last := 0#u64 },
            identification := 0#u16 }
        obtain ⟨t', ht'⟩ := hexpiry t1
        exact ⟨.Ok { table := t', queue := q, rule := program, is_lent := false, read_by_net := none }, by
          simp [fictionet_stack.time.Instant.from_micros, fictionet_layer_ip.icmp.Limit.new, ht1, ht', hq]⟩

theorem set_port_ok (self : router.Router Ports Routes Slots R) (port : Usize) (new : interface.Port D)
    {portsIn : Ports → List (interface.Port D)}
    (hkeep : RouterAccept.Keeps portRoom portsIn)
    (hempty : ∀ s, port.val < (portsIn s.table.ports).length →
      ∃ s1, router.Router.empty portRoom routeRoom slotRoom rule dev s port = ok s1 ∧
        (portsIn s1.table.ports).length = (portsIn s.table.ports).length)
    (hdrop : ∀ s, ∃ s2, router.Router.drop_changed portRoom routeRoom slotRoom rule dev s = ok s2) :
    ∃ res after, router.Router.set_port portRoom routeRoom slotRoom rule dev self port new = ok (res, after) := by
  unfold router.Router.set_port
  obtain ⟨s, hs, hsval⟩ := hkeep.all self.table.ports
  rw [hs, Std.bind_ok]
  by_cases hge : port >= Slice.len s
  · rw [ite_eq_left hge]
    exact ⟨.Err .NoPort, self, rfl⟩
  · rw [ite_eq_right hge]
    obtain ⟨bfit, hfit⟩ : ∃ b, router.fits new MTU = ok b := ⟨_, fits_ok new MTU⟩
    rw [hfit, Std.bind_ok]
    cases bfit with
    | false => exact ⟨.Err .Slots, self, rfl⟩
    | true =>
      have hportLt : port.val < (portsIn self.table.ports).length := by
        have h1 : ¬ port.val ≥ (Slice.len s).val := hge
        have h2 : (Slice.len s).val = s.length := by simp [Slice.len]
        have h3 : s.length = (portsIn self.table.ports).length := congrArg List.length hsval
        omega
      obtain ⟨self1, hempty1, hlen1⟩ := hempty self hportLt
      obtain ⟨s1, back, hmut, hs1val, _⟩ := hkeep.change self1.table.ports
      have hportLt1 : port.val < s1.length := by
        have : s1.length = (portsIn self1.table.ports).length := congrArg List.length hs1val
        omega
      obtain ⟨⟨p, idxBack⟩, hidx, _, hb⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec s1 port hportLt1)
      have hlen2 : port.val < (idxBack p).length := by
        rw [hb]; simp [Slice.length, Slice.set_val_eq, List.length_set, hportLt1]
      obtain ⟨s3, hupd, -⟩ := Library.ok_of_spec (Slice.update_spec (idxBack p) port new hlen2)
      obtain ⟨self2, hdrop2⟩ := hdrop { self1 with table := { self1.table with ports := back s3 } }
      exact ⟨.Ok (), self2, by simp [hempty1, hmut, hidx, hupd, hdrop2]⟩

theorem set_ip_addrs_ok (self : router.Router Ports Routes Slots R)
    (port : Usize) (ipAddrs : Slice fictionet_core.addresses.Cidr)
    (hnow : ∃ now, table.Table.now_ms portRoom routeRoom self.table = ok now)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back))
    (hset : ∀ (used : interface.Used D) now, ∃ b used1, interface.Used.set_ip_addrs used now ipAddrs = ok (b, used1))
    (hdrop : ∀ s, ∃ s1, router.Router.drop_changed portRoom routeRoom slotRoom rule dev s = ok s1) :
    ∃ res after, router.Router.set_ip_addrs portRoom routeRoom slotRoom rule dev self port ipAddrs =
      ok (res, after) := by
  unfold router.Router.set_ip_addrs
  obtain ⟨now, hnow⟩ := hnow
  obtain ⟨o, back, hpmut⟩ := hpmut
  simp only [hnow, hpmut, Std.bind_ok]
  cases o with
  | none => exact ⟨.Err .NoPort, { self with table := back none }, by simp⟩
  | some used =>
    obtain ⟨b, used1, hset1⟩ := hset used now
    cases b with
    | false => exact ⟨.Err .Address, { self with table := back (some used1) }, by simp [hset1]⟩
    | true =>
      obtain ⟨self1, hdrop1⟩ := hdrop { self with table := back (some used1) }
      exact ⟨.Ok (), self1, by simp [hset1, hdrop1]⟩

theorem set_routes_ok (self : router.Router Ports Routes Slots R) (routes : Routes)
    {sRoutes : Slice (Usize × fictionet_net.iface.types.Route)}
    {sPorts : Slice (interface.Port D)}
    (hRoutes : routeRoom.all routes = ok sRoutes)
    (hPorts : portRoom.all self.table.ports = ok sPorts)
    (hsound : ∃ r, table.are_sound sRoutes (Slice.len sPorts) = ok r)
    (hprep : ∃ t0, table.Table.prepare_routes portRoom routeRoom { self.table with routes } = ok t0)
    (hexpiry : ∀ t0, ∃ t, table.Table.find_expiry portRoom routeRoom t0 = ok t)
    (hdrop : ∀ t, ∃ s1, router.Router.drop_changed portRoom routeRoom slotRoom rule dev { self with table := t } =
      ok s1) :
    ∃ res after, router.Router.set_routes portRoom routeRoom slotRoom rule dev self routes = ok (res, after) := by
  unfold router.Router.set_routes
  obtain ⟨rs, hrs⟩ := hsound
  simp only [hRoutes, hPorts, hrs, Std.bind_ok]
  cases rs with
  | Err e =>
    exact ⟨.Err e, self, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]⟩
  | Ok _ =>
    obtain ⟨t0, ht0⟩ := hprep
    obtain ⟨t, ht⟩ := hexpiry t0
    obtain ⟨self1, hdrop1⟩ := hdrop t
    exact ⟨.Ok (), self1, by simp [core.result.Result.Insts.CoreOpsTry.branch, ht0, ht, hdrop1]⟩

theorem advance_ok (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    (hadv : ∃ b t, table.Table.advance portRoom routeRoom self.table now = ok (b, t))
    (hexp : ∀ t, ∃ t1, table.Table.find_expiry portRoom routeRoom t = ok t1)
    (hdrop : ∀ t1, ∃ s1, router.Router.drop_changed portRoom routeRoom slotRoom rule dev
      { self with table := t1 } = ok s1) :
    ∃ after, router.Router.advance portRoom routeRoom slotRoom rule dev self now = ok after := by
  unfold router.Router.advance
  obtain ⟨b, t, hadv⟩ := hadv
  cases b with
  | false => exact ⟨{ self with table := t }, by simp [hadv]⟩
  | true =>
    obtain ⟨t1, ht1⟩ := hexp t
    obtain ⟨s1, hs1⟩ := hdrop t1
    exact ⟨s1, by simp [hadv, ht1, hs1]⟩

theorem new_post (ports : Ports) (routes : Routes) (program : R) (slots : Slots)
    {made : router.Router Ports Routes Slots R}
    (h : router.Router.new portRoom routeRoom slotRoom rule dev ports routes program slots =
      ok (.Ok made)) :
    made.rule = program ∧ made.is_lent = false ∧ made.read_by_net = none ∧
    ∃ sRoutes sPorts sSlots q t0 t1,
      routeRoom.all routes = ok sRoutes ∧
      portRoom.all ports = ok sPorts ∧
      slotRoom.all slots = ok sSlots ∧
      2 ≤ sSlots.length ∧
      (∀ p ∈ sPorts.val, ∀ used, p.used = some used → used.device_mtu.val ≤ MTU.val) ∧
      t0.ports = ports ∧
      t0.routes = routes ∧
      table.Table.prepare_routes portRoom routeRoom t0 = ok t1 ∧
      table.Table.find_expiry portRoom routeRoom t1 = ok made.table ∧
      queue.Queue.new slotRoom slots = ok q ∧
      made.queue = q := by
  unfold router.Router.new at h
  obtain ⟨sRoutes, hRoutes, h1⟩ := Library.bind_ok_inv h
  obtain ⟨sPorts, hPorts, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨rs, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨cf, hcf, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break residual =>
    cases residual with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h4
      cases Library.ok_inj h4
    | Ok v => cases v
  | Continue _ =>
    obtain ⟨sSlots, hSlots, h5⟩ := Library.bind_ok_inv h4
    dsimp only at h5
    by_cases hlt : Slice.len sSlots < 2#usize
    · rw [ite_eq_left hlt] at h5
      have := Library.ok_inj h5
      cases this
    · rw [ite_eq_right hlt] at h5
      obtain ⟨bfit, hfit, h6⟩ := Library.bind_ok_inv h5
      cases bfit with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        have := Library.ok_inj h6
        cases this
      | true =>
        simp only [↓reduceIte] at h6
        obtain ⟨inst0, _, h7⟩ := Library.bind_ok_inv h6
        obtain ⟨lim0, _, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨t1, ht1, h8b⟩ := Library.bind_ok_inv h8
        obtain ⟨t', ht', h9⟩ := Library.bind_ok_inv h8b
        obtain ⟨q, hq, h10⟩ := Library.bind_ok_inv h9
        have hmade : { table := t', queue := q, rule := program, is_lent := false, read_by_net := none } = made :=
          core.result.Result.Ok.inj (Library.ok_inj h10)
        subst hmade
        have hlen2 : 2 ≤ sSlots.length := by
          have h1' : ¬ (Slice.len sSlots).val < (2#usize : Usize).val := hlt
          have h2' : (Slice.len sSlots).val = sSlots.length := by simp [Slice.len]
          have h3' : (2#usize : Usize).val = 2 := rfl
          omega
        obtain ⟨b0, hb0, hiff⟩ := all_fit_ok sPorts MTU
        have hbTrue : b0 = true := Library.ok_inj (hb0.symm.trans hfit)
        exact ⟨rfl, rfl, rfl, sRoutes, sPorts, sSlots, q, _, t1,
          hRoutes, hPorts, hSlots, hlen2, hiff.mp hbTrue, rfl, rfl, ht1, ht', hq, rfl⟩

theorem set_port_post (self : router.Router Ports Routes Slots R) (port : Usize) (new : interface.Port D)
    {portsIn : Ports → List (interface.Port D)}
    (hkeep : RouterAccept.Keeps portRoom portsIn)
    {res : core.result.Result Unit fictionet_router.Error} {after : router.Router Ports Routes Slots R}
    (h : router.Router.set_port portRoom routeRoom slotRoom rule dev self port new = ok (res, after)) :
    (res = .Err .NoPort ∧ after = self) ∨
    (res = .Err .Slots ∧ after = self) ∨
    (res = .Ok () ∧
      port.val < (portsIn self.table.ports).length ∧
      (∀ used, new.used = some used → used.device_mtu.val ≤ MTU.val) ∧
      ∃ self1 ports',
        router.Router.empty portRoom routeRoom slotRoom rule dev self port = ok self1 ∧
        (portsIn ports').length = (portsIn self1.table.ports).length ∧
        (portsIn ports')[port.val]? = some new ∧
        (∀ j, j ≠ port.val → (portsIn ports')[j]? = (portsIn self1.table.ports)[j]?) ∧
        router.Router.drop_changed portRoom routeRoom slotRoom rule dev
          { self1 with table := { self1.table with ports := ports' } } = ok after) := by
  unfold router.Router.set_port at h
  obtain ⟨s, hs, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s0, hs0, hs0val⟩ := hkeep.all self.table.ports
  obtain rfl := Library.ok_inj (hs.symm.trans hs0)
  dsimp only at h1
  by_cases hge : port >= Slice.len s
  · rw [ite_eq_left hge] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    exact Or.inl ⟨rfl, rfl⟩
  · rw [ite_eq_right hge] at h1
    obtain ⟨bfit, hfit, h2⟩ := Library.bind_ok_inv h1
    cases bfit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | true =>
      simp only [↓reduceIte] at h2
      have hportLt : port.val < (portsIn self.table.ports).length := by
        have h1' : ¬ port.val ≥ (Slice.len s).val := hge
        have h2' : (Slice.len s).val = s.length := by simp [Slice.len]
        have h3' : s.length = (portsIn self.table.ports).length := congrArg List.length hs0val
        omega
      have hfitProp : ∀ used, new.used = some used → used.device_mtu.val ≤ MTU.val :=
        (fits_true_iff new MTU).mp hfit
      obtain ⟨self1, hempty, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨⟨s1, allBack⟩, hallMut, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨s1', allBack', hallMut', hs1val, hallBack⟩ := hkeep.change self1.table.ports
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hallMut.symm.trans hallMut'))
      obtain ⟨⟨p, idxBack⟩, hidx, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨s3, hupd, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨self2, hdrop, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h7)
      have hportLt1 : port.val < s1.length := by
        by_contra hge1
        simp only [Slice.index_mut_usize] at hidx
        obtain ⟨_, hx, _⟩ := Library.bind_ok_inv hidx
        have hnone : s1.val[port.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge1)
        simp [Slice.index_usize, hnone] at hx
      obtain ⟨⟨p', idxBack'⟩, hidx', _, hidxBack⟩ :=
        Library.ok_of_spec (Slice.index_mut_usize_spec s1 port hportLt1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hidx.symm.trans hidx'))
      have hportLt2 : port.val < (idxBack p).length := by
        rw [Slice.length, hidxBack, Slice.set_val_eq, List.length_set]
        exact hportLt1
      obtain ⟨s3', hupd', hs3val⟩ := Library.ok_of_spec (Slice.update_spec (idxBack p) port new hportLt2)
      obtain rfl := Library.ok_inj (hupd.symm.trans hupd')
      have hs3eq : s3.val = s1.val.set port.val new := by
        rw [hs3val, Slice.set_val_eq, hidxBack, Slice.set_val_eq]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        by_cases heq : port.val = i
        · subst heq; simp
        · simp [heq]
      have hlenEq : s3.length = s1.length := by
        rw [Slice.length, hs3eq, List.length_set]
      have hbackEq : portsIn (allBack s3) = s3.val := hallBack s3 hlenEq
      refine Or.inr (Or.inr ⟨rfl, hportLt, hfitProp, self1, allBack s3, hempty, ?_, ?_, ?_, hdrop⟩)
      · rw [hbackEq, hs3eq, List.length_set, hs1val]
      · rw [hbackEq, hs3eq, List.getElem?_set_self (by exact hportLt1)]
      · intro j hne
        rw [hbackEq, hs3eq, List.getElem?_set_ne (Ne.symm hne), hs1val]

theorem set_ip_addrs_post (self : router.Router Ports Routes Slots R)
    (port : Usize) (ipAddrs : Slice fictionet_core.addresses.Cidr)
    {res : core.result.Result Unit fictionet_router.Error} {after : router.Router Ports Routes Slots R}
    (h : router.Router.set_ip_addrs portRoom routeRoom slotRoom rule dev self port ipAddrs =
      ok (res, after)) :
    ∃ now o back,
      table.Table.now_ms portRoom routeRoom self.table = ok now ∧
      table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
      (o = none → res = .Err .NoPort ∧ after = { self with table := back none }) ∧
      (∀ used, o = some used →
        ∃ b used1,
          interface.Used.set_ip_addrs used now ipAddrs = ok (b, used1) ∧
          (b = false → res = .Err .Address ∧ after = { self with table := back (some used1) }) ∧
          (b = true → res = .Ok () ∧
            router.Router.drop_changed portRoom routeRoom slotRoom rule dev
              { self with table := back (some used1) } = ok after)) := by
  unfold router.Router.set_ip_addrs at h
  obtain ⟨now, hnow, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  refine ⟨now, o, back, hnow, hpm, ?_, ?_⟩
  · intro ho
    rw [ho] at h2
    try dsimp only at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact ⟨rfl, rfl⟩
  · intro used ho
    rw [ho] at h2
    try dsimp only at h2
    obtain ⟨⟨b, used1⟩, hset, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    refine ⟨b, used1, hset, ?_, ?_⟩
    · intro hb
      rw [hb] at h3
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
      exact ⟨rfl, rfl⟩
    · intro hb
      rw [hb] at h3
      simp only [↓reduceIte] at h3
      obtain ⟨self1, hdrop, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
      exact ⟨rfl, hdrop⟩

theorem set_routes_post (self : router.Router Ports Routes Slots R) (routes : Routes)
    {res : core.result.Result Unit fictionet_router.Error} {after : router.Router Ports Routes Slots R}
    (h : router.Router.set_routes portRoom routeRoom slotRoom rule dev self routes = ok (res, after)) :
    (∃ e, res = .Err e ∧ after = self) ∨
    (res = .Ok () ∧ ∃ t0 t,
      table.Table.prepare_routes portRoom routeRoom { self.table with routes } = ok t0 ∧
      table.Table.find_expiry portRoom routeRoom t0 = ok t ∧
      router.Router.drop_changed portRoom routeRoom slotRoom rule dev { self with table := t } = ok after) := by
  unfold router.Router.set_routes at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break residual =>
    obtain ⟨r1, hr1, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
    cases residual with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at hr1
      exact Or.inl ⟨e, (Library.ok_inj hr1).symm, rfl⟩
    | Ok v => cases v
  | Continue _ =>
    obtain ⟨t0, ht0, h4b⟩ := Library.bind_ok_inv h4
    obtain ⟨t, ht, h5⟩ := Library.bind_ok_inv h4b
    obtain ⟨self1, hdrop, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
    exact Or.inr ⟨rfl, t0, t, ht0, ht, hdrop⟩

theorem advance_post (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    {after : router.Router Ports Routes Slots R}
    (h : router.Router.advance portRoom routeRoom slotRoom rule dev self now = ok after) :
    ∃ b t,
      table.Table.advance portRoom routeRoom self.table now = ok (b, t) ∧
      (b = false → after = { self with table := t }) ∧
      (b = true → ∃ t1,
        table.Table.find_expiry portRoom routeRoom t = ok t1 ∧
        router.Router.drop_changed portRoom routeRoom slotRoom rule dev { self with table := t1 } = ok after) := by
  unfold router.Router.advance at h
  obtain ⟨⟨b, t⟩, hadv, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  refine ⟨b, t, hadv, ?_, ?_⟩
  · intro hb
    rw [hb] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact (Library.ok_inj h1).symm
  · intro hb
    rw [hb] at h1
    simp only [↓reduceIte] at h1
    obtain ⟨t1, ht1, h2⟩ := Library.bind_ok_inv h1
    exact ⟨t1, ht1, h2⟩

end Config

end RouterProofs.Effect.Router
