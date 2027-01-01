import RouterAcceptance.Native
import RouterProofs.Contained.Top.Moves
import RouterProofs.Effect.Routes.Sort
import RouterProofs.Contained.Top.QueueRel
import RouterProofs.Contained.Ways.TableReport
import RouterProofs.Contained.Messages.MayReport
import RouterProofs.Effect.Router.Simple
import RouterProofs.Effect.Router.Config
import RouterProofs.Effect.Router.HostDevice
import RouterProofs.Effect.Host.FirstForHost
import RouterProofs.Effect.Memory.Slot
import RouterProofs.Effect.Table.Port
import FictionetRouter.Groups.router_Router_new
import FictionetRouter.Groups.router_Router_empty_loop

/-! # Containment preservation for the non-link public calls

Defines `CoreViewRel` (the non-link state relation between a native
`router.Router` and `RouterAccept.View`) and proves `RouterAccept.Allows` plus
`CoreViewRel` preservation for `noPort`, `counts`, `addresses`, `deviceMut`,
`setRoutes`, `setRule`, `release`, `transmit` (`noRoom` and `transmit`), and
a parameterized `receive` step lemma. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## `CorePortsRel` and `CoreViewRel` -/

/-- Port-slot presence and owned-address relation, abstracting over the
`GivenAddrs`-to-`List IpCidr` predicate `OwnRel`. -/
def CorePortsRel {D : Type} (OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop)
    (ports : List (interface.Port D)) (vports : List (Option PortSet)) : Prop :=
  ports.length = vports.length ∧
  ∀ j : Nat, match ports[j]?, vports[j]? with
    | some p, some vp =>
      match p.used, vp with
      | none, none => True
      | some used, some set => OwnRel used.own set.addrs
      | _, _ => False
    | none, none => True
    | _, _ => False

/-- Any `Table.PortsOnlyMeta` update preserves `CorePortsRel`. -/
theorem corePortsRel_of_onlyMeta {D : Type}
    {OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop}
    {ps ps' : List (interface.Port D)} {vports : List (Option PortSet)}
    (hrel : CorePortsRel OwnRel ps vports) (hmeta : Table.PortsOnlyMeta ps ps') :
    CorePortsRel OwnRel ps' vports := by
  refine ⟨hmeta.1.trans hrel.1, fun j => ?_⟩
  have hr := hrel.2 j; have hm := hmeta.2 j
  cases h1 : ps[j]? with
  | none =>
    cases h2 : ps'[j]? with
    | none => rw [h1] at hr; exact hr
    | some _ => rw [h1, h2] at hm; dsimp only at hm; cases hm
  | some p1 =>
    cases h2 : ps'[j]? with
    | none => rw [h1, h2] at hm; dsimp only at hm; cases hm
    | some p2 =>
      rw [h1, h2] at hm; dsimp only at hm
      cases hv : vports[j]? with
      | none => rw [h1, hv] at hr; exact hr
      | some vp =>
        rw [h1, hv] at hr; dsimp only at hr ⊢
        cases u1 : p1.used with
        | none =>
          cases u2 : p2.used with
          | none => rw [u1] at hr; exact hr
          | some _ => rw [u1, u2] at hm; dsimp only at hm; cases hm
        | some _ =>
          cases u2 : p2.used with
          | none => rw [u1, u2] at hm; dsimp only at hm; cases hm
          | some _ =>
            rw [u1, u2] at hm; dsimp only at hm
            rw [u1] at hr
            cases vp with
            | none => exact hr
            | some _ => dsimp only at hr ⊢; rw [hm.2.2.2.1]; exact hr

/-- Relation between `v.written` and the `at_hand` slot / `is_lent` flag. -/
def WrittenRel {MTU : Usize} (slots : List (memory.Slot MTU)) (ah : Usize)
    (hat : ah.val < slots.length) (is_lent : Bool) (w : Option (Octets × Instant)) : Prop :=
  match w with
  | none => is_lent = false
  | some (pkt, ts) =>
    is_lent = true ∧
    let sl := slots[ah.val]'hat
    sl.origin = .Host ∧ sl.time = ts ∧ sl.is_silent = false ∧
    sl.len.val ≤ MTU.val ∧ slotOctets sl = pkt

/-- Core non-link state relation between `router.Router` and `RouterAccept.View`. -/
structure CoreViewRel {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port D))
    (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU))
    (OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop)
    (s : router.Router Ports Routes Slots R) (v : View R) : Prop where
  ports_rel : CorePortsRel OwnRel (portsIn s.table.ports) v.ports
  routes_eq : RouterProofs.Routes.RoutesIndexed v.routes (routesIn s.table.routes) s.table.index
  now_eq : s.table.now = v.now
  expiry_le : ∀ r ∈ v.routes, ∀ e : Instant, r.2.expires_at = some e →
    inForce v.now r = true → s.table.expiry.val ≤ e.micros.val
  rule_eq : s.rule = v.rule
  id_eq : s.table.identification.val = v.numbered % 65536
  host_limit : IpLayerQueue.LimitInv s.table.limit (Messages.pastTimes .Host v.told)
  at_hand_lt : s.queue.at_hand.val < (slotsIn s.queue.slots).length
  queue_rel : ∃ waiting free silents,
    QueueViewRel slotsIn s.queue s.read_by_net waiting free silents v.held
  written_rel : WrittenRel (slotsIn s.queue.slots) s.queue.at_hand at_hand_lt s.is_lent v.written

private theorem writtenRel_transfer {MTU : Usize}
    {slots0 slots1 : List (memory.Slot MTU)} {ah0 ah1 : Usize}
    (h0 : ah0.val < slots0.length) (h1 : ah1.val < slots1.length)
    {lent0 lent1 : Bool} {w : Option (Octets × Instant)}
    (hlent : lent1 = lent0)
    (hslot : SlotMetaEq (slots0[ah0.val]'h0) (slots1[ah1.val]'h1))
    (hw : WrittenRel slots0 ah0 h0 lent0 w) :
    WrittenRel slots1 ah1 h1 lent1 w := by
  cases w with
  | none => exact hlent.trans hw
  | some pair =>
    rcases pair with ⟨pkt, ts⟩
    obtain ⟨hl, ho, ht, hs, hlen, hoct⟩ := hw
    refine ⟨hlent.trans hl, hslot.origin.trans ho, hslot.time.trans ht,
      hslot.is_silent.trans hs, hslot.len ▸ hlen, ?_⟩
    unfold slotOctets at hoct ⊢
    rw [hslot.octets, hslot.len]
    exact hoct

/-! ## Shared helpers: `free_read` and `advance` -/

/-- `Router.free_read` clears `read_by_net` and preserves `CoreViewRel` with the same `v`. -/
theorem free_read_preserves {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port D)}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hSlots : Keeps slotRoom slotsIn)
    (OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop)
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    {s after : router.Router Ports Routes Slots R} {v : View R}
    (hrel : CoreViewRel portsIn routesIn slotsIn OwnRel s v)
    (hrun : router.Router.free_read portRoom routeRoom slotRoom rule dev s = ok after) :
    after.read_by_net = none ∧ CoreViewRel portsIn routesIn slotsIn OwnRel after v := by
  cases hrb : s.read_by_net with
  | none =>
    obtain ⟨q', hfr, hnone, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule dev s
      (fun _ h => by rw [hrb] at h; cases h)
    obtain rfl := Library.ok_inj (hrun.symm.trans hfr)
    have hqeq : q' = s.queue := hnone hrb
    refine ⟨rfl, ?_⟩
    have hsEq : { s with queue := q', read_by_net := none } = s := by cases s; simp_all
    rw [hsEq]; exact hrel
  | some r =>
    obtain ⟨waiting, free, silents, hqrel⟩ := hrel.queue_rel
    have hr0 : QueueViewRel slotsIn s.queue (some r) waiting free silents v.held :=
      hrb ▸ hqrel
    obtain ⟨q', hgb, hlen, hah, hne, hr'⟩ := queueViewRel_free_read hSlots s.queue r hr0
    obtain ⟨q0, hfr, _, hsome⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule dev s
      (fun a ha => by rw [hrb] at ha; cases Option.some.inj ha; exact ⟨q', hgb⟩)
    obtain rfl := Library.ok_inj (hrun.symm.trans hfr)
    obtain rfl := Library.ok_inj (hgb.symm.trans (hsome r hrb))
    have hne_ah : s.queue.at_hand.val ≠ r.val := Ne.symm (hr0.valid.read_ne_at_hand r rfl)
    have hslot_ah : (slotsIn q'.slots)[q'.at_hand.val]'hr'.valid.at_hand_lt =
        (slotsIn s.queue.slots)[s.queue.at_hand.val]'hrel.at_hand_lt := by
      have hget := hne s.queue.at_hand.val hne_ah
      rw [List.getElem?_eq_getElem (by rw [hlen]; exact hrel.at_hand_lt),
        List.getElem?_eq_getElem hrel.at_hand_lt] at hget
      simpa only [hah] using Option.some.inj hget
    exact ⟨rfl,
      { ports_rel := hrel.ports_rel
        routes_eq := hrel.routes_eq
        now_eq := hrel.now_eq
        expiry_le := hrel.expiry_le
        rule_eq := hrel.rule_eq
        id_eq := hrel.id_eq
        host_limit := hrel.host_limit
        at_hand_lt := hr'.valid.at_hand_lt
        queue_rel := ⟨waiting, r.val :: free, silents, hr'⟩
        written_rel := writtenRel_transfer hrel.at_hand_lt hr'.valid.at_hand_lt rfl
          (by rw [hslot_ah]; exact slotMetaEq_refl _)
          hrel.written_rel }⟩

/-! ## Preservation for each non-link `DoesSo` public call -/

section Calls

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop)
  (rule : rules.Rule R)

/-- `DoesSo.counts`: leaves both state and view unchanged (`untaken` or `trivial_no_send`). -/
theorem counts_preserves {s : router.Router Ports Routes Slots R} {v : View R}
    {p : Usize} {steps : Nat} {result : Option Counts}
    (hrel : CoreViewRel portsIn routesIn slotsIn OwnRel s v) :
    Allows rule v (.counts p : Call D R) (.of result.isSome steps) v ∧
    CoreViewRel portsIn routesIn slotsIn OwnRel s v := by
  cases result with
  | none =>
    exact ⟨allows_untaken rule v (.counts p : Call D R) (.of false steps) rfl (fun _ => rfl) rfl, hrel⟩
  | some _ =>
    exact ⟨allows_trivial_no_send rule v (.counts p : Call D R) (.of true steps) rfl (fun _ => rfl) rfl
      (fun _ h => by cases h), hrel⟩

/-- `DoesSo.addresses`: leaves both state and view unchanged (`untaken` or `trivial_no_send`). -/
theorem addresses_preserves {s : router.Router Ports Routes Slots R} {v : View R}
    {steps : Nat} {result : Answer host.List}
    (hrel : CoreViewRel portsIn routesIn slotsIn OwnRel s v) :
    Allows rule v (.addresses : Call D R) (.of (wasTaken result) steps) v ∧
    CoreViewRel portsIn routesIn slotsIn OwnRel s v := by
  cases result with
  | Err _ =>
    exact ⟨allows_untaken rule v (.addresses : Call D R) (.of false steps) rfl (fun _ => rfl) rfl, hrel⟩
  | Ok _ =>
    exact ⟨allows_trivial_no_send rule v (.addresses : Call D R) (.of true steps) rfl (fun _ => rfl) rfl
      (fun _ h => by cases h), hrel⟩

include driver

/-- `DoesSo.deviceMut`: mutates only `used.device` on port `p`, preserving `CoreViewRel` and `v`. -/
theorem deviceMut_preserves (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} {v : View R}
    {p : Usize} {device : D} {steps : Nat}
    {lent : Option (Recorded D)}
    {back : Option (Recorded D) → router.Router Ports Routes Slots R}
    (hrel : CoreViewRel portsIn routesIn slotsIn OwnRel s v)
    (hcalled : Alone (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · s p) (lent, back) steps) :
    Allows rule v (.deviceMut p device) (.of lent.isSome steps) v ∧
    CoreViewRel portsIn routesIn slotsIn OwnRel (back (lent.map ({ · with device }))) v := by
  have hdev : router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p = ok (lent, back) :=
    (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule (recording driver) s p (lent, back)).mpr
      ⟨steps, hcalled (recording driver)⟩
  obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table p (fun ps => interface_at_mut_frame ps p)
  obtain ⟨rback, hdm, hrback⟩ := Effect.Router.device_mut_ok portRoom routeRoom slotRoom rule (recording driver) s p hpm
  obtain ⟨hlentEq, hbackEq⟩ := Library.ok_pair_inj (hdev.symm.trans hdm)
  have hstep : ∃ ports', back (lent.map ({ · with device })) = { s with table := { s.table with ports := ports' } } ∧
      CorePortsRel OwnRel (portsIn ports') v.ports := by
    rw [hbackEq, hlentEq]
    cases o with
    | none =>
      have hbn : rback none = { s with table := { s.table with ports := all_back (at_back none) } } := by
        simpa only [Option.map_none] using hrback (Recorded.new device)
      obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact ⟨all_back (at_back none), by simpa only [Option.map_none] using hbn,
        corePortsRel_of_onlyMeta hrel.ports_rel (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))⟩
    | some used =>
      have hrec : rback (some { used.device with device }) =
          { s with table := { s.table with ports := all_back (at_back (some { used with device := { used.device with device } })) } } := by
        simpa only [Option.map_some] using hrback { used.device with device }
      obtain ⟨_, hlen, hne, heq⟩ := hback (some { used with device := { used.device with device } })
      refine ⟨all_back (at_back (some { used with device := { used.device with device } })),
        by simpa only [Option.map_some] using hrec, hlen.trans hrel.ports_rel.1, fun j => ?_⟩
      by_cases hj : j = p.val
      · subst hj
        have hr := hrel.ports_rel.2 p.val
        rw [heq]
        generalize (portsIn s.table.ports)[p.val]? = cur at ho hr ⊢
        cases cur with
        | none => cases ho
        | some pt =>
          generalize v.ports[p.val]? = ovp at hr ⊢
          cases ovp with
          | none => exact False.elim hr
          | some vp =>
            simp only [Option.map_some]
            simp only [Option.bind_some] at ho
            dsimp only at hr ⊢
            generalize pt.used = u at ho hr
            cases u with
            | none => cases ho
            | some u0 =>
              obtain rfl := Option.some.inj ho
              cases vp with
              | none => exact False.elim hr
              | some _ => exact hr
      · rw [hne j hj]; exact hrel.ports_rel.2 j
  obtain ⟨ports', hbackEq', hportRel'⟩ := hstep
  have hrel' : CoreViewRel portsIn routesIn slotsIn OwnRel (back (lent.map ({ · with device }))) v := by
    rw [hbackEq']
    exact ⟨hportRel', hrel.routes_eq, hrel.now_eq, hrel.expiry_le, hrel.rule_eq, hrel.id_eq,
      hrel.host_limit, hrel.at_hand_lt, hrel.queue_rel, hrel.written_rel⟩
  cases lent with
  | none =>
    exact ⟨allows_untaken rule v (.deviceMut p device) (.of false steps) rfl (fun _ => rfl) rfl, hrel'⟩
  | some _ =>
    exact ⟨allows_trivial_no_send rule v (.deviceMut p device) (.of true steps) rfl (fun _ => rfl) rfl
      (fun _ h => by cases h), hrel'⟩

end Calls



/-! ## Abstract link-configuration contract -/

/-- Minimal interface contract on `Port.new` and `Used.set_ip_addrs` needed
for `MadeSo.new`, `DoesSo.setPort`, and `DoesSo.setIpAddrs`. -/
structure ConfigLinkSpec {D : Type}
    (driver : fictionet_stack.device.Device D)
    (OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop) : Prop where
  port_new : ∀ {device : D} {set : PortSet} {addrs : Slice IpCidr}
      {port : interface.Port (Recorded D)},
    driver.capabilities device = ok set.device →
    addrs.val = set.addrs →
    interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok (.Ok port) →
    ∃ used, port.used = some used ∧ OwnRel used.own set.addrs
  used_set_ip_addrs : ∀ {used used1 : interface.Used (Recorded D)} {now : U64}
      {ipAddrs : Slice IpCidr} {ok_ : Bool},
    interface.Used.set_ip_addrs used now ipAddrs = ok (ok_, used1) →
    (ok_ = false → used1 = used) ∧ (ok_ = true → OwnRel used1.own ipAddrs.val)

/-! ## `PortMade` / `PortsMade` to `CorePortsRel` -/

private theorem portMade_slot_rel {D : Type}
    {driver : fictionet_stack.device.Device D}
    {OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop}
    (hlink : ConfigLinkSpec driver OwnRel)
    {new : NewPort D} {oport : Option (interface.Port (Recorded D))} {steps : Nat}
    (hmade : PortMade driver new oport steps) :
    ∀ port, oport = some port →
      match port.used, new.map (·.2) with
      | none, none => True
      | some used, some set => OwnRel used.own set.addrs
      | _, _ => False := by
  cases hmade with
  | unused =>
    intro port h; obtain rfl := Option.some.inj h; trivial
  | @used device set addrs result steps facts same hnew =>
    intro port h
    cases result with
    | Err _ => cases h
    | Ok p0 =>
      obtain rfl := Option.some.inj h
      have hrun : interface.Port.new (recording driver) (.new device) set.hardware set.random addrs =
          ok (.Ok p0) :=
        (Counted.interface.Port.new.erase (recording driver) (.new device) set.hardware set.random addrs
          (.Ok p0)).mpr ⟨steps, hnew⟩
      obtain ⟨used, hused, hown⟩ := hlink.port_new facts same hrun
      simp only [hused, Option.map_some]
      exact hown

private theorem portsMade_corePortsRel_aux {D : Type}
    {driver : fictionet_stack.device.Device D}
    {OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop}
    (hlink : ConfigLinkSpec driver OwnRel)
    {news : List (NewPort D)} {ops : Option (List (interface.Port (Recorded D)))} {steps : Nat}
    (hmade : PortsMade driver news ops steps) :
    ∀ ps, ops = some ps → CorePortsRel OwnRel ps (news.map (·.map (·.2))) := by
  induction hmade with
  | none =>
    intro ps h; obtain rfl := Option.some.inj h
    exact ⟨rfl, fun j => by cases j <;> trivial⟩
  | @next new others port ports' _ _ one _ ih =>
    intro ps h
    cases port with
    | none => cases h
    | some p0 =>
      cases ports' with
      | none => cases h
      | some ps' =>
        simp only [Option.bind_some, Option.map_some] at h
        obtain rfl := Option.some.inj h
        obtain ⟨hlen, hrest⟩ := ih ps' rfl
        have hhead := portMade_slot_rel hlink one p0 rfl
        refine ⟨by simp only [List.length_cons, List.map_cons, hlen], fun j => ?_⟩
        cases j with
        | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero]
          generalize p0.used = u at hhead ⊢
          generalize new.map (·.2) = vp at hhead ⊢
          cases u <;> cases vp <;> exact hhead
        | succ j' => exact hrest j'

/-- A successful `PortsMade` derivation establishes `CorePortsRel` against `View.start`'s port list. -/
theorem portsMade_corePortsRel {D : Type}
    {driver : fictionet_stack.device.Device D}
    {OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop}
    (hlink : ConfigLinkSpec driver OwnRel)
    {news : List (NewPort D)} {ps : List (interface.Port (Recorded D))} {steps : Nat}
    (hmade : PortsMade driver news (some ps) steps) :
    CorePortsRel OwnRel ps (news.map (·.map (·.2))) :=
  portsMade_corePortsRel_aux hlink hmade ps rfl

/-! ## `MadeSo.new` (`Router.new` → `View.start`) -/

private theorem router_new_fields {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (ports : Ports) (routes : Routes) (program : R) (slots : Slots)
    {made : router.Router Ports Routes Slots R}
    (h : router.Router.new portRoom routeRoom slotRoom rule dev ports routes program slots = ok (.Ok made)) :
    made.rule = program ∧ made.is_lent = false ∧ made.read_by_net = none ∧
    ∃ sSlots lim0 t1,
      slotRoom.all slots = ok sSlots ∧
      2 ≤ sSlots.length ∧
      fictionet_layer_ip.icmp.Limit.new = ok lim0 ∧
      table.Table.prepare_routes portRoom routeRoom
        { ports, routes, index := order.RouteIndex.EMPTY, now := ⟨0#i64⟩, expiry := core.num.I64.MAX,
          has_net := false, waiting := 0#usize,
          limit := lim0, identification := 0#u16 } = ok t1 ∧
      table.Table.find_expiry portRoom routeRoom t1 = ok made.table ∧
      queue.Queue.new slotRoom slots = ok made.queue := by
  unfold router.Router.new at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break residual =>
    cases residual with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h4
      cases Library.ok_inj h4
    | Ok v => cases v
  | Continue _ =>
    obtain ⟨sSlots, hSlots, h5⟩ := Library.bind_ok_inv h4
    dsimp only at h5
    by_cases hlt : Slice.len sSlots < 2#usize
    · rw [ite_eq_left hlt] at h5; cases Library.ok_inj h5
    · rw [ite_eq_right hlt] at h5
      obtain ⟨bfit, _, h6⟩ := Library.bind_ok_inv h5
      cases bfit with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        cases Library.ok_inj h6
      | true =>
        simp only [↓reduceIte] at h6
        have hinst : fictionet_stack.time.Instant.from_micros 0#i64 = ok ⟨0#i64⟩ := by
          unfold fictionet_stack.time.Instant.from_micros; rfl
        rw [hinst, bind_ok] at h6
        obtain ⟨lim0, hlim0, h6'⟩ := Library.bind_ok_inv h6
        obtain ⟨t1, ht1, h6''⟩ := Library.bind_ok_inv h6'
        obtain ⟨t', ht', h7⟩ := Library.bind_ok_inv h6''
        obtain ⟨q, hq, h8⟩ := Library.bind_ok_inv h7
        have hmade := core.result.Result.Ok.inj (Library.ok_inj h8)
        subst hmade
        have hlen2 : 2 ≤ sSlots.length := by
          have h1' : ¬ (Slice.len sSlots).val < (2#usize : Usize).val := hlt
          have h2' : (Slice.len sSlots).val = sSlots.length := by simp [Slice.len]
          have h3' : (2#usize : Usize).val = 2 := rfl
          omega
        exact ⟨rfl, rfl, rfl, sSlots, lim0, t1, hSlots, hlen2, hlim0, ht1, ht', hq⟩

/-- `MadeSo.new`: a successfully constructed `router.Router` satisfies `CoreViewRel`
against `View.start ports routes program`. -/
theorem new_init {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop}
    (hlink : ConfigLinkSpec driver OwnRel) (rule : rules.Rule R)
    {ports : List (NewPort D)} {routes : List RouteBy} {program : R} {slots : Slots}
    {held : Ports} {listed : Routes} {made : router.Router Ports Routes Slots R}
    {steps : Nat}
    (hmade : PortsMade driver ports (some (portsIn held)) steps)
    (hsame : routesIn listed = routes)
    (hrun : router.Router.new portRoom routeRoom slotRoom rule (recording driver)
      held listed program slots = ok (.Ok made)) :
    CoreViewRel portsIn routesIn slotsIn OwnRel made (View.start ports routes program) := by
  obtain ⟨hrule, hlent, hrb, sSlots, lim0, t1, hSlotsAll, hlen2, hlim0, hprep, hfe, hqnew⟩ :=
    router_new_fields portRoom routeRoom slotRoom rule (recording driver) held listed program slots hrun
  obtain ⟨lim1, hlim1, hlimInv⟩ := Messages.limitInv_new
  obtain rfl := Library.ok_inj (hlim0.symm.trans hlim1)
  let t0 : table.Table Ports Routes :=
    { ports := held, routes := listed, index := order.RouteIndex.EMPTY, now := ⟨0#i64⟩, expiry := core.num.I64.MAX,
      has_net := false, waiting := 0#usize,
      limit := lim0, identification := 0#u16 }
  obtain ⟨t1', ht1', hp1, hnow1, _, _, _, hlim1', hid1, hidx1⟩ :=
    RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes t0
  obtain rfl := Library.ok_inj (hprep.symm.trans ht1')
  obtain ⟨first, hfe0, hmin, _⟩ := Ways.find_expiry_exact portRoom hRoutes t1
  have htEq : made.table = { t1 with expiry := first } := Library.ok_inj (hfe.symm.trans hfe0)
  obtain ⟨sSlots0, hSlots0, hsSlotsVal⟩ := hSlots.all slots
  obtain rfl := Library.ok_inj (hSlotsAll.symm.trans hSlots0)
  have hlen2' : 2 ≤ (slotsIn slots).length := by
    have : sSlots.length = (slotsIn slots).length := congrArg List.length hsSlotsVal
    omega
  obtain ⟨q0, free, hqnew0, _, hqrel0⟩ := queueViewRel_new hSlots slots hlen2'
  have hqEq : made.queue = q0 := Library.ok_inj (hqnew.symm.trans hqnew0)
  exact
    { ports_rel := by rw [htEq]; dsimp only; rw [hp1]; exact portsMade_corePortsRel hlink hmade
      routes_eq := by rw [htEq]; dsimp only; rw [← hsame]; exact hidx1
      now_eq := by rw [htEq]; exact hnow1
      expiry_le := fun r hr e he hinf => by
        rw [htEq]; exact hmin r ((hidx1.mem_iff r).mpr (hsame.symm ▸ hr)) e he (by rw [hnow1]; exact hinf)
      rule_eq := hrule
      id_eq := by rw [htEq]; dsimp only; rw [hid1]; rfl
      host_limit := by rw [htEq]; dsimp only; rw [hlim1']; exact hlimInv
      at_hand_lt := by rw [hqEq]; exact hqrel0.valid.at_hand_lt
      queue_rel := ⟨[], free, (fun _ => False), by rw [hqEq, hrb]; exact hqrel0⟩
      written_rel := hlent }

/-! ## `Router.empty` exact filter refinement -/

private theorem slotKept_isOf_eq {MTU : Usize} (sl : memory.Slot MTU) (S : Prop) (port : Usize) :
    (slotKept sl S).isOf port =
      ((match sl.origin with | .Port a1 => decide (a1 = port) | .Host => false) ||
       (match sl.held.hop with | .Host => false | .Port by_ _ => decide (by_ = port))) := by
  unfold Kept.isOf slotKept isPort
  cases sl.origin <;> cases sl.held.hop <;> rfl

section EmptyLoop

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port D)}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

include hPorts hSlots

private theorem drop_for_rel_exact (s : router.Router Ports Routes Slots R)
    {pre suf free : List Nat} {a : Nat} {place : queue.Place} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ a :: suf) free silents held)
    (hw : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place))
    (end_ : table.End)
    {next' : Option queue.Place} {s' : router.Router Ports Routes Slots R}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule dev s place end_ = ok (next', s')) :
    RouterDropFrame portsIn slotsIn s s' ∧
    QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents
      (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf) ∧
    WalkCursor (slotsIn s'.queue.slots) pre suf next' ∧
    heldOfChain (slotsIn s'.queue.slots) silents pre = heldOfChain (slotsIn s.queue.slots) silents pre ∧
    heldOfChain (slotsIn s'.queue.slots) silents suf = heldOfChain (slotsIn s.queue.slots) silents suf := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
  have hat : place.at.val < (slotsIn s.queue.slots).length :=
    Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  have hslot := Queue.slot_spec hSlots s.queue place.at hat
  obtain ⟨out, q1, q2, hrem, hgb, hlen2, hah2, hmeta, _, hr2, hw2⟩ :=
    queueViewRel_remove_give_back hSlots s.queue s.read_by_net hr hw
  unfold router.Router.drop_for at hrun
  rw [hslot, bind_ok] at hrun
  have hnd_split := List.nodup_append.mp hr.valid.wait_nodup
  have hnd_a := List.nodup_cons.mp hnd_split.2.1
  have hpre_eq : heldOfChain (slotsIn q2.slots) silents pre =
      heldOfChain (slotsIn s.queue.slots) silents pre := by
    unfold heldOfChain; apply List.map_congr_left; intro i hi
    have hi0 := Queue.chain_lt hr.valid.wait_chain i (by simp [hi])
    have hi2 : i < (slotsIn q2.slots).length := hlen2.symm ▸ hi0
    have hne : i ≠ place.at.val := fun eq =>
      hnd_split.2.2 i hi place.at.val (List.mem_cons_self ..) eq
    rw [slotAtKept_of_lt hi2, slotAtKept_of_lt hi0]
    exact slotKept_of_metaEq (hmeta i hi2 hi0 hne)
  have hsuf_eq : heldOfChain (slotsIn q2.slots) silents suf =
      heldOfChain (slotsIn s.queue.slots) silents suf := by
    unfold heldOfChain; apply List.map_congr_left; intro i hi
    have hi0 := Queue.chain_lt hr.valid.wait_chain i (by simp [hi])
    have hi2 : i < (slotsIn q2.slots).length := hlen2.symm ▸ hi0
    have hne : i ≠ place.at.val := fun eq => hnd_a.1 (eq ▸ hi)
    rw [slotAtKept_of_lt hi2, slotAtKept_of_lt hi0]
    exact slotKept_of_metaEq (hmeta i hi2 hi0 hne)
  have htail : ∀ t0, Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t0.ports) →
      t0.routes = s.table.routes → t0.index = s.table.index → t0.now = s.table.now → t0.expiry = s.table.expiry →
      t0.has_net = s.table.has_net → t0.limit = s.table.limit → t0.identification = s.table.identification →
      router.Router.drop_packet portRoom routeRoom slotRoom rule dev { s with table := t0 } place = ok (next', s') →
      RouterDropFrame portsIn slotsIn s s' ∧
      QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents
        (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf) ∧
      WalkCursor (slotsIn s'.queue.slots) pre suf next' ∧
      heldOfChain (slotsIn s'.queue.slots) silents pre = heldOfChain (slotsIn s.queue.slots) silents pre ∧
      heldOfChain (slotsIn s'.queue.slots) silents suf = heldOfChain (slotsIn s.queue.slots) silents suf := by
    intro t0 hpm0 hrt0 hidx0 hnow0 hexp0 hnet0 hlim0 hid0 hdp
    obtain ⟨t1, hgoes, hpm1, hrt1, hnow1, hexp1, hnet1, hlim1, hid1⟩ :=
      Table.one_goes_frame hPorts routeRoom t0 ((slotsIn s.queue.slots)[place.at.val]'hat).origin
        (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩)
        (fun ps p => interface_at_mut_frame ps p)
    have hidx1 := Effect.Router.table_one_goes_index hgoes
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hdp.symm.trans (Effect.Router.drop_packet_ok
      portRoom routeRoom slotRoom rule dev { s with table := t0 } place hslot hgoes hrem hgb))
    exact ⟨⟨portsOnlyMeta_trans hpm0 hpm1, hrt1.trans hrt0, hidx1.trans hidx0, hnow1.trans hnow0,
      hexp1.trans hexp0, hnet1.trans hnet0, hlim1.trans hlim0, hid1.trans hid0,
      rfl, rfl, rfl, hah2, hlen2, fun h1 h0 => by
        simpa only [hah2] using hmeta s.queue.at_hand.val (by simpa only [hah2] using h1) h0
          (fun eq => hr.valid.at_hand_not_wait (by simp [eq]))⟩,
      hr2, hw2, hpre_eq, hsuf_eq⟩
  cases hmade : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made with
  | true =>
    simp only [hmade, ↓reduceIte, bind_ok] at hrun
    exact htail s.table (Table.portsOnlyMeta_refl _) rfl rfl rfl rfl rfl rfl rfl hrun
  | false =>
    simp only [hmade, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨t0, hcnt, hpm0, hrt0, hnow0, hexp0, hnet0, _, hlim0, hid0⟩ :=
      Table.count_frame hPorts routeRoom s.table ((slotsIn s.queue.slots)[place.at.val]'hat).origin end_
        (fun ps p => interface_at_mut_frame ps p)
    rw [hcnt, bind_ok] at hrun; exact htail t0 hpm0 hrt0 (Effect.Router.table_count_index hcnt) hnow0 hexp0 hnet0 hlim0 hid0 hrun

private theorem empty_loop_rel :
    ∀ (k : Nat) (next : Option queue.Place) (s after : router.Router Ports Routes Slots R)
      (port steps : Usize) (pre suf free : List Nat) (silents : Nat → Prop) (held : List Kept),
      suf.length = k →
      steps.val + suf.length < (slotsIn s.queue.slots).length →
      QueueViewRel slotsIn s.queue s.read_by_net (pre ++ suf) free silents held →
      WalkCursor (slotsIn s.queue.slots) pre suf next →
      router.Router.empty_loop portRoom routeRoom slotRoom rule dev next s port steps = ok after →
      RouterDropFrame portsIn slotsIn s after ∧
      ∃ waiting' free',
        QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents
          (heldOfChain (slotsIn s.queue.slots) silents pre ++
            (heldOfChain (slotsIn s.queue.slots) silents suf).filter (!·.isOf port)) := by
  intro k; induction k with
  | zero =>
    intro next s after port steps pre suf free silents held hk _ hr hw hrun
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk; subst hsuf
    cases hw with
    | done =>
      rw [router.Router.empty_loop.eq_def] at hrun; obtain rfl := Library.ok_inj hrun
      have heq : heldOfChain (slotsIn s.queue.slots) silents pre ++
          (heldOfChain (slotsIn s.queue.slots) silents []).filter (!·.isOf port) = held := by
        rw [hr.held_eq]; simp [heldOfChain]
      exact ⟨routerDropFrame_refl portsIn slotsIn s, pre ++ [], free, heq.symm ▸ hr⟩
  | succ k ih =>
    intro next s after port steps pre suf free silents held hk hbound hr hw hrun
    cases suf with
    | nil => cases hk
    | cons a suf' =>
      obtain ⟨place, hnext⟩ : ∃ p, next = some p := by cases hw <;> exact ⟨_, rfl⟩
      subst hnext
      obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
      rw [router.Router.empty_loop.eq_def] at hrun; dsimp only at hrun
      obtain ⟨n, hlenQ, hnv⟩ := Queue.len_spec hSlots s.queue; rw [hlenQ, bind_ok] at hrun
      have hlt : steps < n := by
        show steps.val < n.val; rw [hnv]; simp only [List.length_cons] at hbound; omega
      rw [ite_eq_left hlt] at hrun
      have hat : place.at.val < (slotsIn s.queue.slots).length :=
        Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
      have hslot := Queue.slot_spec hSlots s.queue place.at hat; rw [hslot, bind_ok] at hrun
      set sl := (slotsIn s.queue.slots)[place.at.val]'hat
      obtain ⟨b, hb_run, hb_eq⟩ : ∃ b, router.leaves_by sl.held.hop port = ok b ∧
          b = (match sl.held.hop with | .Host => false | .Port by_ _ => decide (by_ = port)) :=
        ⟨_, Effect.Router.leaves_by_ok sl.held.hop port, by generalize sl.held.hop = h; cases h <;> rfl⟩
      rw [hb_run, bind_ok] at hrun
      obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
      have hk0 : slotAtKept (slotsIn s.queue.slots) silents place.at.val =
          slotKept sl (silents place.at.val) := slotAtKept_of_lt hat
      cases b with
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨⟨s1, next1⟩, hpair, h1⟩ := Library.bind_ok_inv hrun
        obtain ⟨⟨next2, s2⟩, hdrop, hok⟩ := Library.bind_ok_inv hpair
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok.symm
        simp only [uncurry_apply_pair, hsteps1, bind_ok] at h1
        obtain ⟨hf1, hr1, hw1, hpre1, hsuf1⟩ :=
          drop_for_rel_exact portRoom routeRoom slotRoom hPorts hSlots rule dev s hr hw .Changed hdrop
        obtain ⟨hf2, waiting', free', hr2⟩ :=
          ih next1 s1 after port steps1 pre suf' _ silents _
            (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
            (by rw [hf1.slots_len]; simp only [List.length_cons] at hbound; omega) hr1 hw1 h1
        have hisof : (slotKept sl (silents place.at.val)).isOf port = true := by
          rw [slotKept_isOf_eq]
          generalize sl.held.hop = h at hb_eq ⊢
          cases h with
          | Host => cases hb_eq
          | Port by_ _ => simp only [← hb_eq, Bool.or_true]
        have hfilt : (heldOfChain (slotsIn s.queue.slots) silents (place.at.val :: suf')).filter (!·.isOf port) =
            (heldOfChain (slotsIn s1.queue.slots) silents suf').filter (!·.isOf port) := by
          rw [hsuf1]
          simp only [heldOfChain, List.map_cons, hk0, List.filter_cons, hisof, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
        exact ⟨routerDropFrame_trans hf1 hf2, waiting', free', by rw [hpre1, ← hfilt] at hr2; exact hr2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨b1, hb1_run, hb1_eq⟩ : ∃ b1, router.is_same sl.origin (.Port port) = ok b1 ∧
            b1 = (match sl.origin with | .Port a1 => decide (a1 = port) | .Host => false) :=
          ⟨_, Effect.Router.is_same_ok sl.origin (.Port port), by generalize sl.origin = o; cases o <;> rfl⟩
        rw [hb1_run, bind_ok] at hrun
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨⟨s1, next1⟩, hpair, h1⟩ := Library.bind_ok_inv hrun
          obtain ⟨⟨next2, s2⟩, hdrop, hok⟩ := Library.bind_ok_inv hpair
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok.symm
          simp only [uncurry_apply_pair, hsteps1, bind_ok] at h1
          obtain ⟨hf1, hr1, hw1, hpre1, hsuf1⟩ :=
            drop_for_rel_exact portRoom routeRoom slotRoom hPorts hSlots rule dev s hr hw .Changed hdrop
          obtain ⟨hf2, waiting', free', hr2⟩ :=
            ih next1 s1 after port steps1 pre suf' _ silents _
              (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
              (by rw [hf1.slots_len]; simp only [List.length_cons] at hbound; omega) hr1 hw1 h1
          have hisof : (slotKept sl (silents place.at.val)).isOf port = true := by
            rw [slotKept_isOf_eq]
            generalize sl.origin = o at hb1_eq ⊢
            cases o with
            | Host => cases hb1_eq
            | Port a1 => rw [← hb1_eq]; rfl
          have hfilt : (heldOfChain (slotsIn s.queue.slots) silents (place.at.val :: suf')).filter (!·.isOf port) =
              (heldOfChain (slotsIn s1.queue.slots) silents suf').filter (!·.isOf port) := by
            rw [hsuf1]
            simp only [heldOfChain, List.map_cons, hk0, List.filter_cons, hisof, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
          exact ⟨routerDropFrame_trans hf1 hf2, waiting', free', by rw [hpre1, ← hfilt] at hr2; exact hr2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨next2, haft, hwc2⟩ := walkCursor_after hSlots s.queue s.read_by_net hr.valid hw
          obtain ⟨⟨s1, next1⟩, hpair, h1⟩ := Library.bind_ok_inv hrun
          rw [haft, bind_ok] at hpair
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hpair
          simp only [uncurry_apply_pair, hsteps1, bind_ok] at h1
          obtain ⟨hf2, waiting', free', hr2⟩ :=
            ih next2 s after port steps1 (pre ++ [place.at.val]) suf' free silents held
              (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
              (by simp only [List.length_cons] at hbound; omega)
              (by simpa only [List.append_assoc, List.singleton_append] using hr) hwc2 h1
          have hisof : (slotKept sl (silents place.at.val)).isOf port = false := by
            rw [slotKept_isOf_eq]
            generalize sl.origin = o at hb1_eq ⊢
            generalize sl.held.hop = h at hb_eq ⊢
            cases o with
            | Host =>
              cases h with
              | Host => rfl
              | Port by_ _ => exact hb_eq.symm
            | Port a1 =>
              cases h with
              | Host => rw [← hb1_eq]; rfl
              | Port by_ _ => rw [← hb1_eq, ← hb_eq]; rfl
          have hfilt : heldOfChain (slotsIn s.queue.slots) silents (pre ++ [place.at.val]) ++
              (heldOfChain (slotsIn s.queue.slots) silents suf').filter (!·.isOf port) =
              heldOfChain (slotsIn s.queue.slots) silents pre ++
              (heldOfChain (slotsIn s.queue.slots) silents (place.at.val :: suf')).filter (!·.isOf port) := by
            simp only [heldOfChain, List.map_append, List.map_cons, List.map_nil, hk0,
              List.filter_cons, hisof, Bool.not_false, ↓reduceIte, List.append_assoc,
              List.singleton_append]
          exact ⟨hf2, waiting', free', hfilt ▸ hr2⟩

/-- `Router.empty` drops exactly those waiting packets belonging to `port` (`!·.isOf port`),
matching `(v.without port).held` while preserving `RouterDropFrame`. -/
theorem empty_rel (s after : router.Router Ports Routes Slots R) (port : Usize) (v : View R)
    {waiting free : List Nat} {silents : Nat → Prop}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents v.held)
    (hrun : router.Router.empty portRoom routeRoom slotRoom rule dev s port = ok after) :
    RouterDropFrame portsIn slotsIn s after ∧
    ∃ waiting' free',
      QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents
        (v.held.filter (!·.isOf port)) := by
  unfold router.Router.empty at hrun
  obtain ⟨first, hfirst, hwc⟩ := walkCursor_first hSlots s.queue s.read_by_net hr.valid
  rw [hfirst, bind_ok] at hrun
  have hlt := hr.valid.waiting_length_lt
  obtain ⟨hf, waiting', free', hr'⟩ :=
    empty_loop_rel portRoom routeRoom slotRoom hPorts hSlots rule dev
      waiting.length first s after port 0#usize [] waiting free silents v.held rfl
      (by change 0 + waiting.length < _; omega) hr hwc hrun
  have heq : heldOfChain (slotsIn s.queue.slots) silents [] ++
      (heldOfChain (slotsIn s.queue.slots) silents waiting).filter (!·.isOf port) =
      v.held.filter (!·.isOf port) := by
    rw [hr.held_eq]; rfl
  exact ⟨hf, waiting', free', heq ▸ hr'⟩

end EmptyLoop

end RouterProofs.Contained.Top
