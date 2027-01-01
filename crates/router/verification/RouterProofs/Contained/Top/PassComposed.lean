import RouterProofs.Contained.Top.PassSendHelpers
import RouterProofs.Contained.Messages.Echo
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_send

/-! # Composed containment for packet passing, redirects, echo replies, and host send

Composes `Pass.lean`, `SendFrom.lean`, `Echo.lean`, and `Link/Contract.lean` to prove
containment refinement for `Router.{may_go, go, leave, send_made, pass_made,
leave_and_tell, pass}` and `Device.send`, constructing `PollSteps.SendWaitingContract`.
All non-discharged obligations are isolated explicitly in `PassEnv`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## 1. `GoesAndWaitsReady`, `PassStateRel`, `PassQuietStep`, and `PassEnv` -/

section PassRelations

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
  {LinkInv : RouterLinkInv} {rule : rules.Rule R}

/-- `PollStateRel` generalized with `extra` packets at the tail of `v.held` (`v.held = held_q ++ extra`). -/
structure PassStateRel (portsIn : Ports → List (interface.Port (Recorded D)))
    (routesIn : Routes → List RouteBy) (slotsIn : Slots → List (memory.Slot MTU))
    (LinkInv : RouterLinkInv) (s : router.Router Ports Routes Slots R) (v : View R) (extra : List Kept) : Prop where
  ports_rel : CorePortsRel PollOwnRel (portsIn s.table.ports) v.ports
  routes_eq : RouterProofs.Routes.RoutesIndexed v.routes (routesIn s.table.routes) s.table.index
  now_eq : s.table.now = v.now
  expiry_le : ∀ r ∈ v.routes, ∀ e : Instant, r.2.expires_at = some e → inForce v.now r = true → s.table.expiry.val ≤ e.micros.val
  rule_eq : s.rule = v.rule
  id_eq : s.table.identification.val = v.numbered % 65536
  host_limit : IpLayerQueue.LimitInv s.table.limit (Messages.pastTimes .Host v.told)
  at_hand_lt : s.queue.at_hand.val < (slotsIn s.queue.slots).length
  queue_rel : ∃ waiting free silents held_q,
    QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q ∧ v.held = held_q ++ extra
  written_rel : WrittenRel (slotsIn s.queue.slots) s.queue.at_hand at_hand_lt s.is_lent v.written
  links : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn s.table.ports) v
  lookups_nodup : (v.lookups.map Lookup.hop).Nodup
  now_nonneg : 0 ≤ v.now.micros.val
  ports_v4_unicast : PollPortsV4Unicast v
  port_limits : PollPortLimits (portsIn s.table.ports) s.table.limit v.now v.told
  goes_waits : GoesAndWaitsReady v
  slots_base_ready : PollSlotsBaseReady v

/-- Quiet transition ending in `PassStateRel ... s' v' extra'`. -/
structure PassQuietStep (rule : rules.Rule R) (portsIn : Ports → List (interface.Port (Recorded D)))
    (routesIn : Routes → List RouteBy) (slotsIn : Slots → List (memory.Slot MTU)) (LinkInv : RouterLinkInv)
    (s s' : router.Router Ports Routes Slots R) (v v' : View R) (extra' : List Kept) (sent : List Sent) : Prop where
  rel : PassStateRel portsIn routesIn slotsIn LinkInv s' v' extra'
  moves : Moves rule v sent v'
  no_hand : handedOver sent = []
  coming_eq : v'.coming = v.coming
  came_eq : ∀ p : Nat, (recordAt (portsIn s'.table.ports) p).1 = (recordAt (portsIn s.table.ports) p).1
  went_eq : ∀ p : Nat, (recordAt (portsIn s'.table.ports) p).2 = (recordAt (portsIn s.table.ports) p).2 ++ framesBy p sent

/-- Precondition shared by `Router.leave` and `Router.leave_and_tell` on a routed packet. -/
def LeaveReady (v : View R) (k : Kept) (held : memory.Held) : Prop :=
  k.made = false ∧ Whole k.octets ∧ k.stage = .goes (Packets.addrOctets held.stop) held.found held.hop ∧
  held = { is_made := k.made, stop := held.stop, found := held.found, hop := held.hop, sent := 0#usize, is_asked := false } ∧
  (∀ port ip, held.hop = .Port port ip →
    (∃ mtu, v.GoesBy k port.val mtu ∧ (k.octets.length ≤ mtu ∨ (IsV4 k.octets ∧ pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets mtu))) ∧
    (octetsOf ip).length = (source k.octets).length ∧
    (k.Passes → StaysOnLink k held.hop ∧ (if IsV4 k.octets then 2 ≤ byte k.octets 8 else 2 ≤ byte k.octets 7))) ∧
  (IsV4 k.octets →
    (∀ hdr : Slice U8, hdr.val = k.octets.take (headerLength k.octets) → Effect.Options.OptionsOk hdr) ∧
    Packets.NoDupOnce (part k.octets 20 (headerLength k.octets - 20)))

theorem pollStateRel_to_pass_nil {s : router.Router Ports Routes Slots R} {v : View R}
    (h : PollStateRel portsIn routesIn slotsIn LinkInv s v) : PassStateRel portsIn routesIn slotsIn LinkInv s v [] := by
  obtain ⟨w, f, sil, hq⟩ := h.core.queue_rel
  refine ⟨h.core.ports_rel, h.core.routes_eq, h.core.now_eq, h.core.expiry_le, h.core.rule_eq, h.core.id_eq,
    h.core.host_limit, h.core.at_hand_lt, ⟨w, f, sil, v.held, hq, (List.append_nil _).symm⟩, h.core.written_rel,
    h.links, h.lookups_nodup, h.now_nonneg, h.ports_v4_unicast, h.port_limits, fun k hk => ⟨?_, h.waiting_ready k hk⟩, h.slots_base_ready⟩
  intro _ _ _ hst; rw [hq.held_eq] at hk; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  rw [slotAtKept_of_lt (Queue.chain_lt hq.valid.wait_chain i hi)] at hst; cases hst
theorem passStateRel_nil_to_poll {s : router.Router Ports Routes Slots R} {v : View R}
    (h : PassStateRel portsIn routesIn slotsIn LinkInv s v []) : PollStateRel portsIn routesIn slotsIn LinkInv s v :=
  let ⟨w, f, sil, _, hq, heq⟩ := h.queue_rel
  ⟨⟨h.ports_rel, h.routes_eq, h.now_eq, h.expiry_le, h.rule_eq, h.id_eq, h.host_limit, h.at_hand_lt,
    ⟨w, f, sil, by rw [heq, List.append_nil]; exact hq⟩, h.written_rel⟩,
   h.links, h.lookups_nodup, h.now_nonneg, h.ports_v4_unicast, h.port_limits, fun k hk => (h.goes_waits k hk).2, h.slots_base_ready⟩
theorem passQuietStep_to_poll {s s' : router.Router Ports Routes Slots R} {v v' : View R} {sent : List Sent}
    (h : PassQuietStep rule portsIn routesIn slotsIn LinkInv s s' v v' [] sent) : PollQuietStep rule portsIn routesIn slotsIn LinkInv s s' v v' sent :=
  ⟨passStateRel_nil_to_poll h.rel, movesPerm_of_moves h.moves, h.no_hand, h.coming_eq, h.came_eq, h.went_eq⟩
theorem passQuietStep_trans {s0 s1 s2 : router.Router Ports Routes Slots R} {v0 v1 v2 : View R} {extra1 extra2 : List Kept} {sent1 sent2 : List Sent}
    (h1 : PassQuietStep rule portsIn routesIn slotsIn LinkInv s0 s1 v0 v1 extra1 sent1)
    (h2 : PassQuietStep rule portsIn routesIn slotsIn LinkInv s1 s2 v1 v2 extra2 sent2) :
    PassQuietStep rule portsIn routesIn slotsIn LinkInv s0 s2 v0 v2 extra2 (sent1 ++ sent2) :=
  ⟨h2.rel, moves_trans rule h1.moves h2.moves, (by rw [handedOver_append, h1.no_hand, h2.no_hand]; rfl),
   h2.coming_eq.trans h1.coming_eq, fun p => (h2.came_eq p).trans (h1.came_eq p),
   (fun p => by rw [h2.went_eq p, h1.went_eq p, framesBy_append, List.append_assoc])⟩
private theorem passQuietStep_of_same_ports {s0 s1 s2 : router.Router Ports Routes Slots R} {v v' : View R} {extra' : List Kept} {sent : List Sent}
    (h : PassQuietStep rule portsIn routesIn slotsIn LinkInv s1 s2 v v' extra' sent) (hp : s1.table.ports = s0.table.ports) :
    PassQuietStep rule portsIn routesIn slotsIn LinkInv s0 s2 v v' extra' sent :=
  ⟨h.rel, h.moves, h.no_hand, h.coming_eq, (fun p => by rw [← hp]; exact h.came_eq p), (fun p => by rw [← hp]; exact h.went_eq p)⟩

/-- Environment and explicitly isolated open obligations for composing `Router.pass`,
`Router.end_waits`, and `Device.send`. Every non-discharged obligation is stated verbatim here. -/
structure PassEnv (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (routesIn : Routes → List RouteBy) (slotsIn : Slots → List (memory.Slot MTU))
    (LinkInv : RouterLinkInv) (opts : RouterLinkOpts) : Prop where
  link_contract : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts

/-! ## 2. Queue, repack, and `PassSlotsBaseReady` helpers -/

private theorem pollSlotsBaseReady_drop_head {v v' : View R} {held_q extra : List Kept} {k : Kept}
    (h : PollSlotsBaseReady v) (hp : v.ports = v'.ports) (hr : v.routes = v'.routes) (hn : v.now = v'.now)
    (hv : v.held = held_q ++ k :: extra) (hv' : v'.held = held_q ++ extra) : PollSlotsBaseReady v' :=
  pollSlotsBaseReady_of_subset h hp hr hn (fun x hx => by
    rw [hv', List.mem_append] at hx; rw [hv, List.mem_append, List.mem_cons]; exact hx.elim Or.inl (fun hm => Or.inr (Or.inr hm)))
private theorem pollSlotsBaseReady_replace_head {v v' : View R} {held_q extra : List Kept} {k k' : Kept}
    (h : PollSlotsBaseReady v) (hp : v.ports = v'.ports) (hr : v.routes = v'.routes) (hn : v.now = v'.now)
    (hv : v.held = held_q ++ k :: extra) (hv' : v'.held = held_q ++ k' :: extra)
    (hk' : ∀ s f hop g a, k'.stage = .waits s f hop g a → KeptWaitBaseReady v' k' s f hop g) : PollSlotsBaseReady v' :=
  fun x hx s f hop g a hst => by
    rw [hv', List.mem_append, List.mem_cons] at hx
    rcases hx with hm | rfl | hm
    · exact keptWaitBaseReady_congr hp hr (fun _ _ => by rw [hn]) (h x (by rw [hv]; exact List.mem_append_left _ hm) s f hop g a hst)
    · exact hk' s f hop g a hst
    · exact keptWaitBaseReady_congr hp hr (fun _ _ => by rw [hn]) (h x (by rw [hv, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr hm)) s f hop g a hst)
private theorem passStateRel_repack {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s s' : router.Router Ports Routes Slots R} {v v' : View R} {extra extra' : List Kept}
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra) (hmeta : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn s'.table.ports))
    (hrt : s'.table.routes = s.table.routes) (hidx : s'.table.index = s.table.index) (hnw : s'.table.now = s.table.now) (hex : s'.table.expiry = s.table.expiry)
    (hru : s'.rule = v'.rule) (hid : s'.table.identification.val = v'.numbered % 65536) (hlim : IpLayerQueue.LimitInv s'.table.limit (Messages.pastTimes .Host v'.told))
    {w f : List Nat} {sil : Nat → Prop} {hq_held : List Kept} (hq' : QueueViewRel slotsIn s'.queue s'.read_by_net w f sil hq_held)
    (hheld : v'.held = hq_held ++ extra') (hlent : s'.is_lent = false) (hwr : v'.written = none) (hpve : ∀ p, Link.PortViewEq p v v')
    (hpl : PollPortLimits (portsIn s'.table.ports) s'.table.limit v'.now v'.told) (hgw : GoesAndWaitsReady v') (hsbr : PollSlotsBaseReady v')
    (hcore : v'.ports = v.ports ∧ v'.routes = v.routes ∧ v'.now = v.now ∧ v'.lookups = v.lookups := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    PassStateRel portsIn routesIn slotsIn LinkInv s' v' extra' :=
  ⟨hcore.1 ▸ corePortsRel_of_onlyMeta hrel.ports_rel hmeta, hcore.2.1 ▸ hrt ▸ hidx ▸ hrel.routes_eq, hcore.2.2.1 ▸ hnw ▸ hrel.now_eq,
   hcore.2.1 ▸ hcore.2.2.1 ▸ hex ▸ hrel.expiry_le, hru, hid, hlim, hq'.valid.at_hand_lt, ⟨w, f, sil, hq_held, hq', hheld⟩,
   (by rw [hwr]; exact hlent), Link.portsLinkRel_of_frame hc (Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hmeta) hpve,
   hcore.2.2.2 ▸ hrel.lookups_nodup, hcore.2.2.1 ▸ hrel.now_nonneg,
   pollPortsV4Unicast_of_ports_eq hcore.1.symm hrel.ports_v4_unicast, hpl, hgw, hsbr⟩
private theorem quiet_of_meta {s s' : router.Router Ports Routes Slots R} {v v' : View R} {extra' : List Kept}
    (hrel' : PassStateRel portsIn routesIn slotsIn LinkInv s' v' extra') (hm : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn s'.table.ports))
    (hmv : Moves rule v [] v') (hcom : v'.coming = v.coming) : PassQuietStep rule portsIn routesIn slotsIn LinkInv s s' v v' extra' [] :=
  ⟨hrel', hmv, rfl, hcom, fun p => congrArg Prod.fst (recordAt_of_onlyMeta hm p), (fun p => by rw [framesBy_nil, List.append_nil]; exact congrArg Prod.snd (recordAt_of_onlyMeta hm p))⟩
private theorem passStateRel_of_onlyMeta {s : router.Router Ports Routes Slots R} {t' : table.Table Ports Routes} {v : View R} {extra : List Kept}
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra) (hm : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t'.ports))
    (hlimEq : PortsLimitEq (portsIn s.table.ports) (portsIn t'.ports)) (hrt : t'.routes = s.table.routes) (hidx : t'.index = s.table.index) (hnw : t'.now = s.table.now)
    (hex : t'.expiry = s.table.expiry) (hlim : t'.limit = s.table.limit) (hid : t'.identification = s.table.identification) :
    PassStateRel portsIn routesIn slotsIn LinkInv { s with table := t' } v extra :=
  ⟨corePortsRel_of_onlyMeta hrel.ports_rel hm, hrt ▸ hidx ▸ hrel.routes_eq, hnw ▸ hrel.now_eq, hex ▸ hrel.expiry_le, hrel.rule_eq, hid ▸ hrel.id_eq,
   hlim ▸ hrel.host_limit, hrel.at_hand_lt, hrel.queue_rel, hrel.written_rel, Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hm,
   hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hlim.symm ▸ pollPortLimits_of_limitEq hrel.port_limits hlimEq le_rfl, hrel.goes_waits, hrel.slots_base_ready⟩
private theorem passStateRel_at_hand_slot {s : router.Router Ports Routes Slots R} {q' : queue.Queue Slots} {v : View R} {extra : List Kept}
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra) (hlent : s.is_lent = false) (hwr : v.written = none)
    {w f : List Nat} {sil : Nat → Prop} {held_q : List Kept} (hq' : QueueViewRel slotsIn q' s.read_by_net w f sil held_q) (hheld : v.held = held_q ++ extra) :
    PassStateRel portsIn routesIn slotsIn LinkInv { s with queue := q' } v extra :=
  ⟨hrel.ports_rel, hrel.routes_eq, hrel.now_eq, hrel.expiry_le, hrel.rule_eq, hrel.id_eq, hrel.host_limit, hq'.valid.at_hand_lt,
   ⟨w, f, sil, held_q, hq', hheld⟩, (by rw [hwr]; exact hlent), hrel.links, hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits, hrel.goes_waits, hrel.slots_base_ready⟩
private theorem passQuietStep_drop_head {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept} (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra)) :
    ∃ v', PassQuietStep rule portsIn routesIn slotsIn LinkInv s s v v' extra [] ∧ v'.lookups = v.lookups := by
  obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; have hmv := moves_drop_packet rule hheld
  exact ⟨{ v with held := held_q ++ extra }, quiet_of_meta ⟨hrel.ports_rel, hrel.routes_eq, hrel.now_eq, hrel.expiry_le, hrel.rule_eq, hrel.id_eq,
    hrel.host_limit, hrel.at_hand_lt, ⟨w, f, sil, held_q, hq, rfl⟩, hrel.written_rel, Link.portsLinkRel_of_frame hc hrel.links (fun p => Link.portViewEq_with_held_sublist p v (by rw [hheld]; exact List.Sublist.append_left (List.sublist_cons_self _ _) _)),
    hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits, moves_preserves_goesAndWaitsReady hmv hrel.goes_waits,
    pollSlotsBaseReady_drop_head hrel.slots_base_ready rfl rfl rfl hheld rfl⟩ (Table.portsOnlyMeta_refl _) hmv rfl, rfl⟩

end PassRelations

/-! ## 3. `may_go`, `enter`, `send_waiting`, `send_at_hand`, and `go` -/

section PassComposition

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {portRoom : room.Room Ports (interface.Port (Recorded D))} {routeRoom : room.Room Routes RouteBy} {slotRoom : room.Room Slots (memory.Slot MTU)}
  {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
  {portsIn : Ports → List (interface.Port (Recorded D))} {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
  {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}

private theorem tableViewRel_of_pass (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s : router.Router Ports Routes Slots R} {v : View R} {extra : List Kept} (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra) :
    TableViewRel portsIn routesIn s.table v :=
  ⟨corePortsRel_to_portsAddrsRel hrel.ports_rel, hrel.routes_eq, hrel.now_eq, linkMtuSpec_of_links henv.link_contract hrel.links⟩
private theorem count_step (hPorts : Keeps portRoom portsIn) {s : router.Router Ports Routes Slots R} {t' : table.Table Ports Routes}
    {v : View R} {extra : List Kept} (from_ : rules.Origin) (end_ : table.End) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra)
    (hcnt : table.Table.count portRoom routeRoom s.table from_ end_ = ok t') : PassQuietStep rule portsIn routesIn slotsIn LinkInv s { s with table := t' } v v extra [] := by
  obtain ⟨_, hcnt0, hpm, hrt, hnw, hex, _, _, hlim, hid⟩ := Table.count_frame hPorts routeRoom s.table from_ end_ (fun ps p => interface_at_mut_frame ps p)
  obtain rfl := Library.ok_inj (hcnt.symm.trans hcnt0)
  exact quiet_of_meta (passStateRel_of_onlyMeta hrel hpm (table_count_portsLimitEq hPorts routeRoom s.table from_ end_ hcnt) hrt (Effect.Router.table_count_index hcnt) hnw hex hlim hid) hpm (Moves.none v) rfl
private theorem judge_pass_step (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s s1 : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept} {w f : List Nat} {sil : Nat → Prop} {held_q : List Kept} {fate : table.Fate}
    (hlent : s.is_lent = false) (hwr : v.written = none) (hwhole : Whole k.octets) (hstage : k.stage = .came)
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra)) (hq : QueueViewRel slotsIn s.queue s.read_by_net w f sil held_q)
    (hheld : v.held = held_q ++ k :: extra) (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k)
    (hjudge : router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s k.made = ok (fate, s1)) :
    s1.table = s.table ∧ s1.is_lent = s.is_lent ∧
    ∃ (hq1 : QueueViewRel slotsIn s1.queue s1.read_by_net w f sil held_q) (held1 : List Kept),
      let v1 : View R := { v with rule := s1.rule, held := held1 }
      Moves rule v [] v1 ∧
      JudgeFatePost s v1 k ((slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hq1.valid.at_hand_lt) held_q extra fate ∧
      (∀ ex, held1 = held_q ++ ex → PollSlotsBaseReady v1 → PassQuietStep rule portsIn routesIn slotsIn LinkInv s s1 v v1 ex []) := by
  obtain ⟨htab1, hlent1, _, hq1, held1, hmv1, hpost⟩ :=
    judge_rel portRoom routeRoom slotRoom rule (recording driver) hPorts hRoutes hSlots s s1 v k hq (hah hq.valid.at_hand_lt) hwhole
      (tableViewRel_of_pass henv hrel) hrel.rule_eq hheld hstage hjudge
  exact ⟨htab1, hlent1, hq1, held1, hmv1, hpost, fun ex hex hsbr1 => quiet_of_meta (passStateRel_repack (s' := s1) henv.link_contract hrel (htab1 ▸ Table.portsOnlyMeta_refl _)
    (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) rfl (htab1 ▸ hrel.id_eq) (htab1 ▸ hrel.host_limit) hq1 hex (hlent1.trans hlent) hwr
    (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv1 p⟩) (htab1 ▸ hrel.port_limits) (moves_preserves_goesAndWaitsReady hmv1 hrel.goes_waits) hsbr1) (htab1 ▸ Table.portsOnlyMeta_refl _) hmv1 rfl⟩

/-- `Router.may_go` mutates only `used.wake := 0#u64` on port `p`, preserving `PassStateRel`, `v`, and `recordAt`. -/
theorem may_go_preserves (hPorts : Keeps portRoom portsIn) {s after : router.Router Ports Routes Slots R} {v : View R} {extra : List Kept}
    (port : Usize) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra)
    (hrun : router.Router.may_go portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v extra [] := by
  unfold router.Router.may_go at hrun
  obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ := Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  cases o with
  | none =>
    obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none; have hmeta := Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl)
    exact quiet_of_meta (passStateRel_of_onlyMeta hrel hmeta (portsLimitEq_of_write ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl) hmeta (Moves.none v) rfl
  | some used =>
    obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback (some { used with wake := 0#u64 })
    have heq' : (portsIn (all_back (at_back (some { used with wake := 0#u64 }))))[port.val]? =
        ((portsIn s.table.ports)[port.val]?).map fun pt => match pt.used with | none => ⟨none⟩ | some _ => ⟨some { used with wake := 0#u64 }⟩ := by rw [heq]; congr 1; funext pt; cases pt.used <;> rfl
    have hlimEq : PortsLimitEq (portsIn s.table.ports) (portsIn (all_back (at_back (some { used with wake := 0#u64 })))) :=
      portsLimitEq_of_write (o' := some { used with wake := 0#u64 }) ho hne heq (fun u u' hu hu' => by obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; rfl)
    have hlinks : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn (all_back (at_back (some { used with wake := 0#u64 })))) v := by
      intro j u' s' hu' hat'; by_cases hj : j = port.val
      · subst hj; rw [heq'] at hu'
        cases hp : (portsIn s.table.ports)[port.val]? with
        | none => rw [hp] at ho; cases ho
        | some pt =>
          rw [hp, Option.bind_some] at ho; rw [hp, Option.map_some, Option.bind_some] at hu'
          cases hpt : pt.used with
          | none => rw [hpt] at ho; cases ho
          | some _ => rw [hpt] at ho hu'; obtain rfl := Option.some.inj ho; obtain rfl := Option.some.inj hu'; exact hrel.links port.val used s' (by rw [hp, Option.bind_some, hpt]) hat'
      · rw [hne j hj] at hu'; exact hrel.links j u' s' hu' hat'
    have hrec := recordAt_port_mut_update ho hne heq'
    refine ⟨⟨corePortsRel_port_mut_update hrel.ports_rel ho hlen hne heq' rfl, hrel.routes_eq, hrel.now_eq, hrel.expiry_le, hrel.rule_eq, hrel.id_eq,
      hrel.host_limit, hrel.at_hand_lt, hrel.queue_rel, hrel.written_rel, hlinks, hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast,
      pollPortLimits_of_limitEq hrel.port_limits hlimEq le_rfl, hrel.goes_waits, hrel.slots_base_ready⟩, Moves.none v, rfl, rfl,
      (fun p => if hp : p = port.val then (by subst hp; rw [hrec.2.2, hrec.2.1]) else congrArg Prod.fst (hrec.1 p hp)),
      (fun p => by rw [framesBy_nil, List.append_nil]; exact if hp : p = port.val then (by subst hp; rw [hrec.2.2, hrec.2.1]) else congrArg Prod.snd (hrec.1 p hp))⟩

private theorem enter_quiet_step (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts) {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (hlent : s.is_lent = false) (hwr : v.written = none) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra))
    (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k ∧ slotKept ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k.silent = k)
    (hrun : router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    ∃ v', PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra [] ∧ v'.lookups = v.lookups ∧
      Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn after.table.ports) := by
  obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; obtain ⟨hah0, hkept0⟩ := hah hq.valid.at_hand_lt
  unfold router.Router.enter at hrun; rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun
  obtain ⟨⟨o, s1⟩, hmr, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨q_pre, w', f', held_q', hf, hq_pre, hsub, hnone, hsome⟩ :=
    make_room_rel portRoom routeRoom slotRoom rule (recording driver) hPorts hSlots s s1 { v with held := held_q ++ [k] } _ hq hmr
  have hlim_mr := make_room_portsLimitEq hPorts hSlots hmr
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h1
    have hsub_none : (held_q' ++ extra).Sublist v.held := by rw [hheld]; simpa only [List.append_assoc, List.singleton_append] using (hsub.trans (List.sublist_append_left held_q [k])).append (List.Sublist.refl extra)
    have hmv := moves_drop_sublist rule v (kept := held_q' ++ extra) hsub_none
    exact ⟨{ v with held := held_q' ++ extra }, quiet_of_meta (passStateRel_repack (s' := s1) hc hrel hf.ports_meta hf.routes hf.index hf.now hf.expiry (hf.rule.trans hrel.rule_eq)
      (hf.identification ▸ hrel.id_eq) (hf.limit ▸ hrel.host_limit) (hnone rfl ▸ hq_pre) rfl (hf.is_lent.trans hlent) hwr (fun p => Link.portViewEq_with_held_sublist p v hsub_none)
      (hf.limit.symm ▸ pollPortLimits_of_limitEq hrel.port_limits hlim_mr le_rfl) (moves_preserves_goesAndWaitsReady hmv hrel.goes_waits)
      (pollSlotsBaseReady_of_subset hrel.slots_base_ready rfl rfl rfl (fun x hx => by
        rw [hheld]; simp only [List.mem_append, List.mem_cons] at hx ⊢; exact hx.elim (fun hm => Or.inl (hsub.subset hm)) (fun hm => Or.inr (Or.inr hm))))) hf.ports_meta hmv rfl, rfl, hf.ports_meta⟩
  | some at_ =>
    obtain ⟨q2, happ, h2⟩ := Library.bind_ok_inv h1; obtain ⟨t2, hwaits, hok⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj hok
    have hmeta_ah := hf.at_hand_slot hq_pre.valid.at_hand_lt hq.valid.at_hand_lt
    obtain ⟨_, _, htf0, _, hsome0⟩ := queueViewRel_take_free_append hSlots q_pre s1.read_by_net hq_pre k.silent (hmeta_ah.len ▸ hah0.len_le) (fun hs => hmeta_ah.is_silent.trans (hah0.silent_imp hs))
    obtain ⟨ho_eq, hq1_eq⟩ := Library.ok_pair_inj ((hsome at_ rfl).symm.trans htf0); obtain ⟨_, freeRest, happ0, _, hq2⟩ := hsome0 at_ ho_eq.symm
    obtain rfl := Library.ok_inj (happ.symm.trans (hq1_eq ▸ happ0)); rw [(slotKept_of_metaEq hmeta_ah).trans hkept0] at hq2
    obtain ⟨_, hwaits0, hpm0, hrt0, hnw0, hex0, _, hlim0, hid0⟩ := Table.one_waits_frame hPorts routeRoom s1.table _ (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩) (fun ps p => interface_at_mut_frame ps p)
    obtain rfl := Library.ok_inj (hwaits.symm.trans hwaits0); have hmeta := portsOnlyMeta_trans hf.ports_meta hpm0
    have hlim_all := portsLimitEq_trans hlim_mr (table_one_waits_portsLimitEq hPorts s1.table _ hwaits)
    have hsub_some : ((held_q' ++ [k]) ++ extra).Sublist v.held := by rw [hheld]; simpa only [List.append_assoc, List.singleton_append] using (hsub.append (List.Sublist.refl [k])).append (List.Sublist.refl extra)
    have hmv := moves_drop_sublist rule v (kept := (held_q' ++ [k]) ++ extra) hsub_some
    exact ⟨{ v with held := (held_q' ++ [k]) ++ extra }, quiet_of_meta (passStateRel_repack (s' := { s1 with table := t2, queue := q2 }) hc hrel hmeta
      (hrt0.trans hf.routes) ((Effect.Router.table_one_waits_index hwaits).trans hf.index) (hnw0.trans hf.now) (hex0.trans hf.expiry) (hf.rule.trans hrel.rule_eq) ((hid0.trans hf.identification) ▸ hrel.id_eq)
      ((hlim0.trans hf.limit) ▸ hrel.host_limit) hq2 rfl (hf.is_lent.trans hlent) hwr (fun p => Link.portViewEq_with_held_sublist p v hsub_some)
      ((hlim0.trans hf.limit).symm ▸ pollPortLimits_of_limitEq hrel.port_limits hlim_all le_rfl) (moves_preserves_goesAndWaitsReady hmv hrel.goes_waits)
      (pollSlotsBaseReady_of_subset hrel.slots_base_ready rfl rfl rfl (fun x hx => by
        rw [hheld]; simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with (hm | rfl) | hm
        · exact Or.inl (hsub.subset hm)
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem k hm)))) hmeta hmv rfl, rfl, hmeta⟩

private theorem pass_allSlotsReady {s : router.Router Ports Routes Slots R} {v : View R} {extra : List Kept}
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept}
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra)
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q) (hheld : v.held = held_q ++ extra) :
    AllSlotsReady v (slotsIn s.queue.slots) waiting := fun i hi hilt => by
  have hmem : slotKept ((slotsIn s.queue.slots)[i]'hilt) (silents i) ∈ v.held := by
    rw [hheld, List.mem_append]; left; rw [hq.held_eq]; unfold heldOfChain; rw [← slotAtKept_of_lt (silents := silents) hilt]; exact List.mem_map_of_mem hi
  exact (slotBaseReady_of_kept (hrel.slots_base_ready _ hmem _ _ _ _ _ rfl)).toSendReady

private theorem passQuietStep_of_sendWaiting {s after : router.Router Ports Routes Slots R} {v v' : View R}
    {extra : List Kept} {port : Usize} {sent : List Sent} {waiting' free' : List Nat} {silents : Nat → Prop} {held_q held_q' : List Kept}
    (hlent : s.is_lent = false) (hwr : v.written = none) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra)
    (hheld : v.held = held_q ++ extra) (hlimEq : PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports))
    (hrf : SendRouterFrame portsIn slotsIn s after) (hrd : SendRecordDelta (portsIn s.table.ports) (portsIn after.table.ports) sent)
    (hvf : SendViewFrame v v') (hnh : handedOver sent = []) (hmv : Moves rule v sent v')
    (hinv' : SendLinkInv LinkInv opts port (portsIn after.table.ports) v')
    (hq' : QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents held_q') (hv'_held : v'.held = held_q' ++ extra)
    (hready' : AllSlotsReady v' (slotsIn after.queue.slots) waiting') :
    PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent :=
  ⟨⟨hinv'.2.2.1, hvf.routes ▸ hrf.table.routes ▸ hrf.table.index ▸ hrel.routes_eq, hvf.now ▸ hrf.table.now ▸ hrel.now_eq,
    hvf.routes ▸ hvf.now ▸ hrf.table.expiry ▸ hrel.expiry_le, hvf.rule ▸ hrf.rule ▸ hrel.rule_eq,
    hvf.numbered ▸ hrf.table.identification ▸ hrel.id_eq, hvf.told ▸ hrf.table.limit ▸ hrel.host_limit,
    hq'.valid.at_hand_lt, ⟨waiting', free', silents, held_q', hq', hv'_held⟩, (by rw [hvf.written.trans hwr]; exact hrf.is_lent.trans hlent),
    hinv'.1, hinv'.2.1, hvf.now ▸ hrel.now_nonneg, pollPortsV4Unicast_of_ports_eq hvf.ports.symm hrel.ports_v4_unicast,
    (by rw [hvf.told, hrf.table.limit]; exact pollPortLimits_of_limitEq hrel.port_limits hlimEq (by rw [hvf.now])),
    moves_preserves_goesAndWaitsReady hmv hrel.goes_waits, fun x hx stop found hop gone asked hst => by
      rw [hv'_held, List.mem_append] at hx
      rcases hx with hqmem | hex
      · rw [hq'.held_eq] at hqmem; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hqmem; have hilt := Queue.chain_lt hq'.valid.wait_chain i hi
        rw [slotAtKept_of_lt hilt] at hst ⊢; dsimp only [slotKept] at hst; cases hst; exact keptWaitBaseReady_of_slot (hready' i hi hilt).toBase
      · exact keptWaitBaseReady_congr hvf.ports.symm hvf.routes.symm (fun _ _ => by rw [hvf.now]) (hrel.slots_base_ready x (by rw [hheld]; exact List.mem_append_right _ hex) stop found hop gone asked hst)⟩,
   hmv, hnh, hvf.coming, hrd.came, hrd.went⟩

/-- Discharges one `send_waiting_for` pass from `PassEnv`, returning `AskedSlotsBacked`-derived
`HopBackedAt ∨ unasked` on `asked = true, bOut = true`. -/
theorem send_waiting_for_pass_of_contained (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {extra : List Kept} (port : Usize) (asked bOut : Bool)
    (hlent : s.is_lent = false) (hwr : v.written = none) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra)
    (hsg : ∀ u, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link)
    (hbF : asked = false → False)
    (hrun : router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) s port asked = ok (bOut, after)) :
    ∃ (v' : View R) (sent : List Sent), PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧
      SendRouterFrame portsIn slotsIn s after ∧
      (∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v'.ms u.link) ∧
      (asked = true → bOut = true → (∀ x ∈ extra, ∀ a, ¬ x.Asked a) → ∀ hop,
        HopBackedAt (portsIn after.table.ports) port hop ∨ ∀ x ∈ v'.held, ¬ x.Asked (port.val, octetsOf hop)) := by
  obtain ⟨waiting, free, silents, held_q, hq, hheld⟩ := hrel.queue_rel
  obtain ⟨sent, v', waiting', free', held_q', hrf, hrd, hvf, hnh, hmv, hinv', hq', hv'_held, hready', hbOut⟩ :=
    send_waiting_for_moves driver portRoom routeRoom slotRoom hPorts hSlots rule
      s after port asked bOut v (linkHeaderContract_of_contained (D := D) (R := R) henv.link_contract port)
      ⟨hrel.links, hrel.lookups_nodup, hrel.ports_rel, hsg⟩ hrel.now_eq hq hheld (pass_allSlotsReady hrel hq hheld) (fun hf => (hbF hf).elim) hrun
  exact ⟨v', sent, passQuietStep_of_sendWaiting hlent hwr hrel hheld (send_waiting_for_portsLimitEq hPorts hrun) hrf hrd hvf hnh hmv hinv' hq' hv'_held hready',
    hrf, hinv'.2.2.2, fun ha hb hex hop => hopBackedAt_of_askedSlotsBacked (hq'.held_eq ▸ hv'_held) (Queue.chain_lt hq'.valid.wait_chain) (hbOut ha hb) hex hop⟩

/-- Discharges waiting-queue sending directly from `PassEnv` (`Link.LinkContainedContract`,
`PollSlotsBaseReady`, and `FragNoOverflow`) for arbitrary unasked tail `extra`. -/
theorem send_waiting_pass_of_contained (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {extra : List Kept} (port : Usize)
    (hlent : s.is_lent = false) (hwr : v.written = none) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra)
    (hsg : ∀ u, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    ∃ (v' : View R) (sent : List Sent), PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧
      (∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v'.ms u.link) := by
  obtain ⟨waiting, free, silents, held_q, hq, hheld⟩ := hrel.queue_rel
  obtain ⟨sent, v', waiting', free', held_q', hrf, hrd, hvf, hnh, hmv, hinv', hq', hv'_held, hready'⟩ :=
    send_waiting_moves driver portRoom routeRoom slotRoom hPorts hSlots rule
      s after port v (linkHeaderContract_of_contained (D := D) (R := R) henv.link_contract port)
      ⟨hrel.links, hrel.lookups_nodup, hrel.ports_rel, hsg⟩ hrel.now_eq hq hheld (pass_allSlotsReady hrel hq hheld) hextra hrun
  exact ⟨v', sent, passQuietStep_of_sendWaiting hlent hwr hrel hheld (send_waiting_portsLimitEq hPorts hrun) hrf hrd hvf hnh hmv hinv' hq' hv'_held hready', hinv'.2.2.2⟩

/-- Constructs `PollSteps.SendWaitingContract` directly from `PassEnv`. -/
theorem sendWaitingContract_of_env (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts) :
    SendWaitingContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts :=
  ⟨fun _ _ _ port hl hwr hrel hsg hrun =>
    let ⟨v', sent, hst, hsg'⟩ := send_waiting_pass_of_contained hPorts hSlots henv port hl hwr (pollStateRel_to_pass_nil hrel) hsg (fun _ h => by cases h) hrun
    ⟨v', sent, passQuietStep_to_poll hst, hsg'⟩⟩

/-- Discharges sending directly from the unqueued `at_hand` slot from `PassEnv`
(`Link.LinkContainedContract`, `PollSlotsBaseReady`, and `FragNoOverflow`). -/
theorem send_at_hand_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s s1 : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept} {held : memory.Held} {allowFresh : Bool} {res : router.Sent}
    (hlent : s.is_lent = false) (hwr : v.written = none) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra))
    (hsg : ∀ port ip u, held.hop = .Port port ip → ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link)
    (hasked : held.is_asked = false) (hsent0 : held.sent = 0#usize)
    (hallow : allowFresh = true → ∀ port ip, held.hop = .Port port ip →
      HopBackedAt (portsIn s.table.ports) port ip ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf ip))
    (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k ∧
      slotKept ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k.silent = k ∧ ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat).held = held)
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s s.queue.at_hand held allowFresh = ok (res, s1)) :
    ∃ v' sent,
      (res = .Ended .Forwarded → PassQuietStep rule portsIn routesIn slotsIn LinkInv s s1 v v' extra sent) ∧
      (res ≠ .Ended .Forwarded → ∃ k', PassQuietStep rule portsIn routesIn slotsIn LinkInv s s1 v v' (k' :: extra) sent ∧
        (∀ hat, AtHandRel ((slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hat) k' ∧ slotKept ((slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hat) k'.silent = k') ∧
        (res = .Ask → ∀ hat, ((slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hat).held = held) ∧
        (∀ port ip u, held.hop = .Port port ip → ((portsIn s1.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v'.ms u.link)) := by
  obtain ⟨waiting, free, silents, held_q, hq, hheld⟩ := hrel.queue_rel; obtain ⟨hah0, hkept0, hheld0⟩ := hah hq.valid.at_hand_lt
  obtain ⟨ms, hms_ok, hms_eq⟩ := Ways.now_ms_eq_view_ms portRoom routeRoom s.table v hrel.now_eq
  unfold router.Router.send_from at hrun; rw [hms_ok, bind_ok] at hrun
  cases hhop : held.hop with
  | Host =>
    rw [hhop] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    exact ⟨v, [], (fun h => by cases h), fun _ => ⟨k, ⟨hrel, Moves.none v, rfl, rfl, fun _ => rfl, (fun _ => by rw [framesBy_nil, List.append_nil])⟩,
      fun hat => ⟨(hah hat).1, (hah hat).2.1⟩, fun _ hat => (hah hat).2.2, fun _ _ _ hp => by cases hp⟩⟩
  | Port port next_hop =>
    rw [hhop] at hrun; obtain ⟨⟨res', t', q'⟩, hloop, hok⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hok; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    have hk_mem : slotKept ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k.silent ∈ v.held := by rw [hkept0, hheld]; simp
    have hready0 : SlotSendReady v ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) :=
      (slotBaseReady_of_kept (hrel.slots_base_ready _ hk_mem _ _ _ _ _ rfl)).toSendReady
    obtain ⟨sentOut, v', htf, hrd, hvf, hnh, hmv, ⟨hlinks', hnd', hcore', hsg'⟩, _, _, hq', hlen', hsil', hv_held, hready', hask_held⟩ :=
      send_at_hand_loop_moves hPorts hSlots port (linkHeaderContract_of_contained (D := D) (R := R) henv.link_contract port) t' q' allowFresh s.table.now ms next_hop res' _ s.table s.queue held.sent v
        ⟨hrel.links, hrel.lookups_nodup, hrel.ports_rel, fun u hu => hsg port next_hop u hhop hu⟩ hms_eq hq (hkept0.symm ▸ hheld) hah0.len_le hah0.silent_imp hready0 ((congrArg memory.Held.hop hheld0).trans hhop) (by rw [hheld0]) (by rw [hheld0, hasked])
        (fun ha => hallow ha port next_hop hhop) (fun _ hne => absurd hsent0 hne) (hasked ▸ hloop) rfl
    have hlim' : PollPortLimits (portsIn t'.ports) t'.limit v'.now v'.told := by
      rw [hvf.told, htf.limit]; exact pollPortLimits_of_limitEq hrel.port_limits (send_from_loop_portsLimitEq hPorts s.queue.at_hand held.is_asked allowFresh s.table.now ms port next_hop s.table s.queue held.sent _ hloop) (by rw [hvf.now])
    have mk_rel : ∀ (ex : List Kept), v'.held = held_q ++ ex → PollSlotsBaseReady v' → PassStateRel portsIn routesIn slotsIn LinkInv { s with table := t', queue := q' } v' ex := fun ex hex hsbr' =>
      ⟨hcore', hvf.routes ▸ htf.routes ▸ htf.index ▸ hrel.routes_eq, hvf.now ▸ htf.now ▸ hrel.now_eq, hvf.routes ▸ hvf.now ▸ htf.expiry ▸ hrel.expiry_le,
       hvf.rule ▸ hrel.rule_eq, hvf.numbered ▸ htf.identification ▸ hrel.id_eq, hvf.told ▸ htf.limit ▸ hrel.host_limit, hq'.valid.at_hand_lt,
       ⟨waiting, free, silents, held_q, hq', hex⟩, (by rw [hvf.written.trans hwr]; exact hlent), hlinks', hnd', hvf.now ▸ hrel.now_nonneg,
       pollPortsV4Unicast_of_ports_eq hvf.ports.symm hrel.ports_v4_unicast, hlim', moves_preserves_goesAndWaitsReady hmv hrel.goes_waits, hsbr'⟩
    refine ⟨v', sentOut, fun hfwd => ?_, fun hne => ?_⟩
    · rw [ite_eq_left hfwd] at hv_held
      exact ⟨mk_rel extra hv_held (pollSlotsBaseReady_drop_head hrel.slots_base_ready hvf.ports.symm hvf.routes.symm hvf.now.symm hheld hv_held), hmv, hnh, hvf.coming, hrd.came, hrd.went⟩
    · rw [ite_eq_right hne] at hv_held; set sl' := (slotsIn q'.slots)[q'.at_hand.val]'hq'.valid.at_hand_lt
      have hsbr' := pollSlotsBaseReady_replace_head hrel.slots_base_ready hvf.ports.symm hvf.routes.symm hvf.now.symm hheld hv_held
        (fun _ _ _ _ _ hst => by dsimp only [slotKept] at hst; cases hst; exact keptWaitBaseReady_of_slot hready'.toBase)
      exact ⟨slotKept sl' k.silent, ⟨mk_rel (slotKept sl' k.silent :: extra) hv_held hsbr', hmv, hnh, hvf.coming, hrd.came, hrd.went⟩,
        fun _ => ⟨⟨hlen', rfl, rfl, rfl, hsil'⟩, rfl⟩,
        fun hask _ => (hask_held hq.valid.at_hand_lt hask).trans hheld0,
        fun p ip u hp hu => by obtain ⟨rfl, _⟩ := rules.Hop.Port.inj hp; exact hsg' u hu⟩

/-- `Router.go`: enqueues or transmits `at_hand` waiting packet `k`, leaving `extra` untouched
and emitting `sent = []` when `at_once = false`. -/
theorem go_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (held : memory.Held) (at_once : Bool) (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra)) (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k)
    (hstage : k.stage = .waits (Packets.addrOctets held.stop) held.found held.hop 0 false)
    (hheld_eq : held = { is_made := k.made, stop := held.stop, found := held.found, hop := held.hop, sent := 0#usize, is_asked := false })
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.go portRoom routeRoom slotRoom rule (recording driver) s held at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = [] ∧ v'.lookups = v.lookups) := by
  obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; obtain ⟨qback, hqmut, hqback⟩ := at_hand_mut_full hSlots s.queue s.read_by_net hq
  unfold router.Router.go at hrun; rw [hqmut, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt; obtain ⟨_, hq1, hget1⟩ := hqback { sl with held }
  have hrel1 := passStateRel_at_hand_slot hrel hlent hwr hq1 hheld
  have hah1 : ∀ hat, AtHandRel ((slotsIn (qback { sl with held }).slots)[(qback { sl with held }).at_hand.val]'hat) k ∧
      slotKept ((slotsIn (qback { sl with held }).slots)[(qback { sl with held }).at_hand.val]'hat) k.silent = k ∧
      ((slotsIn (qback { sl with held }).slots)[(qback { sl with held }).at_hand.val]'hat).held = held := fun hat => by
    have h0 := hah hq.valid.at_hand_lt; rw [show (slotsIn (qback { sl with held }).slots)[(qback { sl with held }).at_hand.val]'hat = { sl with held } from hget1]
    have hah' : AtHandRel { sl with held } k := ⟨h0.len_le, h0.octets, h0.origin, h0.time, h0.silent_imp⟩; exact ⟨hah', slotKept_waits_eq hah' hstage hheld_eq, rfl⟩
  cases hhop : held.hop with
  | Host =>
    simp only [hhop] at hrun
    obtain ⟨v', hst, hlk', _⟩ := enter_quiet_step hPorts hSlots henv.link_contract (s := { s with queue := qback { sl with held } }) hlent hwr hrel1 (fun hat => ⟨(hah1 hat).1, (hah1 hat).2.1⟩) hrun
    exact ⟨v', [], passQuietStep_of_same_ports hst rfl, fun _ => ⟨rfl, hlk'⟩⟩
  | Port port _ =>
    simp only [hhop] at hrun; obtain ⟨turn, hturn, h1⟩ := Library.bind_ok_inv hrun
    cases turn with
    | Later =>
      obtain ⟨s1, hent, hmg⟩ := Library.bind_ok_inv h1
      obtain ⟨v1, hst1, hlk1, _⟩ := enter_quiet_step hPorts hSlots henv.link_contract (s := { s with queue := qback { sl with held } }) hlent hwr hrel1 (fun hat => ⟨(hah1 hat).1, (hah1 hat).2.1⟩) hent
      exact ⟨v1, [] ++ [], passQuietStep_of_same_ports (passQuietStep_trans hst1 (may_go_preserves hPorts port hst1.rel hmg)) rfl, fun _ => ⟨rfl, hlk1⟩⟩
    | AfterOthers =>
      have hnot_f : at_once ≠ false := fun hf => by subst hf; cases turn_false_eq_later hturn
      have hz0 := turn_ne_later_owed_up_zero hPorts hturn (by simp)
      obtain ⟨s1, hent, hsw⟩ := Library.bind_ok_inv h1
      obtain ⟨v1, hst1, _, hmeta_ent⟩ := enter_quiet_step hPorts hSlots henv.link_contract (s := { s with queue := qback { sl with held } }) hlent hwr hrel1 (fun hat => ⟨(hah1 hat).1, (hah1 hat).2.1⟩) hent
      have hsg1 : ∀ u, ((portsIn s1.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v1.ms u.link := by
        intro u hu; have hm := hmeta_ent.2 port.val
        cases h1 : (portsIn s.table.ports)[port.val]? <;> cases h2 : (portsIn s1.table.ports)[port.val]? <;> simp only [h1, h2] at hm hu
        · cases hu
        · cases hm
        · cases hm
        · rename_i pt1 pt2; cases hu1 : pt1.used <;> simp only [hu1, Option.bind_some] at hm hu
          · cases hu2 : pt2.used with | none => rw [hu2] at hu; cases hu | some _ => rw [hu2] at hm; cases hm
          · rw [hu] at hm; exact henv.link_contract.sendGuard_of_owed_up_zero ((congrArg (·.owed_up_len) hm.2.1).trans (hz0 _ (by rw [h1, Option.bind_some, hu1])))
      have hv1_wr : v1.written = none := (moves_preserves_static hst1.moves).2.2.2.trans hwr
      obtain ⟨v2, sent2, hst2, _⟩ := send_waiting_pass_of_contained hPorts hSlots henv port (by have := hst1.rel.written_rel; rw [hv1_wr] at this; exact this) hv1_wr hst1.rel hsg1 hextra hsw
      exact ⟨v2, [] ++ sent2, passQuietStep_of_same_ports (passQuietStep_trans hst1 hst2) rfl, fun hf => (hnot_f hf).elim⟩
    | Now =>
      have hnot_f : at_once ≠ false := fun hf => by subst hf; cases turn_false_eq_later hturn
      have hz0 := turn_ne_later_owed_up_zero hPorts hturn (by simp)
      obtain ⟨⟨res, s1⟩, hsf, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
      have hsg0 : ∀ p ip u, held.hop = .Port p ip → ((portsIn s.table.ports)[p.val]?).bind (·.used) = some u → opts.sendGuard p.val v.ms u.link := by
        intro p ip u hp hu; rw [hhop] at hp; obtain ⟨rfl, _⟩ := rules.Hop.Port.inj hp
        exact henv.link_contract.sendGuard_of_owed_up_zero (hz0 u hu)
      have hfinish_ended : ∀ {sA sB : router.Router Ports Routes Slots R} {vA vB : View R} {sentA : List Sent} (end_ : table.End),
          PassQuietStep rule portsIn routesIn slotsIn LinkInv sA sB vA vB extra sentA →
          (if held.is_made = true then ok sB else do
            let s2 ← queue.Queue.impl.at_hand slotRoom sB.queue
            let t1 ← table.Table.count portRoom routeRoom sB.table s2.origin end_
            ok { sB with table := t1 }) = ok after →
          ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv sA after vA v' extra sent := fun {sA sB vA vB sentA} end_ hstA htail => by
        cases hmade : held.is_made with
        | true => simp only [hmade, ↓reduceIte] at htail; obtain rfl := Library.ok_inj htail; exact ⟨vB, sentA, hstA⟩
        | false =>
          simp only [hmade, Bool.false_eq_true, ↓reduceIte] at htail; rw [Queue.at_hand_spec hSlots sB.queue hstA.rel.at_hand_lt, bind_ok] at htail
          obtain ⟨t1, hcnt, hok⟩ := Library.bind_ok_inv htail; obtain rfl := Library.ok_inj hok
          exact ⟨vB, sentA ++ [], passQuietStep_trans hstA (count_step hPorts _ end_ hstA.rel hcnt)⟩
      obtain ⟨v1, sent1, hfwd, hother⟩ := send_at_hand_rel hPorts hSlots henv (s := { s with queue := qback { sl with held } }) hlent hwr hrel1 hsg0 (by rw [hheld_eq]) (by rw [hheld_eq]) (fun h => by cases h) hah1 hsf
      cases res with
      | Ended end_ =>
        cases end_ with
        | Forwarded =>
          obtain ⟨v', sent', hst'⟩ := hfinish_ended .Forwarded (hfwd rfl) h2
          exact ⟨v', sent', passQuietStep_of_same_ports hst' rfl, fun hf => (hnot_f hf).elim⟩
        | _ =>
          obtain ⟨k', hst1, _, _, _⟩ := hother (by intro h; cases h); obtain ⟨v_d, hst_d, _⟩ := passQuietStep_drop_head henv.link_contract hst1.rel
          obtain ⟨v', sent', hst'⟩ := hfinish_ended _ (passQuietStep_trans hst1 hst_d) h2
          exact ⟨v', sent', passQuietStep_of_same_ports hst' rfl, fun hf => (hnot_f hf).elim⟩
      | Waits | Blocked =>
        obtain ⟨k', hst1, hah', _, _⟩ := hother (by intro h; cases h); have hv1_wr : v1.written = none := (moves_preserves_static hst1.moves).2.2.2.trans hwr
        obtain ⟨v2, hst2, _, _⟩ := enter_quiet_step hPorts hSlots henv.link_contract (by have := hst1.rel.written_rel; rw [hv1_wr] at this; exact this) hv1_wr hst1.rel hah' h2
        exact ⟨v2, sent1 ++ [], passQuietStep_of_same_ports (passQuietStep_trans hst1 hst2) rfl, fun hf => (hnot_f hf).elim⟩
      | Ask =>
        obtain ⟨k1, hst1, hah1', hheld1', hsg1'⟩ := hother (by intro h; cases h)
        have hv1_wr : v1.written = none := (moves_preserves_static hst1.moves).2.2.2.trans hwr
        obtain ⟨⟨b, s2⟩, hswf, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
        obtain ⟨v2, sent2, hst2, hrf2, hsg2, hbacked2⟩ := send_waiting_for_pass_of_contained hPorts hSlots henv port true b
          (by have := hst1.rel.written_rel; rw [hv1_wr] at this; exact this) hv1_wr hst1.rel
          (fun u hu => hsg1' port _ u hhop hu) (fun h => by cases h) hswf
        have hv2_wr : v2.written = none := (moves_preserves_static hst2.moves).2.2.2.trans hv1_wr
        have hah2 : ∀ hat, AtHandRel ((slotsIn s2.queue.slots)[s2.queue.at_hand.val]'hat) k1 ∧
            slotKept ((slotsIn s2.queue.slots)[s2.queue.at_hand.val]'hat) k1.silent = k1 ∧
            ((slotsIn s2.queue.slots)[s2.queue.at_hand.val]'hat).held = held := fun hat => by
          have hat0 := hst1.rel.at_hand_lt; have hme := hrf2.at_hand_slot hat hat0
          obtain ⟨ha0, hsk0⟩ := hah1' hat0
          exact ⟨⟨hme.len.symm ▸ ha0.len_le, by unfold slotOctets; rw [hme.octets, hme.len]; exact ha0.octets, hme.origin.trans ha0.origin, hme.time.trans ha0.time, fun hs => hme.is_silent.trans (ha0.silent_imp hs)⟩,
            (slotKept_of_metaEq hme).trans hsk0, hme.held.trans (hheld1' rfl hat0)⟩
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨v3, hst3, _, _⟩ := enter_quiet_step hPorts hSlots henv.link_contract (by have := hst2.rel.written_rel; rw [hv2_wr] at this; exact this) hv2_wr hst2.rel (fun hat => ⟨(hah2 hat).1, (hah2 hat).2.1⟩) h3
          exact ⟨v3, (sent1 ++ sent2) ++ [], passQuietStep_of_same_ports (passQuietStep_trans (passQuietStep_trans hst1 hst2) hst3) rfl, fun hf => (hnot_f hf).elim⟩
        | true =>
          simp only [↓reduceIte] at h3; obtain ⟨⟨res2, s3⟩, hsf2, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
          have hextra1 : ∀ x ∈ k1 :: extra, ∀ a, ¬ x.Asked a := fun x hx a hxa => by
            rcases List.mem_cons.mp hx with rfl | hm
            · rw [← (hah1' hst1.rel.at_hand_lt).2] at hxa; rcases hxa with ⟨_, _, _, _, hst, _⟩
              dsimp only [slotKept] at hst; rw [hheld1' rfl hst1.rel.at_hand_lt, hheld_eq] at hst; cases hst
            · exact hextra x hm a hxa
          obtain ⟨v3, sent3, hfwd2, hother2⟩ := send_at_hand_rel hPorts hSlots henv (s := s2)
            (by have := hst2.rel.written_rel; rw [hv2_wr] at this; exact this) hv2_wr hst2.rel
            (fun p ip u hp hu => by rw [hhop] at hp; obtain ⟨rfl, _⟩ := rules.Hop.Port.inj hp; exact hsg2 u hu)
            (by rw [hheld_eq]) (by rw [hheld_eq])
            (fun _ p ip hp => by rw [hhop] at hp; obtain ⟨rfl, _⟩ := rules.Hop.Port.inj hp; exact hbacked2 rfl rfl hextra1 ip)
            hah2 hsf2
          have hst12 := passQuietStep_trans hst1 hst2
          cases res2 with
          | Ended end_ =>
            cases end_ with
            | Forwarded =>
              obtain ⟨v', sent', hst'⟩ := hfinish_ended .Forwarded (passQuietStep_trans hst12 (hfwd2 rfl)) h4
              exact ⟨v', sent', passQuietStep_of_same_ports hst' rfl, fun hf => (hnot_f hf).elim⟩
            | _ =>
              obtain ⟨_, hst3, _, _, _⟩ := hother2 (by intro h; cases h); obtain ⟨v_d, hst_d, _⟩ := passQuietStep_drop_head henv.link_contract hst3.rel
              obtain ⟨v', sent', hst'⟩ := hfinish_ended _ (passQuietStep_trans (passQuietStep_trans hst12 hst3) hst_d) h4
              exact ⟨v', sent', passQuietStep_of_same_ports hst' rfl, fun hf => (hnot_f hf).elim⟩
          | Waits | Ask | Blocked =>
            obtain ⟨k3, hst3, hah3, _, _⟩ := hother2 (by intro h; cases h); have hv3_wr : v3.written = none := (moves_preserves_static hst3.moves).2.2.2.trans hv2_wr
            obtain ⟨v4, hst4, _, _⟩ := enter_quiet_step hPorts hSlots henv.link_contract (by have := hst3.rel.written_rel; rw [hv3_wr] at this; exact this) hv3_wr hst3.rel hah3 h4
            exact ⟨v4, ((sent1 ++ sent2) ++ sent3) ++ [], passQuietStep_of_same_ports (passQuietStep_trans (passQuietStep_trans hst12 hst3) hst4) rfl, fun hf => (hnot_f hf).elim⟩

/-! ## 4. `leave`, `send_made`, `pass_made`, and `leave_and_tell` -/

/-- `Router.leave` with an optional simultaneously emitted Redirect (`redir`). -/
theorem leave_with_redir_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (held : memory.Held) (at_once : Bool) (redir : Option Octets) (hlent : s.is_lent = false) (hwr : v.written = none) (hready : LeaveReady v k held)
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s { v with told := v.told ++ redir.toList.map (fun _ => (k.source, v.ms)), numbered := v.numbered + redir.toList.length } (k :: extra))
    (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k) (hredir : ∀ out ∈ redir, v.MayTell k ∧ v.TellsRedirect k held.hop out)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.leave portRoom routeRoom slotRoom rule (recording driver) s k.source held at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' (redir.toList.map (k.message v.now) ++ extra) sent ∧ (at_once = false → sent = []) := by
  obtain ⟨hmade, hwhole, hstage, hheld_eq, hpass_cond, hopt_ok⟩ := hready
  let v_t : View R := { v with told := v.told ++ redir.toList.map (fun _ => (k.source, v.ms)), numbered := v.numbered + redir.toList.length }
  obtain ⟨w, f, sil, held_q, hq, hheld_v⟩ := hrel.queue_rel; have hheld0 : v.held = held_q ++ k :: extra := hheld_v
  have hbase_step : ∀ (s1 : router.Router Ports Routes Slots R) (hq1 : QueueViewRel slotsIn s1.queue s1.read_by_net w f sil held_q),
      s1.table = s.table → s1.rule = s.rule → s1.is_lent = s.is_lent → let sl1 := (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hq1.valid.at_hand_lt
      AtHandRel sl1 { k with octets := slotOctets sl1 } → v.Leaves k held.hop (slotOctets sl1) →
      router.Router.go portRoom routeRoom slotRoom rule (recording driver) s1 held at_once = ok after →
      ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' (redir.toList.map (k.message v.now) ++ extra) sent ∧ (at_once = false → sent = []) := by
    intro s1 hq1 htab1 hru1 hlent1 sl1 hah1 hleaves hgo
    let k_wait : Kept := { k with octets := slotOctets sl1, stage := .waits (Packets.addrOctets held.stop) held.found held.hop 0 false }
    let v_mid : View R := { v with told := v.told ++ redir.toList.map (fun _ => (k.source, v.ms)), numbered := v.numbered + redir.toList.length, held := held_q ++ (k_wait :: redir.toList.map (k.message v.now)) ++ extra }
    have hmv_w : Moves rule v [] v_mid := moves_of_packet rule hheld0 (Step.waits hstage hleaves hredir)
    have hk_way : v_mid.Way k.source k.made (Packets.addrOctets held.stop) held.found :=
      view_way_congr (v1 := v_t) (v2 := v_mid) rfl rfl rfl ((hrel.goes_waits k (by rw [hheld_v]; simp)).1 _ _ _ hstage)
    have hkw_br : KeptWaitBaseReady v_mid k_wait (Packets.addrOctets held.stop) held.found held.hop 0 :=
      keptWaitBaseReady_of_leaves hwhole hleaves (fun hv4 => (hopt_ok hv4).1) hk_way rfl
        (fun p ip hp => ⟨(hpass_cond p ip hp).1, (hpass_cond p ip hp).2.1⟩)
    have hsbr_mid : PollSlotsBaseReady v_mid := fun x hx s' f' hop' g' a' hst => by
      simp only [v_mid, List.mem_append, List.mem_cons] at hx
      rcases hx with (hm | rfl | hred) | hm
      · exact keptWaitBaseReady_congr (v1 := v_t) (v2 := v_mid) rfl rfl (fun _ _ => rfl)
          (hrel.slots_base_ready x (by rw [hheld_v]; exact List.mem_append_left _ hm) s' f' hop' g' a' hst)
      · cases hst; exact hkw_br
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hred; cases hst
      · exact keptWaitBaseReady_congr (v1 := v_t) (v2 := v_mid) rfl rfl (fun _ _ => rfl)
          (hrel.slots_base_ready x (by rw [hheld_v, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr hm)) s' f' hop' g' a' hst)
    have hrel_mid := passStateRel_repack (s' := s1) (v' := v_mid) (extra' := k_wait :: redir.toList.map (k.message v.now) ++ extra)
      henv.link_contract hrel (htab1 ▸ Table.portsOnlyMeta_refl _) (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) (hru1.trans hrel.rule_eq)
      (htab1 ▸ hrel.id_eq) (htab1 ▸ hrel.host_limit) hq1 (by simp only [v_mid, List.append_assoc, List.cons_append]) (hlent1.trans hlent) hwr
      (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv_w p⟩) (htab1 ▸ hrel.port_limits)
      (moves_preserves_goesAndWaitsReady hmv_w (goesAndWaitsReady_congr hrel.goes_waits rfl rfl rfl (fun _ hm => hm))) hsbr_mid
    have hextra' : ∀ x ∈ redir.toList.map (k.message v.now) ++ extra, ∀ a, ¬ x.Asked a := fun x hx a hxa => by
      rcases List.mem_append.mp hx with hred | hm
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hred; rcases hxa with ⟨_, _, _, _, hst, _⟩; cases hst
      · exact hextra x hm a hxa
    obtain ⟨v', sent, hst, hnf⟩ := go_rel hPorts hSlots henv (v := v_mid) held at_once (hlent1.trans hlent) hwr hrel_mid (fun _ => ⟨hah1.len_le, hah1.octets, hah1.origin, hah1.time, hah1.silent_imp⟩) rfl hheld_eq hextra' hgo
    exact ⟨v', [] ++ sent, passQuietStep_trans (quiet_of_meta hrel_mid (htab1 ▸ Table.portsOnlyMeta_refl _) hmv_w rfl) hst, (fun hf => by rw [(hnf hf).1]; rfl)⟩
  unfold router.Router.leave at hrun
  cases hsrc : k.source with
  | Host =>
    simp only [hsrc, bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
    have hnp : ¬ (k.Passes ∧ held.hop ≠ .Host) := fun ⟨hp, _⟩ => by unfold Kept.Passes at hp; exact hp.2 hsrc
    exact hbase_step s hq rfl rfl rfl (by have h0 := hah hq.valid.at_hand_lt; rw [h0.octets]; exact h0) (by rw [(hah hq.valid.at_hand_lt).octets]; exact Packets.view_leaves_of_unchanged v k held.hop hnp) hrun
  | Port srcP =>
    cases hhop : held.hop with
    | Host =>
      simp only [hsrc, hhop, bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
      exact hbase_step s hq rfl rfl rfl (by have h0 := hah hq.valid.at_hand_lt; rw [h0.octets]; exact h0) (by rw [(hah hq.valid.at_hand_lt).octets, hhop]; exact Packets.view_leaves_of_unchanged v k .Host (fun ⟨_, h⟩ => h rfl)) hrun
    | Port dstP dstIp =>
      simp only [hsrc, hhop, bind_ok, ↓reduceIte] at hrun; obtain ⟨s1, hgah, hgo⟩ := Library.bind_ok_inv hrun
      have hpass : k.Passes := ⟨hmade, by rw [hsrc]; intro h; cases h⟩; obtain ⟨_, hfam, hpass_c⟩ := hpass_cond dstP dstIp hhop; obtain ⟨hstay, hhops⟩ := hpass_c hpass
      have hpa := corePortsRel_to_portsAddrsRel hrel.ports_rel
      obtain ⟨htab1, hru1, hlent1, _, hq1, hah1, hleaves⟩ :=
        go_a_hop_rel portRoom routeRoom slotRoom rule (recording driver) hPorts hSlots s s1 v_t k held.hop hq (hah hq.valid.at_hand_lt) hwhole hpass
          (by rw [hhop]; intro h; cases h) hstay hhops hrel.now_eq hrel.now_nonneg
          (sourceTowardsV4Spec_of_portsAddrsRel hPorts routeRoom s.table hpa hrel.ports_v4_unicast)
          (fun ps hps => ownsV4Spec_of_portsAddrsRel (hps.symm ▸ hpa) k.source)
          (fun hv4 => let ⟨addr, ha⟩ := hop_v4_of_family hwhole hv4 hfam; ⟨dstP, addr, by rw [hhop, ha]⟩)
          (fun hv4 => (hopt_ok hv4).1) (fun hv4 => (hopt_ok hv4).2) (by rw [hsrc, hhop]; exact hgah)
      exact hbase_step s1 hq1 htab1 hru1 hlent1 hah1 (view_leaves_congr hleaves rfl rfl) hgo

/-- `Router.leave` without a Redirect (specializing `leave_with_redir_rel` with `redir := none`). -/
theorem leave_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (held : memory.Held) (at_once : Bool) (hlent : s.is_lent = false) (hwr : v.written = none) (hready : LeaveReady v k held)
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra)) (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.leave portRoom routeRoom slotRoom rule (recording driver) s k.source held at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = []) := by
  have hv_eq : { v with told := v.told ++ ([] : List _), numbered := v.numbered + 0 } = v := by cases v; simp only [List.append_nil, Nat.add_zero]
  exact leave_with_redir_rel hPorts hSlots henv held at_once none hlent hwr hready (hv_eq.symm ▸ hrel) hah (fun _ h => by cases h) hextra hrun

/-- `Router.send_made`: timestamps `at_hand`, runs `judge(..., true)`, drops non-`Pass` fates,
and transmits `Pass` via `Step.waits` + `go_rel`. -/
theorem send_made_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (at_once : Bool) (hlent : s.is_lent = false) (hwr : v.written = none) (hwhole : Whole k.octets) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra))
    (hslot : ∀ hat, let sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hat; sl.len.val ≤ MTU.val ∧ slotOctets sl = k.octets ∧ sl.origin = k.source)
    (hmade : k.made = true) (htime : k.time = v.now) (hstage : k.stage = .came) (hsil : k.silent = False)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = [] ∧ v'.lookups = v.lookups) := by
  obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; obtain ⟨qback, hqmut, hqback⟩ := at_hand_mut_full hSlots s.queue s.read_by_net hq
  unfold router.Router.send_made at hrun; rw [hqmut, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt; obtain ⟨_, hq_t, hget_t⟩ := hqback { sl with time := s.table.now }
  let s_t : router.Router Ports Routes Slots R := { s with queue := qback { sl with time := s.table.now } }; have hrel_t := passStateRel_at_hand_slot hrel hlent hwr hq_t hheld
  have hah_t : ∀ hat, AtHandRel ((slotsIn s_t.queue.slots)[s_t.queue.at_hand.val]'hat) k := fun hat => by
    obtain ⟨hl, ho, horg⟩ := hslot hq.valid.at_hand_lt; rw [show (slotsIn s_t.queue.slots)[s_t.queue.at_hand.val]'hat = { sl with time := s.table.now } from hget_t]
    exact ⟨hl, ho, horg, hrel.now_eq.trans htime.symm, fun hs => (hsil ▸ hs).elim⟩
  obtain ⟨⟨fate, s1⟩, hjudge, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨htab1, hlent1, hq1, held1, hmv1, hpost, hstep1⟩ := judge_pass_step hPorts hRoutes hSlots henv (s := s_t) hlent hwr hwhole hstage hrel_t hq_t hheld hah_t (hmade ▸ hjudge)
  let v1 : View R := { v with rule := s1.rule, held := held1 }
  cases fate with
  | Drop _ => obtain rfl := Library.ok_inj h1; exact ⟨v1, [], passQuietStep_of_same_ports (hstep1 extra hpost (pollSlotsBaseReady_drop_head hrel.slots_base_ready rfl rfl rfl hheld hpost)) rfl, fun _ => ⟨rfl, rfl⟩⟩
  | Tell _ _ =>
    obtain rfl := Library.ok_inj h1; obtain ⟨k', hh1, _⟩ := hpost
    let v2 : View R := { v1 with held := held_q ++ extra }
    have hmv2 : Moves rule v [] v2 := moves_trans rule hmv1 (moves_drop_packet rule hh1)
    have hrel2 := passStateRel_repack (s' := s1) (v' := v2) henv.link_contract hrel_t (htab1 ▸ Table.portsOnlyMeta_refl _)
      (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) rfl (htab1 ▸ hrel_t.id_eq) (htab1 ▸ hrel_t.host_limit) hq1 rfl (hlent1.trans hlent) hwr
      (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv2 p⟩) (htab1 ▸ hrel_t.port_limits) (moves_preserves_goesAndWaitsReady hmv2 hrel_t.goes_waits)
      (pollSlotsBaseReady_drop_head hrel.slots_base_ready rfl rfl rfl hheld rfl)
    exact ⟨v2, [], passQuietStep_of_same_ports (quiet_of_meta hrel2 (htab1 ▸ Table.portsOnlyMeta_refl _) hmv2 rfl) rfl, fun _ => ⟨rfl, rfl⟩⟩
  | Answer _ =>
    obtain rfl := Library.ok_inj h1; obtain ⟨k', _, _, hh1, _, _, _, _, hst', _⟩ := hpost
    have hs1 := hstep1 (k' :: extra) hh1 (pollSlotsBaseReady_replace_head hrel.slots_base_ready rfl rfl rfl hheld hh1 (fun _ _ _ _ _ h => by rw [hst'] at h; cases h))
    obtain ⟨v2, hd, hlk2⟩ := passQuietStep_drop_head henv.link_contract hs1.rel
    exact ⟨v2, [] ++ [], passQuietStep_of_same_ports (passQuietStep_trans hs1 hd) rfl, fun _ => ⟨rfl, hlk2⟩⟩
  | Pass held =>
    dsimp only at h1; obtain ⟨k', found, hh1, hah', hwhole', _, hmade', hstage', hheld', _, hport_c, hopt_ok⟩ := hpost
    have hstop : held.stop = found.stop := by rw [hheld']
    have hfound : held.found = found.hop := by rw [hheld']
    have hstage_p : k'.stage = .goes (Packets.addrOctets held.stop) held.found held.hop := by rw [hstage', hstop, hfound, ways_addrOctets_eq_packets]
    have hleaves : v1.Leaves k' held.hop k'.octets := Packets.view_leaves_of_unchanged v1 k' held.hop (fun ⟨hp, _⟩ => by unfold Kept.Passes at hp; rw [hmade', hmade] at hp; cases hp.1)
    let k_wait : Kept := { k' with stage := .waits (Packets.addrOctets held.stop) held.found held.hop 0 false }
    let v_w : View R := { v1 with held := held_q ++ k_wait :: extra }
    have hs1 := hstep1 (k' :: extra) hh1 (pollSlotsBaseReady_replace_head hrel.slots_base_ready rfl rfl rfl hheld hh1 (fun _ _ _ _ _ h => by rw [hstage'] at h; cases h))
    have hmv_w : Moves rule v1 [] v_w := by simpa only [Option.toList_none, List.map_nil, List.append_nil, List.length_nil, Nat.add_zero, List.append_assoc, List.cons_append, List.nil_append] using moves_of_packet rule hh1 (Step.waits (redirect := none) hstage_p hleaves (fun _ h => by cases h))
    have hkw_br : KeptWaitBaseReady v_w k_wait (Packets.addrOctets held.stop) held.found held.hop 0 :=
      keptWaitBaseReady_of_leaves hwhole' hleaves (fun hv4 => (hopt_ok hv4).1)
        (view_way_congr (v1 := v1) (v2 := v_w) rfl rfl rfl ((hs1.rel.goes_waits k' (by rw [hh1]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))).1 _ _ _ hstage_p)) rfl
        (fun p ip hp => ⟨(hport_c p ip hp).1, (hport_c p ip hp).2.2⟩)
    have hsbr_w := pollSlotsBaseReady_replace_head hrel.slots_base_ready (v' := v_w) rfl rfl rfl hheld rfl (fun _ _ _ _ _ hst => by cases hst; exact hkw_br)
    have hrel_w := passStateRel_repack (s' := s1) (v' := v_w) henv.link_contract hrel_t (htab1 ▸ Table.portsOnlyMeta_refl _) (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) (by rw [htab1]) rfl (htab1 ▸ hrel_t.id_eq) (htab1 ▸ hrel_t.host_limit) hq1 rfl (hlent1.trans hlent) hwr (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed (moves_trans rule hmv1 hmv_w) p⟩) (htab1 ▸ hrel_t.port_limits) (moves_preserves_goesAndWaitsReady hmv_w hs1.rel.goes_waits) hsbr_w
    obtain ⟨v', sent, hst_go, hnf⟩ := go_rel hPorts hSlots henv (v := v_w) held at_once (hlent1.trans hlent) hwr hrel_w (fun _ => ⟨hah'.len_le, hah'.octets, hah'.origin, hah'.time, hah'.silent_imp⟩) rfl (by rw [hheld', hmade']) hextra h1
    exact ⟨v', ([] ++ []) ++ sent, passQuietStep_of_same_ports (passQuietStep_trans (passQuietStep_trans hs1 (quiet_of_meta hrel_w (Table.portsOnlyMeta_refl _) hmv_w rfl)) hst_go) rfl, (fun hf => ⟨by rw [(hnf hf).1]; rfl, (hnf hf).2⟩)⟩

/-- `Router.pass_made`: copies `octets` into `at_hand`, sets `origin`, and delegates to `send_made_rel`. -/
theorem pass_made_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (from_ : rules.Origin) (octets : Slice U8) (at_once : Bool) (hlent : s.is_lent = false) (hwr : v.written = none) (hwhole : Whole k.octets)
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra)) (hlen : octets.length ≤ MTU.val) (hoct : octets.val = k.octets)
    (hsrc : from_ = k.source) (hmade : k.made = true) (htime : k.time = v.now) (hstage : k.stage = .came) (hsil : k.silent = False)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = [] ∧ v'.lookups = v.lookups) := by
  obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; obtain ⟨qback, hqmut, hqback⟩ := at_hand_mut_full hSlots s.queue s.read_by_net hq
  unfold router.Router.pass_made at hrun; rw [hqmut, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt
  obtain ⟨sl1, hfill, hsl1_len, hsl1_oct, _⟩ := Effect.Memory.slot_fill_ok sl octets hlen; rw [hfill, bind_ok] at hrun; obtain ⟨_, hq1, hget1⟩ := hqback { sl1 with origin := from_ }
  obtain ⟨v', sent, hst, hnf⟩ := send_made_rel hPorts hRoutes hSlots henv (s := { s with queue := qback { sl1 with origin := from_ } }) at_once hlent hwr hwhole
    (passStateRel_at_hand_slot hrel hlent hwr hq1 hheld)
    (fun hat => by dsimp only; rw [show (slotsIn (qback { sl1 with origin := from_ }).slots)[(qback { sl1 with origin := from_ }).at_hand.val]'hat = { sl1 with origin := from_ } from hget1]; exact ⟨by rw [hsl1_len, Slice.len_val]; exact hlen, by unfold slotOctets; dsimp only; rw [hsl1_len, Slice.len_val]; exact hsl1_oct.trans hoct, hsrc⟩)
    hmade htime hstage hsil hextra hrun
  exact ⟨v', sent, passQuietStep_of_same_ports hst rfl, hnf⟩

/-- `Router.leave_and_tell`: reports an ICMP Redirect, runs `leave_with_redir_rel`, and if
written, sends the Redirect via `pass_made_rel`. -/
theorem leave_and_tell_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (held : memory.Held) (port : Usize) (better : message.Neighbor) (at_once : Bool) (hlent : s.is_lent = false) (hwr : v.written = none)
    (hready : LeaveReady v k held) (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra))
    (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k) (hsrc_port : k.source = .Port port)
    (hout_hop : Out held.hop port.val (Ways.addrOctets better.address)) (hbet_len : (Ways.addrOctets better.address).length = (source k.octets).length)
    (hmac_v6 : ¬ IsV4 k.octets → ∀ mac, better.hardware = some mac → v.Reaches port.val (Ways.addrOctets better.address) mac.val)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.leave_and_tell portRoom routeRoom slotRoom rule (recording driver) s k.source held better at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = []) := by
  have ⟨hmade, hwhole, _, _, _, _⟩ := hready; obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; unfold router.Router.leave_and_tell at hrun
  obtain ⟨⟨told, s1, out⟩, hrep, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨s2, hleave, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨hq1_eq, hru1, hlent1, hrb1, ⟨hmeta1, hrt1, hnw1, hex1, _, _, hidx1⟩, houtc⟩ :=
    report_redirect_rel portRoom routeRoom slotRoom rule (recording driver) hPorts hRoutes hSlots s s1 v k held.hop port better message.NOTHING out hq
      (hah hq.valid.at_hand_lt) hwhole hmade (tableViewRel_of_pass henv hrel) (tableLimitsInv_of_pollState hrel.host_limit hrel.port_limits) hrel.host_limit hsrc_port hout_hop hbet_len hmac_v6 (fun _ => wrapping_add_one_mod hrel.id_eq) hrep
  have hrun_redir : ∀ (msg : Octets), s1.table.identification = core.num.U16.wrapping_add s.table.identification 1#u16 →
      IpLayerQueue.LimitInv s1.table.limit (Messages.pastTimes .Host (v.told ++ [(k.source, v.ms)])) →
      Ways.TableLimitsInv (portsIn s1.table.ports) s1.table.limit v.now (v.told ++ [(k.source, v.ms)]) →
      v.MayTell k → v.TellsRedirect k held.hop msg →
      ∃ v2 sent1, PassQuietStep rule portsIn routesIn slotsIn LinkInv s1 s2 v v2 (k.message v.now msg :: extra) sent1 ∧ (at_once = false → sent1 = []) :=
    fun msg hid1 hhl1 hlim1 hmay hredir_msg =>
      leave_with_redir_rel hPorts hSlots henv held at_once (some msg) (hlent1.trans hlent) hwr hready
        (passStateRel_repack (s' := s1) (v' := { v with told := v.told ++ (some msg).toList.map (fun _ => (k.source, v.ms)), numbered := v.numbered + (some msg).toList.length }) henv.link_contract hrel hmeta1 hrt1 hidx1 hnw1 hex1
          (hru1.trans hrel.rule_eq) (by rw [hid1]; exact wrapping_add_one_mod hrel.id_eq) hhl1 (hq1_eq ▸ hrb1 ▸ hq) hheld (hlent1.trans hlent) hwr (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩)
          ⟨hlim1.1.2, hlim1.2⟩ (goesAndWaitsReady_congr hrel.goes_waits rfl rfl rfl (fun _ hm => hm)) (pollSlotsBaseReady_congr (v1 := v) rfl rfl (fun _ _ => rfl) rfl hrel.slots_base_ready))
        (fun hat => by have h0 := hah (hq1_eq ▸ hat); simp only [hq1_eq]; exact h0) (fun o ho => by obtain rfl := Option.some.inj ho; exact ⟨hmay, hredir_msg⟩) hextra hleave
  cases houtc with
  | unchanged htold hid1 hhl1 hlim1 =>
    rw [htold] at h2; dsimp only at h2; obtain rfl := Library.ok_inj h2
    have hrel1 := passStateRel_repack (s' := s1) (v' := { v with told := v.told ++ [], numbered := v.numbered + 0 }) henv.link_contract hrel hmeta1 hrt1 hidx1 hnw1 hex1 (hru1.trans hrel.rule_eq)
      (by rw [hid1, Nat.add_zero]; exact hrel.id_eq) (by simpa only [List.append_nil] using hhl1) (hq1_eq ▸ hrb1 ▸ hq) hheld (hlent1.trans hlent) hwr (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩)
      (show PollPortLimits (portsIn s1.table.ports) s1.table.limit v.now (v.told ++ []) from by rw [List.append_nil]; exact ⟨hlim1.1.2, hlim1.2⟩) (goesAndWaitsReady_congr hrel.goes_waits rfl rfl rfl (fun _ hm => hm))
      (pollSlotsBaseReady_congr (v1 := v) rfl rfl (fun _ _ => rfl) rfl hrel.slots_base_ready)
    obtain ⟨v', sent, hst, hnf⟩ := leave_with_redir_rel hPorts hSlots henv held at_once none (hlent1.trans hlent) hwr hready hrel1 (fun hat => by have h0 := hah (hq1_eq ▸ hat); simp only [hq1_eq]; exact h0) (fun _ h => by cases h) hextra hleave
    exact ⟨v', sent, ⟨hst.rel, hst.moves, hst.no_hand, hst.coming_eq, fun p => (hst.came_eq p).trans (congrArg Prod.fst (recordAt_of_onlyMeta hmeta1 p)), (fun p => by rw [hst.went_eq p, congrArg Prod.snd (recordAt_of_onlyMeta hmeta1 p)])⟩, hnf⟩
  | ghost htold hid1 hhl1 hlim1 hmay hghost =>
    rw [htold] at h2; dsimp only at h2; obtain rfl := Library.ok_inj h2; obtain ⟨ghostOut, hredir_ghost⟩ := hghost
    obtain ⟨v2, sent1, hst_lv, hnf1⟩ := hrun_redir ghostOut hid1 hhl1 hlim1 hmay hredir_ghost
    obtain ⟨v3, hdrop, _⟩ := passQuietStep_drop_head henv.link_contract hst_lv.rel; have hst := passQuietStep_trans hst_lv hdrop
    exact ⟨v3, sent1 ++ [], ⟨hst.rel, hst.moves, hst.no_hand, hst.coming_eq, fun p => (hst.came_eq p).trans (congrArg Prod.fst (recordAt_of_onlyMeta hmeta1 p)), (fun p => by rw [hst.went_eq p, congrArg Prod.snd (recordAt_of_onlyMeta hmeta1 p)])⟩, (fun hf => by rw [hnf1 hf]; rfl)⟩
  | sent len htold hlen_mtu hlen_1280 hid1 hhl1 hlim1 hmay hredir_out =>
    rw [htold] at h2; dsimp only at h2
    obtain ⟨v2, sent1, hst_lv, hnf1⟩ := hrun_redir (out.val.take len.val) hid1 hhl1 hlim1 hmay hredir_out
    obtain ⟨sl_msg, hsl_idx, hsl_val, hsl_len⟩ := array_slice_range_to_ok out len hlen_1280; rw [hsl_idx, bind_ok] at h2
    have hv2_wr : v2.written = none := (moves_preserves_static hst_lv.moves).2.2.2.trans hwr
    obtain ⟨v3, sent2, hst_pm, hnf2⟩ := pass_made_rel hPorts hRoutes hSlots henv k.source sl_msg at_once (by have := hst_lv.rel.written_rel; rw [hv2_wr] at this; exact this) hv2_wr
      (whole_of_tellsRedirect hwhole hredir_out) hst_lv.rel (hsl_len ▸ hlen_mtu) hsl_val rfl rfl (moves_preserves_static hst_lv.moves).2.2.1.symm rfl rfl hextra h2
    exact ⟨v3, sent1 ++ sent2, ⟨hst_pm.rel, moves_trans rule hst_lv.moves hst_pm.moves, (by rw [handedOver_append, hst_lv.no_hand, hst_pm.no_hand]; rfl), hst_pm.coming_eq.trans hst_lv.coming_eq,
      fun p => (hst_pm.came_eq p).trans ((hst_lv.came_eq p).trans (congrArg Prod.fst (recordAt_of_onlyMeta hmeta1 p))),
      (fun p => by rw [hst_pm.went_eq p, hst_lv.went_eq p, congrArg Prod.snd (recordAt_of_onlyMeta hmeta1 p), framesBy_append, List.append_assoc])⟩, (fun hf => by rw [hnf1 hf, (hnf2 hf).1]; rfl)⟩

/-! ## 5. `Router.pass` -/

/-- Full containment refinement for `Router.pass`, dispatching all four `table.Fate` arms. -/
theorem pass_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {k : Kept} {extra : List Kept}
    (at_once : Bool) (hlent : s.is_lent = false) (hwr : v.written = none) (hwhole : Whole k.octets)
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v (k :: extra)) (hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k)
    (hmade : k.made = false) (hstage : k.stage = .came) (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (hrun : router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s at_once = ok after) :
    ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = []) := by
  obtain ⟨w, f, sil, held_q, hq, hheld⟩ := hrel.queue_rel; unfold router.Router.pass at hrun
  rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun
  obtain ⟨⟨fate, s1⟩, hjudge, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  have horig0 : ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt).origin = k.source := (hah hq.valid.at_hand_lt).origin
  obtain ⟨htab1, hlent1, hq1, held1, hmv1, hpost, hstep1⟩ := judge_pass_step hPorts hRoutes hSlots henv hlent hwr hwhole hstage hrel hq hheld hah (hmade ▸ hjudge)
  let v1 : View R := { v with rule := s1.rule, held := held1 }
  cases fate with
  | Drop end_ =>
    dsimp only at h1; obtain ⟨t1, hcnt, hok⟩ := Library.bind_ok_inv h1; obtain rfl := Library.ok_inj hok
    have hs1 := hstep1 extra hpost (pollSlotsBaseReady_drop_head hrel.slots_base_ready rfl rfl rfl hheld hpost)
    exact ⟨v1, [] ++ [], passQuietStep_trans hs1 (count_step hPorts _ end_ hs1.rel hcnt), fun _ => rfl⟩
  | Tell end_ rep =>
    dsimp only at h1; obtain ⟨k', hh1, hah', hwhole', hsrc', hmade', herr⟩ := hpost; obtain ⟨t1, hcnt, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, hcnt0, hpm_c, hrt_c, hnw_c, hex_c, _, _, hlim_c, hid_c⟩ := Table.count_frame hPorts routeRoom s1.table _ end_ (fun ps p => interface_at_mut_frame ps p)
    obtain rfl := Library.ok_inj (hcnt.symm.trans hcnt0)
    have hpm_c' : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t1.ports) := htab1 ▸ hpm_c
    have hlimEq_c := table_count_portsLimitEq hPorts routeRoom s1.table _ end_ hcnt
    have htv1 : TableViewRel portsIn routesIn t1 v1 :=
      ⟨corePortsRel_to_portsAddrsRel (corePortsRel_of_onlyMeta hrel.ports_rel hpm_c'), hrt_c ▸ (Effect.Router.table_count_index hcnt) ▸ htab1 ▸ hrel.routes_eq, hnw_c ▸ htab1 ▸ hrel.now_eq,
       linkMtuSpec_of_links henv.link_contract (Link.portsLinkRel_of_frame henv.link_contract (Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hpm_c') (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv1 p⟩))⟩
    have hpl1 : PollPortLimits (portsIn t1.ports) t1.limit v1.now v1.told := hlim_c.symm ▸ pollPortLimits_of_limitEq (htab1 ▸ hrel.port_limits) hlimEq_c le_rfl
    have hhl1 : IpLayerQueue.LimitInv t1.limit (Messages.pastTimes .Host v1.told) := hlim_c ▸ htab1 ▸ hrel.host_limit
    obtain ⟨⟨o, s2, out⟩, hrep, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    have hrep' : router.Router.report portRoom routeRoom slotRoom rule (recording driver) { s1 with table := t1 } k'.source rep message.NOTHING = ok (o, s2, out) := by rw [hsrc', ← horig0]; exact hrep
    obtain ⟨hq2_eq, hru2, hlent2, hrb2, ⟨hmeta2, hrt2, hnw2, hex2, _, _, hidx2⟩, houtc⟩ :=
      report_error_rel portRoom routeRoom slotRoom rule (recording driver) hPorts hRoutes hSlots { s1 with table := t1 } s2 v1 k' rep message.NOTHING out hq1 hah' hwhole' (hmade'.trans hmade)
        htv1 (tableLimitsInv_of_pollState hhl1 hpl1) hhl1 (fun n hn => by subst hn; exact herr) herr (fun _ => wrapping_add_one_mod (hid_c ▸ htab1 ▸ hrel.id_eq)) hrep'
    have hmeta_all := portsOnlyMeta_trans hpm_c' hmeta2
    have hrt_all : s2.table.routes = s.table.routes := hrt2.trans (hrt_c.trans (congrArg table.Table.routes htab1))
    have hidx_all : s2.table.index = s.table.index := hidx2.trans ((Effect.Router.table_count_index hcnt).trans (congrArg table.Table.index htab1))
    have hnw_all : s2.table.now = s.table.now := hnw2.trans (hnw_c.trans (congrArg table.Table.now htab1))
    have hex_all : s2.table.expiry = s.table.expiry := hex2.trans (hex_c.trans (congrArg table.Table.expiry htab1))
    cases houtc with
    | unchanged ho hid2 hhl2 hlim2 =>
      rw [ho] at h3; dsimp only at h3; obtain rfl := Library.ok_inj h3
      let v2 : View R := { v1 with held := held_q ++ extra }
      have hmv2 : Moves rule v [] v2 := moves_trans rule hmv1 (moves_drop_packet rule hh1)
      have hrel2 := passStateRel_repack (s' := s2) (v' := v2) henv.link_contract hrel hmeta_all hrt_all hidx_all hnw_all hex_all hru2 (hid2 ▸ hid_c ▸ htab1 ▸ hrel.id_eq) hhl2
        (hq2_eq ▸ hrb2 ▸ hq1) rfl (hlent2.trans (hlent1.trans hlent)) hwr (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv2 p⟩) ⟨hlim2.1.2, hlim2.2⟩ (moves_preserves_goesAndWaitsReady hmv2 hrel.goes_waits) (pollSlotsBaseReady_drop_head hrel.slots_base_ready rfl rfl rfl hheld rfl)
      exact ⟨v2, [], quiet_of_meta hrel2 hmeta_all hmv2 rfl, fun _ => rfl⟩
    | ghost ho hid2 hhl2 hlim2 hmay hghost =>
      rw [ho] at h3; dsimp only at h3; obtain rfl := Library.ok_inj h3; obtain ⟨ghostOut, herr_ghost⟩ := hghost
      let v2 : View R := { v1 with told := v1.told ++ [(k'.source, v1.ms)], numbered := v1.numbered + 1, held := held_q ++ extra }
      have hmv2 : Moves rule v [] v2 := moves_trans rule hmv1 (moves_ghost_tells rule hh1 hmay herr_ghost)
      have hrel2 := passStateRel_repack (s' := s2) (v' := v2) henv.link_contract hrel hmeta_all hrt_all hidx_all hnw_all hex_all hru2
        (by rw [hid2]; exact wrapping_add_one_mod (hid_c ▸ htab1 ▸ hrel.id_eq)) hhl2 (hq2_eq ▸ hrb2 ▸ hq1) rfl (hlent2.trans (hlent1.trans hlent)) hwr
        (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv2 p⟩) ⟨hlim2.1.2, hlim2.2⟩ (moves_preserves_goesAndWaitsReady hmv2 hrel.goes_waits) (pollSlotsBaseReady_drop_head hrel.slots_base_ready rfl rfl rfl hheld rfl)
      exact ⟨v2, [], quiet_of_meta hrel2 hmeta_all hmv2 rfl, fun _ => rfl⟩
    | sent len ho hlen_mtu hlen_1280 hid2 hhl2 hlim2 hmay herr_out =>
      rw [ho] at h3; dsimp only at h3
      let k_err := k'.message v1.now (out.val.take len.val); let v2 : View R := { v1 with told := v1.told ++ [(k'.source, v1.ms)], numbered := v1.numbered + 1, held := held_q ++ k_err :: extra }
      have hmv2 : Moves rule v [] v2 := moves_trans rule hmv1 (by simpa only [List.append_assoc, List.singleton_append] using moves_of_packet rule hh1 (Step.tells hmay herr_out))
      have hrel2 := passStateRel_repack (s' := s2) (v' := v2) henv.link_contract hrel hmeta_all hrt_all hidx_all hnw_all hex_all hru2
        (by rw [hid2]; exact wrapping_add_one_mod (hid_c ▸ htab1 ▸ hrel.id_eq)) hhl2 (hq2_eq ▸ hrb2 ▸ hq1) rfl (hlent2.trans (hlent1.trans hlent)) hwr
        (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed hmv2 p⟩) ⟨hlim2.1.2, hlim2.2⟩ (moves_preserves_goesAndWaitsReady hmv2 hrel.goes_waits) (pollSlotsBaseReady_replace_head hrel.slots_base_ready rfl rfl rfl hheld rfl (fun _ _ _ _ _ h => by cases h))
      obtain ⟨sl_msg, hsl_idx, hsl_val, hsl_len⟩ := array_slice_range_to_ok out len hlen_1280; rw [hsl_idx, bind_ok] at h3
      obtain ⟨v3, sent2, hst_pm, hnf⟩ := pass_made_rel hPorts hRoutes hSlots henv (v := v2) _ sl_msg at_once (hlent2.trans (hlent1.trans hlent)) hwr (whole_of_tellsError hwhole' herr_out) hrel2 (hsl_len ▸ hlen_mtu) hsl_val (horig0.trans hsrc'.symm) rfl rfl rfl rfl hextra h3
      exact ⟨v3, [] ++ sent2, passQuietStep_trans (quiet_of_meta hrel2 hmeta_all hmv2 rfl) hst_pm, (fun hf => by rw [(hnf hf).1]; rfl)⟩
  | Answer me =>
    dsimp only [lift] at h1; obtain ⟨k', _, _, hh1, hah', hwhole', _, hmade', hstage', hans, hfam, hecho_fn⟩ := hpost
    obtain ⟨qback, hqmut, hqback⟩ := at_hand_mut_full hSlots s1.queue s1.read_by_net hq1; set sl1 := (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hq1.valid.at_hand_lt
    obtain ⟨s2, oback, homut, hs2_val, hs2_len, hoback⟩ := Effect.Memory.slot_octets_mut_ok sl1 hah'.len_le
    have hs2_oct : s2.val = k'.octets := hs2_val.trans hah'.octets; obtain ⟨seen, hss, hecho⟩ := hecho_fn s2 hs2_oct
    let id := core.num.U16.wrapping_add s1.table.identification 1#u16; have hid_val : id.val = (v1.numbered + 1) % 65536 := wrapping_add_one_mod (htab1 ▸ hrel.id_eq)
    obtain ⟨s3, hans_ok, hs3_len, hreply⟩ := Library.ok_of_spec (Messages.answer_echo_replies v1 k' s2 seen me id hs2_oct hss hecho (ways_addrOctets_eq_packets me ▸ hans) (ways_addrOctets_eq_packets me ▸ hfam) hid_val (hs2_oct.symm ▸ hwhole'))
    rw [bind_ok, hqmut, bind_ok] at h1; simp only [uncurry_apply_pair] at h1; rw [homut, bind_ok] at h1; simp only [uncurry_apply_pair] at h1; rw [hans_ok, bind_ok] at h1
    obtain ⟨hs3_oct, hs3_slen, hs3_orig, _⟩ := hoback s3 (hs3_len.trans hs2_len); obtain ⟨_, hq2, hget2⟩ := hqback (oback s3)
    let k_rep := k'.message v1.now s3.val; let v2 : View R := { v1 with numbered := v1.numbered + 1, held := held_q ++ k_rep :: extra }
    let s_rep : router.Router Ports Routes Slots R := { s1 with table := { s1.table with identification := id }, queue := qback (oback s3) }
    have hs1 := hstep1 (k' :: extra) hh1 (pollSlotsBaseReady_replace_head hrel.slots_base_ready rfl rfl rfl hheld hh1 (fun _ _ _ _ _ h => by rw [hstage'] at h; cases h))
    have hmv_rep : Moves rule v1 [] v2 := by simpa only [List.append_assoc, List.singleton_append] using moves_of_packet rule hh1 (Step.replies hmade' hstage' hreply)
    have hrel2 := passStateRel_repack (s' := s_rep) (v' := v2) henv.link_contract hrel (by dsimp only [s_rep]; rw [htab1]; exact Table.portsOnlyMeta_refl _)
      (by dsimp only [s_rep]; rw [htab1]) (by dsimp only [s_rep]; rw [htab1]) (by dsimp only [s_rep]; rw [htab1]) (by dsimp only [s_rep]; rw [htab1]) rfl hid_val
      (by dsimp only [s_rep]; rw [htab1]; exact hrel.host_limit) hq2 rfl (hlent1.trans hlent) hwr (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, moves_nil_asked_backed (moves_trans rule hmv1 hmv_rep) p⟩)
      (by dsimp only [s_rep]; rw [htab1]; exact hrel.port_limits) (moves_preserves_goesAndWaitsReady hmv_rep hs1.rel.goes_waits)
      (pollSlotsBaseReady_replace_head hrel.slots_base_ready rfl rfl rfl hheld rfl (fun _ _ _ _ _ h => by cases h))
    obtain ⟨v3, sent2, hst_sm, hnf⟩ := send_made_rel hPorts hRoutes hSlots henv (s := s_rep) (v := v2) at_once (hlent1.trans hlent) hwr
      (whole_of_replies hwhole' hreply (hs3_len.trans (congrArg List.length hs2_oct))) hrel2
      (fun hat => by dsimp only; rw [show (slotsIn s_rep.queue.slots)[s_rep.queue.at_hand.val]'hat = oback s3 from hget2]; exact ⟨by rw [hs3_slen]; exact hah'.len_le, by unfold slotOctets; rw [hs3_slen]; exact hs3_oct, hs3_orig.trans hah'.origin⟩)
      rfl rfl rfl rfl hextra h1
    exact ⟨v3, ([] ++ []) ++ sent2, passQuietStep_trans (passQuietStep_trans hs1 (quiet_of_meta hrel2 (Table.portsOnlyMeta_refl _) hmv_rep rfl)) hst_sm, (fun hf => by rw [(hnf hf).1]; rfl)⟩
  | Pass held =>
    dsimp only at h1; obtain ⟨k', found, hh1, hah', hwhole', hsrc', hmade', hstage', hheld', _, hport_c, hopt_ok⟩ := hpost
    have hstop : held.stop = found.stop := by rw [hheld']
    have hfound : held.found = found.hop := by rw [hheld']
    have hstage_p : k'.stage = .goes (Packets.addrOctets held.stop) held.found held.hop := by rw [hstage', hstop, hfound, ways_addrOctets_eq_packets]
    have hready : LeaveReady v1 k' held := ⟨hmade'.trans hmade, hwhole', hstage_p, by rw [hheld', hmade'], fun p ip hp => ⟨(hport_c p ip hp).1, (hport_c p ip hp).2.2, fun hpa => (hport_c p ip hp).2.1 hpa⟩, hopt_ok⟩
    have hs1 := hstep1 (k' :: extra) hh1 (pollSlotsBaseReady_replace_head hrel.slots_base_ready rfl rfl rfl hheld hh1 (fun _ _ _ _ _ h => by rw [hstage'] at h; cases h)); obtain ⟨ob, hbh, h2⟩ := Library.bind_ok_inv h1
    have hlv : ob = none → ∃ v' sent, PassQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' extra sent ∧ (at_once = false → sent = []) := fun hnone => by
      subst hnone; dsimp only at h2; rw [horig0, ← hsrc'] at h2
      obtain ⟨v', sent, hst, hnf⟩ := leave_rel hPorts hSlots henv (v := v1) held at_once (hlent1.trans hlent) hwr hready hs1.rel (fun _ => hah') hextra h2
      exact ⟨v', [] ++ sent, passQuietStep_trans hs1 hst, (fun hf => by rw [hnf hf]; rfl)⟩
    unfold router.Router.better_hop at hbh; rw [Queue.at_hand_spec hSlots s1.queue hq1.valid.at_hand_lt, bind_ok] at hbh
    obtain ⟨octs, hocts, hoctsv, _⟩ := Effect.Memory.slot_octets_ok _ hah'.len_le; rw [hocts, bind_ok] at hbh
    obtain ⟨oread, hread, hread_spec⟩ := Library.ok_of_spec (Packets.read_semantic octs); rw [hread, bind_ok] at hbh
    cases oread with
    | none => exact hlv (Library.ok_inj hbh).symm
    | some seen =>
      dsimp only at hbh; have hss : Packets.SeenSpec octs seen := hread_spec
      have hoct_eq : k'.octets = seen.octets.val := ((Packets.seenSpec_octets_eq_of_whole hss ((hoctsv.trans hah'.octets).symm ▸ hwhole')).trans (hoctsv.trans hah'.octets)).symm
      have hsame : match held.hop with | .Host => True | .Port _ ip => (octetsOf ip).length = (Ways.addrOctets seen.source).length := by
        cases hhop : held.hop with | Host => trivial | Port p ip => rw [ways_addrOctets_eq_packets, hss.source_eq, ← hoct_eq]; exact (hport_c p ip hhop).2.2
      obtain ⟨o0, htbh, hsome_b⟩ := Ways.table_better_hop_spec (routeRoom := routeRoom) hPorts s1.table (corePortsRel_to_portsAddrsRel hs1.rel.ports_rel) (neighborLookupSpec_of_links henv.link_contract hs1.rel.links) hss (hsrc'.trans horig0.symm) hoct_eq held.hop hsame
      obtain rfl := Library.ok_inj (htbh.symm.trans hbh)
      cases o0 with
      | none => exact hlv rfl
      | some better =>
        dsimp only at h2; obtain ⟨port, hsrc_p, hout_h, hbet_l, hmac⟩ := hsome_b better rfl
        obtain ⟨v', sent, hst, hnf⟩ := leave_and_tell_rel hPorts hRoutes hSlots henv (v := v1) held port better at_once (hlent1.trans hlent) hwr hready hs1.rel (fun _ => hah') hsrc_p hout_h hbet_l (fun _ => hmac) hextra (by rw [hsrc', ← horig0]; exact h2)
        exact ⟨v', [] ++ sent, passQuietStep_trans hs1 hst, (fun hf => by rw [hnf hf]; rfl)⟩

/-! ## 6. `Device.send` -/

/-- `Device.send` (`DoesSo.send`): consumes any written host packet into `Router.pass(..., false)`
with zero frames emitted (`at_once = false`), establishing `Allows rule v .send (.of true steps) v'`. -/
theorem device_send_preserves (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {steps : Nat} (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule · s) after steps) :
    ∃ v', Allows rule v (.send : Call D R) (.of true steps) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  have hrun : router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule (recording driver) s = ok after :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send.erase portRoom routeRoom slotRoom rule (recording driver) s after).mpr ⟨steps, hcalled (recording driver)⟩
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send at hrun
  cases hwr : v.written with
  | none =>
    have hlent : s.is_lent = false := by have := hrel.core.written_rel; rw [hwr] at this; exact this
    simp only [hlent, Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
    have hbeg : v.begin (.of true steps) (.send : Call D R) = v := by cases v; dsimp only at hwr; subst hwr; simp only [View.begin, Option.bind_none, Option.toList_none, List.append_nil]
    exact ⟨v, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (by rw [hbeg]; exact Moves.none v) trivial, hrel⟩
  | some p =>
    obtain ⟨pkt, ts⟩ := p; have hwr_r := hrel.core.written_rel; rw [hwr] at hwr_r
    obtain ⟨hlent, horig, htime, _, hlen_le, hoct_eq⟩ := hwr_r; simp only [hlent, ↓reduceIte] at hrun
    obtain ⟨w, f, sil, hq⟩ := hrel.core.queue_rel; obtain ⟨qback, hqmut, hqback⟩ := at_hand_mut_full hSlots s.queue s.read_by_net hq
    rw [hqmut, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun; set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt
    obtain ⟨s_oct, hocts, hs_oct_val, _⟩ := Effect.Memory.slot_octets_ok sl hlen_le; rw [hocts, bind_ok] at hrun
    obtain ⟨oread, hread, hread_spec⟩ := Library.ok_of_spec (Packets.read_semantic s_oct); rw [hread, bind_ok] at hrun
    have hpo_some : ∀ seen, oread = some seen → packetOf pkt = some seen.octets.val := fun seen hse => by
      have hp := Packets.read_packetOf_some s_oct; rw [hread, hse, WP.spec_ok] at hp; rw [← hoct_eq]; unfold slotOctets; rw [← hs_oct_val]; exact hp
    let v1 : View R := v.begin (.of true steps) (.send : Call D R)
    cases h_oread : oread with
    | none =>
      rw [h_oread] at hrun; dsimp only at hrun; obtain rfl := Library.ok_inj hrun; obtain ⟨_, hq1, _⟩ := hqback sl
      have hmv_drop : Moves rule v1 [] { v with written := none } := by
        cases hpk : packetOf pkt with
        | none =>
          have hv1_eq : v1 = { v with written := none } := by
            unfold v1 View.begin; rw [hwr]; simp only [Option.bind_some, hpk, Option.map_none, Option.toList_none, List.append_nil]
          rw [hv1_eq]; exact Moves.none _
        | some p0 =>
          have hv1_eq : v1 = { v with held := v.held ++ [⟨.Host, false, ts, p0, .came, False⟩], written := none } := by
            unfold v1 View.begin; rw [hwr]; simp only [Option.bind_some, hpk, Option.map_some, Option.toList_some]
          rw [hv1_eq]
          simpa only [List.append_nil] using moves_drop_packet rule (v := { v with held := v.held ++ [⟨.Host, false, ts, p0, .came, False⟩], written := none })
            (before := v.held) (others := []) (k := ⟨.Host, false, ts, p0, .came, False⟩) rfl
      exact ⟨{ v with written := none }, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl hmv_drop trivial,
        ⟨⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le, hrel.core.rule_eq, hrel.core.id_eq, hrel.core.host_limit, hq1.valid.at_hand_lt, ⟨w, f, sil, hq1⟩, rfl⟩,
         Link.portsLinkRel_of_frame henv.link_contract hrel.links (fun p => Link.portViewEq_with_written p v none),
         hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits,
         pollWaitingReady_congr (v1 := v) rfl rfl (fun _ _ => rfl) rfl hrel.waiting_ready,
         pollSlotsBaseReady_congr (v1 := v) rfl rfl (fun _ _ => rfl) rfl hrel.slots_base_ready⟩⟩
    | some seen =>
      rw [h_oread] at hrun hread_spec; dsimp only at hrun hread_spec
      let k_host : Kept := ⟨.Host, false, ts, seen.octets.val, .came, False⟩
      have hv1_eq : v1 = { v with held := v.held ++ [k_host], written := none } := by
        unfold v1 View.begin; rw [hwr]; simp only [Option.bind_some, hpo_some seen h_oread, Option.map_some, Option.toList_some]; rfl
      have hwhole_pkt : Whole seen.octets.val := hread_spec.whole
      have hseen_len_le : (Slice.len seen.octets).val ≤ sl.len.val := by
        have hle' := hread_spec.prefix_of.length_le
        rw [hs_oct_val, List.length_take, Nat.min_eq_left (by have := sl.octets.property; omega)] at hle'
        rw [Slice.len_val]; exact hle'
      have hlen1 : (Slice.len seen.octets).val ≤ MTU.val := Nat.le_trans hseen_len_le hlen_le
      have hseen_take : sl.octets.val.take (Slice.len seen.octets).val = seen.octets.val := by
        obtain ⟨rest, hrest⟩ := hread_spec.prefix_of
        have htk := congrArg (List.take seen.octets.val.length) hrest
        rw [List.take_left, hs_oct_val, List.take_take, Nat.min_eq_left (by change seen.octets.length ≤ sl.len.val; rw [← Slice.len_val]; exact hseen_len_le)] at htk
        rw [Slice.len_val]; exact htk.symm
      unfold memory.Slot.room at hrun; obtain ⟨s2, rback, hrm, hs2_val, hs2_len, hrback⟩ := Effect.Memory.slot_octets_mut_ok { sl with len := Slice.len seen.octets } hlen1
      rw [hrm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun; obtain ⟨hr_oct, hr_len, hr_orig, hr_time, _, _⟩ := hrback s2 hs2_len; obtain ⟨_, hq1, hget1⟩ := hqback (rback s2)
      have hrel1 : PassStateRel portsIn routesIn slotsIn LinkInv { s with queue := qback (rback s2), is_lent := false } v1 [k_host] := by
        rw [hv1_eq]; exact ⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le, hrel.core.rule_eq, hrel.core.id_eq, hrel.core.host_limit,
          hq1.valid.at_hand_lt, ⟨w, f, sil, v.held, hq1, rfl⟩, rfl, Link.portsLinkRel_of_frame henv.link_contract hrel.links (fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a ⟨x, hx, hxa⟩ => (List.mem_append.mp hx).elim (fun hm => Or.inl ⟨x, hm, hxa⟩) (fun hm => by rw [List.mem_singleton.mp hm] at hxa; rcases hxa with ⟨_, _, _, _, hst, _⟩; cases hst)⟩),
          hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits, goesAndWaitsReady_append_came (pollStateRel_to_pass_nil hrel).goes_waits (k := k_host) rfl rfl rfl rfl rfl,
          pollSlotsBaseReady_of_extra hrel.slots_base_ready rfl rfl rfl (fun x hx => by
            simp only [List.mem_append, List.mem_singleton] at hx; exact hx.elim Or.inl (fun hm => Or.inr (fun _ _ _ _ _ h => by rw [hm] at h; cases h)))⟩
      have hah1 : ∀ hat, AtHandRel ((slotsIn (qback (rback s2)).slots)[(qback (rback s2)).at_hand.val]'hat) k_host := fun hat => by
        rw [show (slotsIn (qback (rback s2)).slots)[(qback (rback s2)).at_hand.val]'hat = rback s2 from hget1]
        exact ⟨hr_len ▸ hlen1, by unfold slotOctets; rw [hr_len, hr_oct, hs2_val]; exact hseen_take, hr_orig.trans horig, hr_time.trans htime, False.elim⟩
      obtain ⟨v', sent, hst, hnf⟩ := pass_rel hPorts hRoutes hSlots henv false rfl (by rw [hv1_eq]) hwhole_pkt hrel1 hah1 rfl rfl (fun _ h => by cases h) hrun
      exact ⟨v', allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (hnf rfl ▸ hst.moves) trivial, passStateRel_nil_to_poll hst.rel⟩

end PassComposition

end RouterProofs.Contained.Top
