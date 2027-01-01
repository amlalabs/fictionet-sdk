import RouterAcceptance.Native
import RouterProofs.Contained.Top.Moves
import RouterProofs.Contained.Top.QueueRel
import RouterProofs.Contained.Top.SendFromFrames
import RouterProofs.Contained.Top.SimpleCalls
import RouterProofs.Contained.Link.Contract
import RouterProofs.Contained.Packets.Header
import RouterProofs.Contained.Ways.Way
import RouterProofs.Effect.Places.Config
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Router.Basic
import FictionetRouter.Groups.router_Router_send_own_loop
import FictionetRouter.Groups.interface_Used_unanswered_loop
import Library

/-! # Step relations, contracts, and link-loop helpers for `router::Router::poll`

Defines `PollStateRel`, `PollQuietStep`, `PollStep`, `PollRun`, peer-module
contracts `PassStepContract` and `SendWaitingContract`, port-table update
lemmas, and fixpoint-induction refinements for `Used.unanswered_loop` and
`Router.send_own_loop`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## 1. State relation, recording deltas, and composable step relations -/

/-- Port address correspondence used by `CoreViewRel` during polling. -/
abbrev PollOwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop :=
  fun own addrs => List.Forall₂ Ways.CidrMatch own.list addrs

/-- Link state relation specialized to the router's concrete link type. -/
abbrev RouterLinkInv :=
  ∀ {R : Type}, Nat → PortSet → View R → Effect.Places.PLink → Prop

/-- Link mode options specialized to the router's concrete link type. -/
abbrev RouterLinkOpts :=
  Link.LinkModeOpts fictionet_layer_link.memory.RouterLink (Std.Array U32 4#usize)
    (Std.Array fictionet_layer_link.Neighbour 8#usize) (Std.Array fictionet_layer_link.nd.Own 8#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize) (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.nd.Dest6 8#usize) (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- Every IPv4 address owned by an active router port is a valid unicast IPv4 address. -/
def PollPortsV4Unicast {R : Type} (v : View R) : Prop :=
  ∀ (p : Nat) (addr : Octets) (n : Nat),
    v.Has p addr n → addr.length = 4 → Ways.IsUnicastOctets addr

/-- Host last-window bound and per-port ICMP rate-limiter invariants at `now` against `told`. -/
def PollPortLimits {D : Type} (ports : List (interface.Port D))
    (hostLim : fictionet_layer_ip.icmp.Limit) (now : Instant)
    (told : List (rules.Origin × Nat)) : Prop :=
  hostLim.last.val / 100 ≤ msOf now / 100 ∧
  ∀ (p : Usize) (used : interface.Used D),
    (ports[p.val]?).bind (fun pt : interface.Port D => pt.used) = some used →
      Ways.LimitBound used.limit (Messages.pastTimes (.Port p) told) ∧
      used.limit.last.val / 100 ≤ msOf now / 100

/-- Every waiting packet for `.Host` has `gone = 0`, and every waiting packet has a valid `View.Way`. -/
def PollWaitingReady {R : Type} (v : View R) : Prop :=
  ∀ k ∈ v.held, ∀ stop found hop gone asked,
    k.stage = .waits stop found hop gone asked →
    (hop = .Host → gone = 0) ∧ v.Way k.source k.made stop found

/-- Two port lists agree on every active port's ICMP rate limiter. -/
def PortsLimitEq {D : Type} (ps ps' : List (interface.Port D)) : Prop :=
  ∀ (j : Nat) (u' : interface.Used D),
    (ps'[j]?).bind (fun pt : interface.Port D => pt.used) = some u' →
    ∃ u : interface.Used D, (ps[j]?).bind (fun pt : interface.Port D => pt.used) = some u ∧ u'.limit = u.limit

/-- Full state relation preserved across polling phases. -/
structure PollStateRel {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU))
    (LinkInv : RouterLinkInv)
    (s : router.Router Ports Routes Slots R) (v : View R) : Prop where
  core : CoreViewRel portsIn routesIn slotsIn PollOwnRel s v
  links : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn s.table.ports) v
  lookups_nodup : (v.lookups.map Lookup.hop).Nodup
  now_nonneg : 0 ≤ v.now.micros.val
  ports_v4_unicast : PollPortsV4Unicast v
  port_limits : PollPortLimits (portsIn s.table.ports) s.table.limit v.now v.told
  waiting_ready : PollWaitingReady v
  slots_base_ready : PollSlotsBaseReady v

theorem pollWay_congr {R : Type} {v1 v2 : View R}
    (hports : v1.ports = v2.ports) (hroutes : v1.routes = v2.routes)
    (hinf : ∀ r ∈ v1.routes, inForce v1.now r = inForce v2.now r)
    {src : rules.Origin} {made : Bool} {a : Octets} {hop : rules.Hop}
    (hw : v1.Way src made a hop) : v2.Way src made a hop :=
  view_way_congr_inForce hports hroutes hinf hw

theorem pollWaitingReady_congr {R : Type} {v1 v2 : View R}
    (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes)
    (hinf : ∀ r ∈ v1.routes, inForce v1.now r = inForce v2.now r)
    (hheld : v2.held = v1.held) (h : PollWaitingReady v1) : PollWaitingReady v2 := fun k hk _ _ _ _ _ hst =>
  let ⟨hg, hw⟩ := h k (hheld ▸ hk) _ _ _ _ _ hst; ⟨hg, pollWay_congr hp hr hinf hw⟩

theorem pollPortsV4Unicast_of_ports_eq {R : Type} {v1 v2 : View R}
    (hp : v1.ports = v2.ports) (h : PollPortsV4Unicast v1) : PollPortsV4Unicast v2 :=
  fun p addr n hh hlen => h p addr n (by unfold View.Has View.At at hh ⊢; rw [hp]; exact hh) hlen

theorem portsLimitEq_refl {D : Type} (ps : List (interface.Port D)) : PortsLimitEq ps ps :=
  fun _ u' h => ⟨u', h, rfl⟩

theorem portsLimitEq_trans {D : Type} {ps1 ps2 ps3 : List (interface.Port D)}
    (h1 : PortsLimitEq ps1 ps2) (h2 : PortsLimitEq ps2 ps3) : PortsLimitEq ps1 ps3 :=
  fun j u2 hu2 => let ⟨u1, hu1, e1⟩ := h2 j u2 hu2; let ⟨u0, hu0, e0⟩ := h1 j u1 hu1; ⟨u0, hu0, e1.trans e0⟩

theorem portsLimitEq_of_write {D : Type} {ps ps' : List (interface.Port D)} {port : Usize}
    {o o' : Option (interface.Used D)}
    (ho : o = (ps[port.val]?).bind (·.used)) (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?)
    (heq : ps'[port.val]? =
      (ps[port.val]?).map fun pt => match pt.used with | none => ⟨none⟩ | some u => ⟨some (o'.getD u)⟩)
    (hlim : ∀ u u', o = some u → o' = some u' → u'.limit = u.limit) : PortsLimitEq ps ps' := by
  intro j u' hu'
  by_cases hj : j = port.val
  · subst hj; rw [heq] at hu'
    cases hp : ps[port.val]? with
    | none => rw [hp] at hu'; cases hu'
    | some pt =>
      rw [hp, Option.map_some, Option.bind_some] at hu'
      cases hpt : pt.used with
      | none => rw [hpt] at hu'; cases hu'
      | some u =>
        rw [hpt] at hu'; dsimp only at hu'; obtain rfl := Option.some.inj hu'
        have ho_some : o = some u := by rw [ho, hp, Option.bind_some, hpt]
        cases o' with
        | none => exact ⟨u, by rw [Option.bind_some, hpt], rfl⟩
        | some u1 => exact ⟨u, by rw [Option.bind_some, hpt], hlim u u1 ho_some rfl⟩
  · rw [hne j hj] at hu'; exact ⟨u', hu', rfl⟩

theorem pollPortLimits_of_limitEq {D : Type} {ps ps' : List (interface.Port D)}
    {hostLim : fictionet_layer_ip.icmp.Limit} {now now' : Instant} {told : List (rules.Origin × Nat)}
    (h : PollPortLimits ps hostLim now told) (hlim : PortsLimitEq ps ps')
    (hms : msOf now ≤ msOf now') : PollPortLimits ps' hostLim now' told := by
  have hdiv : msOf now / 100 ≤ msOf now' / 100 := by omega
  refine ⟨le_trans h.1 hdiv, fun p u' hu' => ?_⟩
  obtain ⟨u, hu, heq⟩ := hlim p.val u' hu'; obtain ⟨hb, hl⟩ := h.2 p u hu
  exact ⟨heq ▸ hb, by rw [heq]; exact le_trans hl hdiv⟩

theorem table_count_portsLimitEq {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)} {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn) (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (end_ : table.End)
    {t' : table.Table Ports Routes} (hrun : table.Table.count portRoom routeRoom t from_ end_ = ok t') :
    PortsLimitEq (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.count at hrun
  cases from_ with
  | Host => obtain rfl := Library.ok_inj hrun; exact portsLimitEq_refl _
  | Port port =>
    obtain ⟨_, _, o, _, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun s' => interface_at_mut_frame s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair] at hrun
    cases o with
    | none => obtain rfl := Library.ok_inj hrun; obtain ⟨_, _, hne, heq⟩ := hback none
              exact portsLimitEq_of_write ho hne heq (fun _ _ h => by cases h)
    | some _ =>
      cases end_ <;> (
        simp only [bind_ok, uncurry_apply_pair] at hrun
        obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
        obtain rfl := Library.ok_inj h1; obtain ⟨_, _, hne, heq⟩ := hback (some _)
        exact portsLimitEq_of_write ho hne heq (fun u u' hu hu' => by
          obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; rfl))

theorem table_one_goes_portsLimitEq {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)} {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn) (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (from_ : rules.Origin) {t' : table.Table Ports Routes}
    (hrun : table.Table.one_goes portRoom routeRoom t from_ = ok t') :
    PortsLimitEq (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.one_goes at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  simp only [lift, bind_ok] at h1; unfold table.Table.set_waiting at h1
  cases from_ with
  | Host => obtain rfl := Library.ok_inj h1; exact portsLimitEq_refl _
  | Port port =>
    obtain ⟨_, _, o, _, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun s' => interface_at_mut_frame s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair] at h1
    cases o with
    | none => obtain rfl := Library.ok_inj h1; obtain ⟨_, _, hne, heq⟩ := hback none
              exact portsLimitEq_of_write ho hne heq (fun _ _ h => by cases h)
    | some _ =>
      obtain rfl := Library.ok_inj h1; obtain ⟨_, _, hne, heq⟩ := hback (some _)
      exact portsLimitEq_of_write ho hne heq (fun u u' hu hu' => by
        obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; rfl)

/-- Agreement of two views on every non-link field preserved by own-frame emission. -/
structure ViewCoreEq {R : Type} (v v' : View R) : Prop where
  ports : v'.ports = v.ports
  routes : v'.routes = v.routes
  now : v'.now = v.now
  rule : v'.rule = v.rule
  numbered : v'.numbered = v.numbered
  told : v'.told = v.told
  held : v'.held = v.held
  written : v'.written = v.written
  coming : v'.coming = v.coming

theorem viewCoreEq_refl {R : Type} (v : View R) : ViewCoreEq v v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem viewCoreEq_trans {R : Type} {v1 v2 v3 : View R}
    (h1 : ViewCoreEq v1 v2) (h2 : ViewCoreEq v2 v3) : ViewCoreEq v1 v3 :=
  ⟨h2.ports.trans h1.ports, h2.routes.trans h1.routes, h2.now.trans h1.now,
   h2.rule.trans h1.rule, h2.numbered.trans h1.numbered, h2.told.trans h1.told,
   h2.held.trans h1.held, h2.written.trans h1.written, h2.coming.trans h1.coming⟩

private theorem move_preserves_static {R : Type} {rule : rules.Rule R} {v v' : View R}
    {out : List Sent} (h : Move rule v out v') :
    v'.ports = v.ports ∧ v'.routes = v.routes ∧ v'.now = v.now ∧ v'.written = v.written := by
  cases h with
  | reads | ends | tests | answers => exact ⟨rfl, rfl, rfl, rfl⟩
  | packet _ hs => cases hs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | asks _ hmay _ _ => cases hmay <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem moves_preserves_static {R : Type} {rule : rules.Rule R} {v v' : View R}
    {out : List Sent} (h : Moves rule v out v') :
    v'.ports = v.ports ∧ v'.routes = v.routes ∧ v'.now = v.now ∧ v'.written = v.written := by
  induction h with
  | none _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | next hm _ ih =>
    have h1 := move_preserves_static hm
    exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.1.trans h1.2.2.1, ih.2.2.2.trans h1.2.2.2⟩

theorem movesPerm_preserves_static {R : Type} {rule : rules.Rule R} {v v' : View R}
    {out : List Sent} (h : MovesPerm rule v out v') :
    v'.ports = v.ports ∧ v'.routes = v.routes ∧ v'.now = v.now ∧ v'.written = v.written := by
  obtain ⟨_, _, hm⟩ := h
  have h1 := moves_preserves_static hm
  exact h1

theorem moves_failed_subset {R : Type} {rule : rules.Rule R} {v v' : View R}
    {out : List Sent} (hm : Moves rule v out v') :
    ∀ x ∈ v.failed, x ∈ v'.failed := by
  induction hm with
  | none _ => intro _ hx; exact hx
  | next m _ ih =>
    intro x hx; apply ih
    cases m with
    | reads => exact List.mem_append_left _ hx
    | ends | tests | answers => exact hx
    | packet _ hs => cases hs <;> exact hx
    | asks _ hmay _ _ => cases hmay <;> exact hx

theorem movesPerm_failed_subset {R : Type} {rule : rules.Rule R} {v v' : View R}
    {out : List Sent} (h : MovesPerm rule v out v') :
    ∀ x ∈ v.failed, x ∈ v'.failed := by
  obtain ⟨_, _, hm⟩ := h
  have h1 := moves_failed_subset hm
  exact h1

theorem corePortsRel_to_portsAddrsRel {D R : Type} {ps : List (interface.Port D)} {v : View R}
    (hrel : CorePortsRel PollOwnRel ps v.ports) : Ways.PortsAddrsRel ps v := by
  refine ⟨hrel.1, fun p => ?_⟩
  have hr := hrel.2 p
  cases hp : ps[p]? with
  | none =>
    cases hv : v.ports[p]? with
    | none => trivial
    | some _ => rw [hp, hv] at hr; exact False.elim hr
  | some _ =>
    cases hv : v.ports[p]? with
    | none => rw [hp, hv] at hr; exact False.elim hr
    | some _ => rw [hp, hv] at hr; simp only [Option.bind_some, Option.join_some]; exact hr

theorem now_ms_eq_view_ms {Ports Routes R D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    {t : table.Table Ports Routes} {v : View R} {ms : U64}
    (hnow : t.now = v.now) (hms : table.Table.now_ms portRoom routeRoom t = ok ms) :
    ms.val = v.ms := by
  obtain ⟨ms0, hms0, hval⟩ := Ways.now_ms_eq_view_ms portRoom routeRoom t v hnow
  obtain rfl := Library.ok_inj (hms.symm.trans hms0)
  exact hval

theorem recordAt_of_onlyMeta {D : Type} {ps ps' : List (interface.Port (Recorded D))}
    (hmeta : Table.PortsOnlyMeta ps ps') (p : Nat) : recordAt ps' p = recordAt ps p := by
  have hm := hmeta.2 p; unfold recordAt
  cases h1 : ps[p]? <;> cases h2 : ps'[p]? <;> simp only [h1, h2] at hm
  · rfl
  · cases hm
  · cases hm
  · rename_i pt1 pt2; rcases pt1 with ⟨u1⟩; rcases pt2 with ⟨u2⟩
    cases u1 with
    | none => cases u2 with | none => rfl | some _ => dsimp only at hm; cases hm
    | some _ => cases u2 with | none => dsimp only at hm; cases hm | some _ => dsimp only at hm ⊢; rw [hm.1]

/-- Incoming frames appended to port `p`'s device record between states `s` and `s'`. -/
def cameDiff {Ports Routes Slots R D : Type}
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (s s' : router.Router Ports Routes Slots R) (p : Nat) : List Octets :=
  (recordAt (portsIn s'.table.ports) p).1.drop (recordAt (portsIn s.table.ports) p).1.length

theorem cameDiff_eq_of_append {Ports Routes Slots R D : Type}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {s s' : router.Router Ports Routes Slots R} {p : Nat} {d : List Octets}
    (h : (recordAt (portsIn s'.table.ports) p).1 = (recordAt (portsIn s.table.ports) p).1 ++ d) :
    cameDiff portsIn s s' p = d := by
  unfold cameDiff; rw [h, List.drop_left]

section StepDefs

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (rule : rules.Rule R)
  (portsIn : Ports → List (interface.Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (LinkInv : RouterLinkInv)

/-- Single-phase transition that receives no frames on any port (`came` unchanged). -/
structure PollQuietStep (s s' : router.Router Ports Routes Slots R)
    (v v' : View R) (sent : List Sent) : Prop where
  rel : PollStateRel portsIn routesIn slotsIn LinkInv s' v'
  moves : MovesPerm rule v sent v'
  no_hand : handedOver sent = []
  coming_eq : v'.coming = v.coming
  came_eq : ∀ p : Nat, (recordAt (portsIn s'.table.ports) p).1 = (recordAt (portsIn s.table.ports) p).1
  went_eq : ∀ p : Nat, (recordAt (portsIn s'.table.ports) p).2 =
    (recordAt (portsIn s.table.ports) p).2 ++ framesBy p sent

/-- General polling transition that may consume incoming frames and emit outgoing frames. -/
structure PollStep (s s' : router.Router Ports Routes Slots R) (v v' : View R)
    (cameDelta : Nat → List Octets) (sent : List Sent) : Prop where
  rel : PollStateRel portsIn routesIn slotsIn LinkInv s' v'
  moves : MovesPerm rule v sent v'
  no_hand : handedOver sent = []
  came_eq : ∀ p : Nat, (recordAt (portsIn s'.table.ports) p).1 =
    (recordAt (portsIn s.table.ports) p).1 ++ cameDelta p
  went_eq : ∀ p : Nat, (recordAt (portsIn s'.table.ports) p).2 =
    (recordAt (portsIn s.table.ports) p).2 ++ framesBy p sent

/-- Suffix-polymorphic polling refinement: for every remaining incoming stream `rem`,
starting with `coming p = cameDiff s s' p ++ rem p` yields a valid `PollStep` ending at `rem`. -/
def PollRun (s s' : router.Router Ports Routes Slots R) (v : View R) : Prop :=
  ∀ rem : Nat → List Octets,
    ∃ (v' : View R) (sent : List Sent),
      v'.coming = rem ∧
      PollStep rule portsIn routesIn slotsIn LinkInv s s'
        { v with coming := fun p => cameDiff portsIn s s' p ++ rem p } v'
        (cameDiff portsIn s s') sent

variable {rule portsIn routesIn slotsIn LinkInv}

theorem pollQuietStep_refl {s : router.Router Ports Routes Slots R} {v : View R}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) :
    PollQuietStep rule portsIn routesIn slotsIn LinkInv s s v v [] :=
  ⟨hrel, movesPerm_none rule v, rfl, rfl, fun _ => rfl, fun _ => by rw [framesBy_nil, List.append_nil]⟩

theorem pollQuietStep_trans {s0 s1 s2 : router.Router Ports Routes Slots R}
    {v0 v1 v2 : View R} {sent1 sent2 : List Sent}
    (h1 : PollQuietStep rule portsIn routesIn slotsIn LinkInv s0 s1 v0 v1 sent1)
    (h2 : PollQuietStep rule portsIn routesIn slotsIn LinkInv s1 s2 v1 v2 sent2) :
    PollQuietStep rule portsIn routesIn slotsIn LinkInv s0 s2 v0 v2 (sent1 ++ sent2) :=
  ⟨h2.rel, movesPerm_trans rule h1.moves h2.moves,
   by rw [handedOver_append, h1.no_hand, h2.no_hand]; rfl,
   h2.coming_eq.trans h1.coming_eq,
   fun p => (h2.came_eq p).trans (h1.came_eq p),
   fun p => by rw [h2.went_eq p, h1.went_eq p, framesBy_append, List.append_assoc]⟩

theorem pollStateRel_with_coming {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s : router.Router Ports Routes Slots R} {v : View R} (c : Nat → List Octets)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) :
    PollStateRel portsIn routesIn slotsIn LinkInv s { v with coming := c } :=
  ⟨⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le,
    hrel.core.rule_eq, hrel.core.id_eq, hrel.core.host_limit, hrel.core.at_hand_lt,
    hrel.core.queue_rel, hrel.core.written_rel⟩,
   Link.portsLinkRel_of_frame hc hrel.links (fun p => Link.portViewEq_with_coming p v c),
   hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits,
   pollWaitingReady_congr (v1 := v) (v2 := { v with coming := c }) rfl rfl (fun _ _ => rfl) rfl hrel.waiting_ready,
   pollSlotsBaseReady_congr (v1 := v) (v2 := { v with coming := c }) rfl rfl (fun _ _ => rfl) rfl hrel.slots_base_ready⟩

theorem pollRun_of_quiet {s s' : router.Router Ports Routes Slots R} {v : View R}
    (hquiet : ∀ c : Nat → List Octets,
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s s' { v with coming := c } v' sent) :
    PollRun rule portsIn routesIn slotsIn LinkInv s s' v := by
  intro rem
  obtain ⟨v', sent, hq⟩ := hquiet rem
  have hcd : cameDiff portsIn s s' = fun _ => [] :=
    funext fun p => cameDiff_eq_of_append (by rw [List.append_nil]; exact hq.came_eq p)
  have hpre : (fun p => cameDiff portsIn s s' p ++ rem p) = rem := by rw [hcd]; rfl
  refine ⟨v', sent, hq.coming_eq, ?_⟩
  rw [hpre]
  exact ⟨hq.rel, hq.moves, hq.no_hand, fun p => by rw [hcd, List.append_nil]; exact hq.came_eq p, hq.went_eq⟩

theorem pollRun_refl {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s : router.Router Ports Routes Slots R} {v : View R}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) :
    PollRun rule portsIn routesIn slotsIn LinkInv s s v :=
  pollRun_of_quiet fun c => ⟨_, [], pollQuietStep_refl (pollStateRel_with_coming hc c hrel)⟩

theorem pollRun_trans {s0 s1 s2 : router.Router Ports Routes Slots R} {v0 : View R}
    (h1 : PollRun rule portsIn routesIn slotsIn LinkInv s0 s1 v0)
    (h2 : ∀ v1, v1.written = v0.written →
      PollStateRel portsIn routesIn slotsIn LinkInv s1 v1 →
      PollRun rule portsIn routesIn slotsIn LinkInv s1 s2 v1) :
    PollRun rule portsIn routesIn slotsIn LinkInv s0 s2 v0 := by
  intro rem
  let rem1 : Nat → List Octets := fun p => cameDiff portsIn s1 s2 p ++ rem p
  obtain ⟨v1, sent1, hcom1, hst1⟩ := h1 rem1
  obtain ⟨v2, sent2, hcom2, hst2⟩ := h2 v1 (movesPerm_preserves_static hst1.moves).2.2.2 hst1.rel rem
  have hv1_eq : { v1 with coming := rem1 } = v1 := by cases v1; dsimp only at hcom1; rw [hcom1]
  rw [hv1_eq] at hst2
  have hcd : ∀ p, cameDiff portsIn s0 s2 p = cameDiff portsIn s0 s1 p ++ cameDiff portsIn s1 s2 p := fun p =>
    cameDiff_eq_of_append (by rw [hst2.came_eq p, hst1.came_eq p, List.append_assoc])
  have hfun : (fun p => cameDiff portsIn s0 s2 p ++ rem p) =
      (fun p => cameDiff portsIn s0 s1 p ++ rem1 p) := funext fun p => by rw [hcd p, List.append_assoc]
  refine ⟨v2, sent1 ++ sent2, hcom2, ?_⟩
  rw [hfun]
  exact ⟨hst2.rel, movesPerm_trans rule hst1.moves hst2.moves,
    by rw [handedOver_append, hst1.no_hand, hst2.no_hand]; rfl,
    fun p => by rw [hcd p, hst2.came_eq p, hst1.came_eq p, List.append_assoc],
    fun p => by rw [hst2.went_eq p, hst1.went_eq p, framesBy_append, List.append_assoc]⟩

end StepDefs

/-! ## 2. Peer-module contracts (`Pass` / `end_waits` and `send_waiting`) -/

section Contracts

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
  (portsIn : Ports → List (interface.Port (Recorded D)))
  (routesIn : Routes → List RouteBy) (slotsIn : Slots → List (memory.Slot MTU))
  (LinkInv : RouterLinkInv)

/-- Refinement obligations discharged by the packet-judging module (`Router.pass` and `Router.end_waits`). -/
structure PassStepContract : Prop where
  pass_fresh : ∀ (s after : router.Router Ports Routes Slots R) (v : View R) (port : Usize) (pkt : Octets),
      s.is_lent = false → v.written = none → Whole pkt →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      (∀ (hat : s.queue.at_hand.val < (slotsIn s.queue.slots).length),
        let sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hat
        sl.origin = .Port port ∧ sl.time = s.table.now ∧ sl.is_silent = false ∧
        sl.len.val ≤ MTU.val ∧ slotOctets sl = pkt) →
      router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s true = ok after →
      let v1 := { v with held := v.held ++ [⟨.Port port, false, v.now, pkt, .came, False⟩] }
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v1 v' sent
  end_waits : ∀ (s after : router.Router Ports Routes Slots R) (v : View R)
      (port : Usize) (lost : fictionet_core.addresses.Address)
      (reason : fictionet_interface_packets.UnreachableReason),
      s.is_lent = false → v.written = none → PollStateRel portsIn routesIn slotsIn LinkInv s v →
      (match reason with
       | .NoAnswer => ∀ was_asked : Bool,
          router.Router.may_ask portRoom routeRoom slotRoom rule (recording driver) s port lost = ok was_asked →
          was_asked = true →
          ∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms
       | .NoSource => ∀ no_src : Bool,
          router.Router.no_source6 portRoom routeRoom slotRoom rule (recording driver) s port = ok no_src →
          no_src = true →
          (octetsOf lost).length = 16 ∧
          ((∃ k ∈ v.held, k.Asked (port.val, octetsOf lost)) →
            ∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost)) ∧
          ∀ own ∈ v.own port.val, own.length = 16 → (port.val, own) ∈ v.failed
       | .PlaceNeeded => True) →
      router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason = ok after →
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent

/-- Refinement obligation discharged by the waiting-queue transmitter (`Router.send_waiting`). -/
structure SendWaitingContract (opts : RouterLinkOpts) : Prop where
  send_waiting : ∀ (s after : router.Router Ports Routes Slots R) (v : View R) (port : Usize),
      s.is_lent = false → v.written = none → PollStateRel portsIn routesIn slotsIn LinkInv s v →
      (∀ u, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link) →
      router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after →
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent ∧
        (∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v'.ms u.link)

end Contracts

/-! ## 3. Port-table update and pure packet/link helpers -/

section PortUpdates

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
  {LinkInv : RouterLinkInv}

private theorem corePortsRel_port_mut_used {D : Type}
    {ps : List (interface.Port (Recorded D))} {p : Nat} {used : interface.Used (Recorded D)}
    (ho : some used = (ps[p]?).bind (·.used)) :
    ∃ pt : interface.Port (Recorded D), ps[p]? = some pt ∧ pt.used = some used := by
  cases hp : ps[p]? with
  | none => rw [hp] at ho; cases ho
  | some pt => rw [hp, Option.bind_some] at ho; exact ⟨pt, rfl, ho.symm⟩

theorem corePortsRel_port_mut_update
    {ps ps' : List (interface.Port (Recorded D))} {vports : List (Option PortSet)}
    {port : Usize} {used used' : interface.Used (Recorded D)}
    (hrel : CorePortsRel PollOwnRel ps vports)
    (ho : some used = (ps[port.val]?).bind (·.used)) (hlen : ps'.length = ps.length)
    (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?)
    (heq : ps'[port.val]? =
      (ps[port.val]?).map fun pt => match pt.used with | none => ⟨none⟩ | some _ => ⟨some used'⟩)
    (hown : used'.own = used.own) : CorePortsRel PollOwnRel ps' vports := by
  refine ⟨hlen.trans hrel.1, fun j => ?_⟩
  by_cases hj : j = port.val
  · subst hj; obtain ⟨pt, hps, hpu⟩ := corePortsRel_port_mut_used ho
    have hr := hrel.2 port.val; rw [hps] at hr; rw [heq, hps, Option.map_some, hpu]
    cases hv : vports[port.val]? with
    | none => rw [hv] at hr; exact hr
    | some vp =>
      rw [hv] at hr; dsimp only at hr ⊢; rw [hpu] at hr; cases vp with
      | none => exact hr
      | some _ => dsimp only at hr ⊢; rw [hown]; exact hr
  · rw [hne j hj]; exact hrel.2 j

theorem portsLinkRel_port_mut_update {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {ps ps' : List (interface.Port (Recorded D))} {v v' : View R}
    {port : Usize} {used' : interface.Used (Recorded D)} {set : PortSet}
    (hrel : Link.PortsLinkRel LinkInv (fun u => u.link) ps v)
    (hat : v.At port.val set) (hvports : v'.ports = v.ports)
    (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?)
    (heq : ps'[port.val]? =
      (ps[port.val]?).map fun pt => match pt.used with | none => ⟨none⟩ | some _ => ⟨some used'⟩)
    (hframe : ∀ j, j ≠ port.val → Link.PortViewEq j v v')
    (hself : LinkInv port.val set v' used'.link) :
    Link.PortsLinkRel LinkInv (fun u => u.link) ps' v' := by
  intro j u' s' hu' hat'
  by_cases hj : j = port.val
  · subst hj
    have hsEq : s' = set := by
      unfold View.At at hat hat'; rw [hvports] at hat'
      exact Option.some.inj (Option.some.inj (hat'.symm.trans hat))
    subst hsEq; rw [heq] at hu'
    cases hp : ps[port.val]? with
    | none => rw [hp] at hu'; cases hu'
    | some pt =>
      rw [hp, Option.map_some, Option.bind_some] at hu'
      cases hpt : pt.used with
      | none => rw [hpt] at hu'; cases hu'
      | some _ => rw [hpt] at hu'; obtain rfl := Option.some.inj hu'; exact hself
  · rw [hne j hj] at hu'
    have hat0 : v.At j s' := by unfold View.At at hat' ⊢; rw [← hvports]; exact hat'
    exact hc.frame (hrel j u' s' hu' hat0) (hframe j hj)

theorem recordAt_port_mut_update
    {ps ps' : List (interface.Port (Recorded D))} {port : Usize}
    {used used' : interface.Used (Recorded D)}
    (ho : some used = (ps[port.val]?).bind (·.used))
    (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?)
    (heq : ps'[port.val]? =
      (ps[port.val]?).map fun pt => match pt.used with | none => ⟨none⟩ | some _ => ⟨some used'⟩) :
    (∀ j, j ≠ port.val → recordAt ps' j = recordAt ps j) ∧
    recordAt ps port.val = (used.device.came, used.device.went) ∧
    recordAt ps' port.val = (used'.device.came, used'.device.went) := by
  obtain ⟨⟨u⟩, hps, hpu⟩ := corePortsRel_port_mut_used ho
  dsimp only at hpu; subst hpu
  exact ⟨fun j hj => by unfold recordAt; rw [hne j hj],
    by unfold recordAt; rw [hps],
    by unfold recordAt; rw [heq, hps, Option.map_some]⟩

theorem pollQuietStep_of_port_onlyMeta (rule : rules.Rule R)
    {s : router.Router Ports Routes Slots R} {v : View R} {t' : table.Table Ports Routes}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hmeta : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t'.ports))
    (hlimEq : PortsLimitEq (portsIn s.table.ports) (portsIn t'.ports))
    (hrt : t'.routes = s.table.routes) (hidx : t'.index = s.table.index) (hnow : t'.now = s.table.now)
    (hexp : t'.expiry = s.table.expiry) (hlim : t'.limit = s.table.limit)
    (hid : t'.identification = s.table.identification) :
    PollQuietStep rule portsIn routesIn slotsIn LinkInv s { s with table := t' } v v [] :=
  ⟨⟨⟨corePortsRel_of_onlyMeta hrel.core.ports_rel hmeta, by rw [hrt, hidx]; exact hrel.core.routes_eq,
     hnow.trans hrel.core.now_eq, by rw [hexp]; exact hrel.core.expiry_le, hrel.core.rule_eq,
     by rw [hid]; exact hrel.core.id_eq, hlim.symm ▸ hrel.core.host_limit,
     hrel.core.at_hand_lt, hrel.core.queue_rel, hrel.core.written_rel⟩,
    Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hmeta, hrel.lookups_nodup,
    hrel.now_nonneg, hrel.ports_v4_unicast,
    hlim.symm ▸ pollPortLimits_of_limitEq hrel.port_limits hlimEq le_rfl, hrel.waiting_ready, hrel.slots_base_ready⟩,
   movesPerm_none rule v, rfl, rfl,
   fun p => congrArg Prod.fst (recordAt_of_onlyMeta hmeta p),
   fun p => by rw [framesBy_nil, List.append_nil]; exact congrArg Prod.snd (recordAt_of_onlyMeta hmeta p)⟩

theorem pollQuietStep_of_port_mut (rule : rules.Rule R) {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s : router.Router Ports Routes Slots R} {v v' : View R} {port : Usize} {set : PortSet}
    {used used' : interface.Used (Recorded D)} {ports' : Ports} {sent : List Sent}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (ho : some used = ((portsIn s.table.ports)[port.val]?).bind (·.used)) (hat : v.At port.val set)
    (hlen : (portsIn ports').length = (portsIn s.table.ports).length)
    (hne : ∀ j, j ≠ port.val → (portsIn ports')[j]? = (portsIn s.table.ports)[j]?)
    (heq : (portsIn ports')[port.val]? =
      ((portsIn s.table.ports)[port.val]?).map fun pt => match pt.used with | none => ⟨none⟩ | some _ => ⟨some used'⟩)
    (hown : used'.own = used.own) (hlim : used'.limit = used.limit) (hcore : ViewCoreEq v v')
    (hfr : ∀ j, j ≠ port.val → Link.PortViewEq j v v') (hl' : LinkInv port.val set v' used'.link)
    (hnd' : (v'.lookups.map Lookup.hop).Nodup) (hmv : Moves rule v sent v') (hnh : handedOver sent = [])
    (hcame : used'.device.came = used.device.came)
    (hwent : used'.device.went = used.device.went ++ framesBy port.val sent)
    (hother : ∀ j, j ≠ port.val → framesBy j sent = []) :
    PollQuietStep rule portsIn routesIn slotsIn LinkInv s
      { s with table := { s.table with ports := ports' } } v v' sent := by
  have hrec := recordAt_port_mut_update ho hne heq
  have hlimEq : PortsLimitEq (portsIn s.table.ports) (portsIn ports') :=
    portsLimitEq_of_write (o' := some used') ho hne
      (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with
        | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
      (fun u u' hu hu' => by obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; exact hlim)
  refine ⟨⟨⟨by rw [hcore.ports]; exact corePortsRel_port_mut_update hrel.core.ports_rel ho hlen hne heq hown,
      by rw [hcore.routes]; exact hrel.core.routes_eq, hrel.core.now_eq.trans hcore.now.symm,
      by rw [hcore.routes, hcore.now]; exact hrel.core.expiry_le, hrel.core.rule_eq.trans hcore.rule.symm,
      by rw [hcore.numbered]; exact hrel.core.id_eq, by rw [hcore.told]; exact hrel.core.host_limit,
      hrel.core.at_hand_lt, by rw [hcore.held]; exact hrel.core.queue_rel,
      by rw [hcore.written]; exact hrel.core.written_rel⟩,
     portsLinkRel_port_mut_update hc hrel.links hat hcore.ports hne heq hfr hl', hnd',
     by rw [hcore.now]; exact hrel.now_nonneg,
     pollPortsV4Unicast_of_ports_eq hcore.ports.symm hrel.ports_v4_unicast,
     by rw [hcore.now, hcore.told]; exact pollPortLimits_of_limitEq hrel.port_limits hlimEq le_rfl,
     pollWaitingReady_congr hcore.ports.symm hcore.routes.symm
       (fun _ _ => by rw [hcore.now]) hcore.held hrel.waiting_ready,
     pollSlotsBaseReady_congr hcore.ports.symm hcore.routes.symm
       (fun _ _ => by rw [hcore.now]) hcore.held hrel.slots_base_ready⟩,
    movesPerm_of_moves hmv, hnh, hcore.coming, ?_, ?_⟩
  · intro p; by_cases hp : p = port.val
    · subst hp; rw [hrec.2.2, hrec.2.1, hcame]
    · exact congrArg Prod.fst (hrec.1 p hp)
  · intro p; by_cases hp : p = port.val
    · subst hp; rw [hrec.2.2, hrec.2.1, hwent]
    · rw [hother p hp, List.append_nil]; exact congrArg Prod.snd (hrec.1 p hp)

end PortUpdates

private theorem moves_of_unawaitedLookupShrink_aux {R : Type} (rule : rules.Rule R) (p : Nat) :
    ∀ {xs ys : List Lookup} (_hsub : xs.Sublist ys) (pre : List Lookup) (v : View R),
      v.lookups = pre ++ ys → (v.lookups.map Lookup.hop).Nodup →
      (∀ l ∈ ys, l ∉ xs → l.hop.1 = p ∧ ∀ k ∈ v.held, ¬ k.Asked l.hop) →
      Moves rule v [] { v with lookups := pre ++ xs } ∧
      (∀ j, j ≠ p → (pre ++ ys).filter (fun l => decide (l.hop.1 = j)) =
        (pre ++ xs).filter (fun l => decide (l.hop.1 = j)))
  | _, _, .slnil, pre, v, hruns, _, _ => by
    have hvEq : { v with lookups := pre ++ [] } = v := by cases v; simp_all
    rw [hvEq]; exact ⟨Moves.none v, fun _ _ => rfl⟩
  | xs, a :: ys, .cons _ hsub, pre, v, hruns, hnd, hdrop => by
    have hnd_a : a ∉ xs := by
      rw [hruns, List.map_append, List.map_cons, List.nodup_append] at hnd
      intro hmem; exact (List.nodup_cons.mp hnd.2.1).1 (List.mem_map_of_mem (hsub.subset hmem))
    obtain ⟨hap, halone⟩ := hdrop a (List.mem_cons_self ..) hnd_a
    have h1 : Moves rule v [] { v with lookups := pre ++ ys } := moves_end_lookup rule hruns halone
    have hnd1 : ((pre ++ ys).map Lookup.hop).Nodup :=
      ((List.Sublist.append_left (List.sublist_cons_self a ys) pre).map Lookup.hop).nodup (hruns ▸ hnd)
    obtain ⟨h2, hfilt⟩ := moves_of_unawaitedLookupShrink_aux rule p hsub pre
      { v with lookups := pre ++ ys } rfl hnd1 (fun l hl hnx => hdrop l (List.mem_cons_of_mem a hl) hnx)
    refine ⟨moves_trans rule h1 h2, fun j hne => ?_⟩
    rw [← hfilt j hne, List.filter_append, List.filter_append, List.filter_cons]
    have hne' : a.hop.1 ≠ j := fun h => hne (h.symm.trans hap)
    simp only [hne', decide_false, Bool.false_eq_true, ↓reduceIte]
  | a :: xs, _ :: ys, .cons_cons _ hsub, pre, v, hruns, hnd, hdrop => by
    have hruns1 : v.lookups = (pre ++ [a]) ++ ys := by
      simpa only [List.append_assoc, List.singleton_append] using hruns
    obtain ⟨hmv, hfilt⟩ := moves_of_unawaitedLookupShrink_aux rule p hsub (pre ++ [a]) v hruns1 hnd
      (fun l hl hnx => hdrop l (List.mem_cons_of_mem a hl) fun hm => by
        rcases List.mem_cons.mp hm with rfl | ht
        · rw [hruns, List.map_append, List.map_cons, List.nodup_append] at hnd
          exact (List.nodup_cons.mp hnd.2.1).1 (List.mem_map_of_mem hl)
        · exact hnx ht)
    refine ⟨by simpa only [List.append_assoc, List.singleton_append] using hmv, fun j hne => ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using hfilt j hne

theorem moves_of_unawaitedLookupShrink {R : Type} (rule : rules.Rule R) {p : Nat}
    {v : View R} {lookups' : List Lookup}
    (hnd : (v.lookups.map Lookup.hop).Nodup)
    (hshrink : Link.UnawaitedLookupShrink p v lookups') :
    Moves rule v [] { v with lookups := lookups' } ∧
    (∀ j, j ≠ p → Link.PortViewEq j v { v with lookups := lookups' }) ∧
    (lookups'.map Lookup.hop).Nodup := by
  obtain ⟨hmv, hfilt⟩ := moves_of_unawaitedLookupShrink_aux rule p hshrink.1 [] v rfl hnd hshrink.2
  exact ⟨hmv, fun j hne => ⟨rfl, rfl, rfl, rfl, hfilt j hne, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩,
    (hshrink.1.map Lookup.hop).nodup hnd⟩

private theorem copy_packet_post {MTU : Usize} {slot slot1 : memory.Slot MTU}
    {bytes : Slice U8} {ver : U8} {isForOne isForOne' : Bool}
    (hrun : router.copy slot bytes ver isForOne = ok (.Packet isForOne', slot1)) :
    isForOne' = isForOne ∧
    ∃ seen : header.Seen,
      Packets.SeenSpec bytes seen ∧ seen.octets.length ≤ MTU.val ∧
      slot1.len.val = seen.octets.length ∧ slotOctets slot1 = seen.octets.val ∧
      (ver = 4#u8 → IsV4 seen.octets.val) ∧ (ver = 6#u8 → ¬ IsV4 seen.octets.val) := by
  unfold router.copy at hrun
  have hread := Packets.read_semantic bytes
  obtain ⟨o, ho, h1⟩ := Library.bind_ok_inv hrun
  rw [ho, WP.spec_ok] at hread
  cases o with
  | none => cases (Library.ok_pair_inj h1).1
  | some seen =>
    have hge20 : 20 ≤ seen.octets.length := RouterProofs.Effect.Header.validSeen_len_ge20 hread.valid
    obtain ⟨_, hpre⟩ := hread.prefix_of
    have h0_seen : 0 < seen.octets.val.length := by show 0 < seen.octets.length; omega
    have h0_bytes : 0 < bytes.length := by
      have := congrArg List.length hpre; simp only [List.length_append] at this
      show 0 < bytes.val.length; omega
    obtain ⟨b0, hb0, hb0_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 0#usize h0_bytes)
    obtain ⟨b0', hb0', h2⟩ := Library.bind_ok_inv h1
    obtain rfl := Library.ok_inj (hb0.symm.trans hb0')
    obtain ⟨sh, hsh, hsh_val, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    obtain ⟨sh', hsh', h3⟩ := Library.bind_ok_inv h2
    obtain rfl := Library.ok_inj (hsh.symm.trans hsh')
    by_cases hcond : ((sh = ver) && (Slice.len seen.octets <= MTU)) = true
    · rw [ite_eq_left hcond] at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hver_eq, hle_u⟩ := hcond
      have hfit : seen.octets.length ≤ MTU.val := by
        have h1' : (Slice.len seen.octets).val ≤ MTU.val := hle_u; rw [Slice.len_val] at h1'; exact h1'
      obtain ⟨sl1, hsl1, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨hcame, rfl⟩ := Library.ok_pair_inj h4
      have hisEq : isForOne' = isForOne := by cases hcame; rfl
      obtain ⟨sl1', hsl1', hlen1, hoct1, _, _, _, _, _⟩ := Effect.Memory.slot_fill_ok slot seen.octets hfit
      obtain rfl := Library.ok_inj (hsl1.symm.trans hsl1')
      have hbyte0 : byte seen.octets.val 0 / 16 = sh.val := by
        have hget0 : bytes.val[0]'h0_bytes = seen.octets.val[0]'h0_seen := by
          have := congrArg (fun l => l[0]?) hpre
          rw [List.getElem?_append_left h0_seen, List.getElem?_eq_getElem h0_seen,
            List.getElem?_eq_getElem h0_bytes] at this
          exact (Option.some.inj this).symm
        have hbyte0_val : byte seen.octets.val 0 = (seen.octets.val[0]'h0_seen).val := by
          simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_seen, Option.getD_some]
        have hb0_0 : b0 = bytes.val[0]'h0_bytes := hb0_eq
        have h16 : 2 ^ (4#i32).toNat = 16 := by decide
        rw [hbyte0_val, ← hget0, ← hb0_0, hsh_val, Nat.shiftRight_eq_div_pow, h16]
      refine ⟨hisEq, seen, hread, hfit, by rw [hlen1, Slice.len_val],
        by unfold slotOctets; rw [hlen1, Slice.len_val]; exact hoct1, ?_, ?_⟩
      · intro h4; unfold IsV4; rw [hbyte0, hver_eq, h4]; rfl
      · intro h6; unfold IsV4; rw [hbyte0, hver_eq, h6]; decide
    · rw [ite_eq_right hcond] at h3; cases (Library.ok_pair_inj h3).1

theorem keep_packet_spec {R : Type} {MTU : Usize} {slot sl1 : memory.Slot MTU}
    {v : View R} {set : PortSet} {frame : Octets}
    {arr : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device} {isForOne : Bool}
    (hpay : Link.ArrivalPayload set frame arr)
    (hkeep : router.keep slot arr = ok (.Packet isForOne, sl1)) :
    ∃ pkt : Octets,
      Whole pkt ∧ sl1.len.val ≤ MTU.val ∧ slotOctets sl1 = pkt ∧
      ((isForOne = false → Group (destination pkt) ∨ v.BroadcastAnywhere (destination pkt)) →
        v.Carries set frame pkt) := by
  unfold router.keep at hkeep
  cases arr with
  | Done | Held | Refused _ => cases (Library.ok_pair_inj hkeep).1
  | Up ti =>
    cases ti with
    | Address _ | Unreachable _ | Parameters _ => cases (Library.ok_pair_inj hkeep).1
    | Packet ii =>
      cases ii with
      | Failure _ => cases (Library.ok_pair_inj hkeep).1
      | Ipv4 _ link =>
        dsimp only at hkeep; rw [Effect.Router.is_to_one_ok, bind_ok] at hkeep
        obtain ⟨hifo, seen, hseen, hfit, hlen1, hoct1, hv4, _⟩ := copy_packet_post hkeep
        refine ⟨seen.octets.val, hseen.whole, by omega, hoct1, fun hmany =>
          Link.arrivalPayload_carries_v4 hpay hseen.prefix_of hseen.whole (hv4 rfl) fun hne => ?_⟩
        apply hmany; rw [hifo]
        cases link with
        | Unicast => exact (hne rfl).elim
        | Multicast | Broadcast => rfl
      | Ipv6 _ mcast =>
        dsimp only at hkeep
        obtain ⟨hifo, seen, hseen, hfit, hlen1, hoct1, _, hv6⟩ := copy_packet_post hkeep
        exact ⟨seen.octets.val, hseen.whole, by omega, hoct1, fun hmany =>
          Link.arrivalPayload_carries_v6 hpay hseen.prefix_of hseen.whole (hv6 rfl) fun hmc =>
            hmany (by rw [hifo, hmc]; rfl)⟩

private theorem filter_drop_middle_ne {α : Type} (f : α → Nat) {p j : Nat}
    (before others : List α) (x : α) (hx : f x = p) (hne : j ≠ p) :
    (before ++ x :: others).filter (fun y => decide (f y = j)) =
      (before ++ others).filter (fun y => decide (f y = j)) := by
  have hxj : f x ≠ j := fun h => hne (h.symm.trans hx)
  simp only [List.filter_append, List.filter_cons, hxj, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem filter_append_singleton_ne {α : Type} (f : α → Nat) {p j : Nat}
    (xs : List α) (x : α) (hx : f x = p) (hne : j ≠ p) :
    xs.filter (fun y => decide (f y = j)) = (xs ++ [x]).filter (fun y => decide (f y = j)) := by
  have hxj : f x ≠ j := fun h => hne (h.symm.trans hx)
  simp only [List.filter_append, List.filter_cons, List.filter_nil, hxj,
    decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem linkEmittedMove_props {R : Type} {p : Nat} {f : Octets} {v v' : View R}
    (hm : Link.LinkEmittedMove p f v v') :
    ViewCoreEq v v' ∧
    ((v.lookups.map Lookup.hop).Nodup → (v'.lookups.map Lookup.hop).Nodup) ∧
    (∀ j, j ≠ p → Link.PortViewEq j v v') := by
  cases hm with
  | @asks _ a _ _ hmay _ _ =>
    cases hmay with
    | @first before others _ _ hruns =>
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun hnd => by simpa only [hruns, List.map_append, List.map_cons] using hnd,
        fun j hne => ⟨rfl, rfl, rfl, rfl, ?_, rfl, filter_append_singleton_ne Prod.fst _ _ rfl hne, rfl, rfl, rfl, fun _ h => Or.inl h⟩⟩
      have hne' : p ≠ j := fun h => hne h.symm
      dsimp only; rw [hruns]
      simp only [List.filter_append, List.filter_cons, hne', decide_false, Bool.false_eq_true, ↓reduceIte]
    | @again before others hwanted =>
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id, fun j hne =>
        ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; rw [hwanted]; exact filter_drop_middle_ne Prod.fst before others (p, a) rfl hne,
         filter_append_singleton_ne Prod.fst _ _ rfl hne, rfl, rfl, rfl, fun _ h => Or.inl h⟩⟩
  | @tests _ a before others _ hun _ =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id, fun j hne =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       by dsimp only; rw [hun]; exact filter_drop_middle_ne Prod.fst before others (p, a) rfl hne,
       filter_append_singleton_ne Prod.fst _ _ rfl hne, rfl, fun _ h => Or.inl h⟩⟩
  | @answers _ q before others _ how _ =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id, fun j hne =>
      ⟨rfl, rfl, rfl, by dsimp only; rw [how]; exact filter_drop_middle_ne Prod.fst before others (p, q) rfl hne,
       rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩⟩

private theorem slice_index_mut_range_to_take (s : Slice U8) (len : Usize) (h : len.val ≤ s.length) :
    ∃ sub back, core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := len } = ok (sub, back) ∧
      sub.length = len.val ∧
      ∀ sub' : Slice U8, sub'.length = len.val → (back sub').val.take len.val = sub'.val := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h, ↓reduceIte]
  refine ⟨_, _, rfl, by simp [Slice.length, List.slice, Nat.min_eq_left h], fun sub' hs' => ?_⟩
  have hs'v : sub'.val.length = len.val := hs'
  have hmin : min sub'.val.length s.val.length = len.val := by
    have : s.val.length = s.length := rfl; omega
  simp only [Slice.from_val, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
  rw [hmin, List.take_append_of_le_length (by rw [List.length_take]; omega),
    List.take_take, Nat.min_self, List.take_of_length_le (by omega)]

theorem portViewEq_arrive_ne {R : Type} (v : View R) {p j : Nat} (set : PortSet) (f : Octets)
    (c : Nat → List Octets) (hne : j ≠ p) :
    Link.PortViewEq j v { v with
      coming := c, heard := v.heard ++ [(p, f)], owed := v.owed ++ [(p, f)],
      failed := v.failed ++ Link.readFailed v p set f } := by
  refine ⟨rfl, rfl, filter_append_singleton_ne Prod.fst v.heard (p, f) rfl hne,
    filter_append_singleton_ne Prod.fst v.owed (p, f) rfl hne, rfl, rfl, rfl, rfl, rfl, ?_, fun _ h => Or.inl h⟩
  dsimp only; rw [List.filter_append]
  have hnil : (Link.readFailed v p set f).filter (fun x => decide (x.1 = j)) = [] := by
    unfold Link.readFailed
    cases set.device.medium with
    | Ip => rfl
    | Ethernet =>
      induction ((v.own p).filter fun a => v.underTest p a && v.conflicts p f a) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.filter_cons, Ne.symm hne, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
  rw [hnil, List.append_nil]

theorem ways_addrOctets_eq_packets (a : fictionet_core.addresses.Address) :
    Ways.addrOctets a = Packets.addrOctets a := by
  cases a <;> rfl

/-! ## 4. Link loop refinements (`Used.unanswered_loop` and `Router.send_own_loop`) -/

private abbrev UnansweredPost {R D : Type} (rule : rules.Rule R) (LinkInv : RouterLinkInv)
    (opts : RouterLinkOpts) (port : Nat) (set : PortSet) (ms : U64) (used : interface.Used (Recorded D))
    (r : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason) × Recorded D × Effect.Places.PLink × Usize ×
      fictionet_layer_ip.given.GivenAddrs × fictionet_layer_ip.icmp.Limit × Counts × Usize × U64 × Bool × Bool) : Prop :=
  ∀ v : View R, ms.val = v.ms → (v.lookups.map Lookup.hop).Nodup → LinkInv port set v used.link →
    ∃ lookups',
      let v' := { v with lookups := lookups' }
      r.2.1 = used.device ∧ r.2.2.2.2.1 = used.own ∧ r.2.2.2.2.2.1 = used.limit ∧ Moves rule v [] v' ∧
      (∀ j, j ≠ port → Link.PortViewEq j v v') ∧ (v'.lookups.map Lookup.hop).Nodup ∧ LinkInv port set v' r.2.2.1 ∧
      (r.1 = none → r.2.2.1.owed_up_len = 0#usize) ∧
      (∀ lost reason, r.1 = some (lost, reason) →
        match reason with
        | .NoAnswer =>
          (∃ lk ∈ lookups', lk.hop = (port, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∨
          match lost with
          | .V4 _ => ∀ own ∈ v.own port, own.length ≠ 4
          | .V6 _ => fictionet_layer_link.nd.Nd.assigned_source Effect.Places.placesMem r.2.2.1.nd = ok 0#u128
        | .NoSource =>
          set.device.medium = .Ethernet ∧
          ∃ a : Std.Array U8 16#usize, lost = .V6 a ∧
            core.num.U128.from_be_bytes a ≠ 0#u128 ∧
            (((∃ k ∈ v.held, k.Asked (port, a.val)) → ∃ lk ∈ lookups', lk.hop = (port, a.val)) ∨
              opts.isKnown6 port (core.num.U128.from_be_bytes a))
        | .PlaceNeeded => True)

theorem used_unanswered_loop_moves {R D : Type} (rule : rules.Rule R)
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    (port : Nat) (hcan : opts.canPull port) (set : PortSet) (ms : U64) :
    ∀ used : interface.Used (Recorded D),
      Counted.OkThen (interface.Used.unanswered_loop ms used)
        (UnansweredPost rule LinkInv opts port set ms used) := by
  apply interface.Used.unanswered_loop.fixpoint_induct
    (motive := fun f => ∀ used : interface.Used (Recorded D),
      Counted.OkThen (f used) (UnansweredPost rule LinkInv opts port set ms used))
  · apply Lean.Order.admissible_pi; intro; apply Counted.okThen_func_admissible
  · intro _ ih used; rw [Counted.okThen_iff]; intro r hrun v hms hnd hlink; dsimp only at hrun
    obtain ⟨⟨p, l⟩, hp, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨p0, l0, lookups1, hp0, hsh1, hzero1, hunreach1, hl1⟩ := hc.pull ms hlink hcan hms
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hp.symm.trans hp0)
    obtain ⟨hmv1, hfr1, hnd1⟩ := moves_of_unawaitedLookupShrink rule hnd hsh1
    cases p with
    | Taken => obtain rfl := Library.ok_inj hrun; exact ⟨lookups1, rfl, rfl, rfl, hmv1, hfr1, hnd1, hl1, fun _ => hzero1 (Or.inr rfl), fun _ _ h => by cases h⟩
    | Nothing => obtain rfl := Library.ok_inj hrun; exact ⟨lookups1, rfl, rfl, rfl, hmv1, hfr1, hnd1, hl1, fun _ => hzero1 (Or.inl rfl), fun _ _ h => by cases h⟩
    | Up report =>
      cases report with
      | Unreachable u =>
        obtain rfl := Library.ok_inj hrun
        exact ⟨lookups1, rfl, rfl, rfl, hmv1, hfr1, hnd1, hl1, (fun h => by cases h), fun lost reason hsome => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome); exact hunreach1 u rfl⟩
      | Packet _ | Address _ | Parameters _ =>
        obtain ⟨lookups2, hdev, hown, hlim, hmv2, hfr2, hnd2, hl2, hzero2, hun2⟩ :=
          (Counted.okThen_iff _ _).mp (ih { used with link := l }) r hrun { v with lookups := lookups1 } hms hnd1 hl1
        exact ⟨lookups2, hdev, hown, hlim, moves_trans rule hmv1 hmv2, fun j hne => Link.portViewEq_trans (hfr1 j hne) (hfr2 j hne), hnd2, hl2, hzero2, hun2⟩

private abbrev SendOwnPost {Ports Routes R D : Type} (rule : rules.Rule R) (LinkInv : RouterLinkInv) (opts : RouterLinkOpts)
    (portMutBack : Option (interface.Used (Recorded D)) → table.Table Ports Routes) (port : Nat) (set : PortSet) (ms : U64) (used : interface.Used (Recorded D))
    (t' : table.Table Ports Routes) : Prop :=
  ∀ v : View R, ms.val = v.ms → (v.lookups.map Lookup.hop).Nodup → LinkInv port set v used.link → opts.sendGuard port v.ms used.link →
    ∃ used' v' sent,
      t' = portMutBack (some used') ∧ used'.own = used.own ∧ used'.limit = used.limit ∧
      used'.device.came = used.device.came ∧ used'.device.went = used.device.went ++ framesBy port sent ∧
      (∀ j, j ≠ port → framesBy j sent = []) ∧ handedOver sent = [] ∧ Moves rule v sent v' ∧ ViewCoreEq v v' ∧
      (∀ j, j ≠ port → Link.PortViewEq j v v') ∧ (v'.lookups.map Lookup.hop).Nodup ∧ LinkInv port set v' used'.link

theorem send_own_loop_moves {Ports Routes R D : Type} (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts} (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    (portMutBack : Option (interface.Used (Recorded D)) → table.Table Ports Routes) (port : Nat) (set : PortSet) (ms : U64) (now : Instant) :
    ∀ used : interface.Used (Recorded D), Counted.OkThen (router.Router.send_own_loop (recording driver) portMutBack ms now used)
      (SendOwnPost rule LinkInv opts portMutBack port set ms used) := by
  apply router.Router.send_own_loop.fixpoint_induct (motive := fun f => ∀ used, Counted.OkThen (f used) (SendOwnPost rule LinkInv opts portMutBack port set ms used))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih used; rw [Counted.okThen_iff]; intro t' hrun v hms hnd hlink hsg
    obtain ⟨⟨o, l⟩, hprep, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨o0, l0, hprep0, hl0, hsg0, hemitSpec⟩ := hc.prepare ms hlink hsg hms
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hprep.symm.trans hprep0)
    have hstop : ∀ (dev' : Recorded D) (l' : Effect.Places.PLink),
        t' = portMutBack (some { used with device := dev', link := l' }) → dev'.came = used.device.came → dev'.went = used.device.went → LinkInv port set v l' →
        ∃ used' v' sent, t' = portMutBack (some used') ∧ used'.own = used.own ∧ used'.limit = used.limit ∧
          used'.device.came = used.device.came ∧ used'.device.went = used.device.went ++ framesBy port sent ∧
          (∀ j, j ≠ port → framesBy j sent = []) ∧ handedOver sent = [] ∧ Moves rule v sent v' ∧ ViewCoreEq v v' ∧
          (∀ j, j ≠ port → Link.PortViewEq j v v') ∧ (v'.lookups.map Lookup.hop).Nodup ∧ LinkInv port set v' used'.link :=
      fun dev' l' ht1 hc1 hw1 hl1 =>
        ⟨{ used with device := dev', link := l' }, v, [], ht1, rfl, rfl, hc1, by rw [framesBy_nil, List.append_nil]; exact hw1,
         fun _ _ => rfl, rfl, Moves.none v, viewCoreEq_refl v, fun j _ => Link.portViewEq_refl j v, hnd, hl1⟩
    cases o with
    | none => exact hstop used.device l (Library.ok_inj h1).symm rfl rfl hl0
    | some own =>
      obtain ⟨⟨o1, tback⟩, htr, h2⟩ := Library.bind_ok_inv h1; unfold recording at htr; dsimp only at htr
      obtain ⟨⟨o1', dback⟩, _, htrOk⟩ := Library.bind_ok_inv htr; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj htrOk; simp only [Std.uncurry_apply_pair] at h2
      cases o1' with
      | none =>
        obtain ⟨l1, hdef, h3⟩ := Library.bind_ok_inv h2; obtain ⟨l1', hdef', hl1, _⟩ := hc.deferred ms hl0 hms
        obtain rfl := Library.ok_inj (hdef.symm.trans hdef'); exact hstop _ l1 (Library.ok_inj h3).symm rfl rfl hl1
      | some out =>
        dsimp only at h2
        by_cases hge : Slice.len out >= own.len
        · rw [ite_eq_left hge] at h2
          have hle : own.len.val ≤ out.length := by have h1' : (Slice.len out).val = out.length := Slice.len_val out; scalar_tac
          obtain ⟨s, idxBack, hidx0, hslen, htake0⟩ := slice_index_mut_range_to_take out own.len hle
          obtain ⟨⟨s0, idxBack0⟩, hidx, h3⟩ := Library.bind_ok_inv h2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hidx0.symm.trans hidx)
          obtain ⟨⟨l1, s1⟩, hemit, h4⟩ := Library.bind_ok_inv h3; obtain ⟨l1', s1', v1, hemit0, hs1len, hlmv, hl1, hsg1⟩ := hemitSpec own rfl s hslen
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hemit.symm.trans hemit0); obtain ⟨t1, hsend, h5⟩ := Library.bind_ok_inv h4
          unfold recording at hsend; dsimp only at hsend; obtain ⟨d1, _, hsendOk⟩ := Library.bind_ok_inv hsend; obtain rfl := Library.ok_inj hsendOk
          have hfilled : ((some (idxBack s1)).map (·.val.take own.len.val)).getD [] = s1.val := by simp only [Option.map_some, Option.getD_some]; exact htake0 s1 hs1len
          obtain ⟨hcore1, hnd1, hfr1⟩ := linkEmittedMove_props hlmv
          have hms1 : ms.val = v1.ms := by unfold View.ms; rw [hcore1.now]; exact hms
          obtain ⟨used', v2, sent2, ht', hown2, hlim2, hcame2, hwent2, hother2, hnh2, hmv2, hcore2, hfr2, hnd2, hl2⟩ :=
            (Counted.okThen_iff _ _).mp (ih { used with device := _, link := l1 }) t' h5 v1 hms1 (hnd1 hnd) hl1 hsg1
          refine ⟨used', v2, .frame port s1.val :: sent2, ht', hown2, hlim2, hcame2, ?_, ?_, by rw [handedOver_cons_frame, hnh2],
            Moves.next (hlmv.toMove rule) hmv2, viewCoreEq_trans hcore1 hcore2, fun j hj => Link.portViewEq_trans (hfr1 j hj) (hfr2 j hj), hnd2, hl2⟩
          · rw [hwent2, framesBy_cons_frame_same]; dsimp only; rw [hfilled, List.append_assoc, List.singleton_append]
          · intro j hj; rw [framesBy_cons_frame_ne (Ne.symm hj), hother2 j hj]
        · rw [ite_eq_right hge] at h2; obtain ⟨l1, hdef, h3⟩ := Library.bind_ok_inv h2; obtain ⟨l1', hdef', hl1, _⟩ := hc.deferred ms hl0 hms
          obtain rfl := Library.ok_inj (hdef.symm.trans hdef'); exact hstop _ l1 (Library.ok_inj h3).symm rfl rfl hl1

end RouterProofs.Contained.Top
