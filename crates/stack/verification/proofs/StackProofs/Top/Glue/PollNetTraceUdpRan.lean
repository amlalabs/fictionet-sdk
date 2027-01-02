import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollUdpPublicSocketsReused

/-! # Calls that reach the UDP layer and queue, send and report nothing

Such a call is, for the layer, host calls with their answers, as `TcpTop.CallsRan` is for
TCP. The UDP history goes on by exactly those, every accepted datagram stays at its
place, and the other layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The boundary items are calls from above and their answers. -/
def UdpHostItems (items : List UdpPullHistoryItem) : Prop :=
  ∀ item ∈ items, (∃ call, item = .above (.call call)) ∨ ∃ answer, item = .up (.answer answer)

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- What the call shows. -/
def udpRanSeen (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) : List (PublicObservation p) :=
  run.map .udpStep ++ items.map fun item => .udp (.model (PublicUdpHistoryItem.layerEvent item))

section Seen

open PublicObservation

variable (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem)

theorem udpRan_seen_udp : udpSteps (udpRanSeen (p := p) run items) = run ∧
    udps (udpRanSeen (p := p) run items) =
      items.map fun item => .model (PublicUdpHistoryItem.layerEvent item) := by
  constructor <;> simp [udpRanSeen, udpSteps, udps, List.filterMap_map]

theorem udpRan_seen_others : linkSteps (udpRanSeen (p := p) run items) = [] ∧
    links (udpRanSeen (p := p) run items) = [] ∧ ipSteps (udpRanSeen (p := p) run items) = [] ∧
    ips (udpRanSeen (p := p) run items) = [] ∧ tcpSteps (udpRanSeen (p := p) run items) = [] ∧
    tcps (udpRanSeen (p := p) run items) = [] ∧ udpEnds (udpRanSeen (p := p) run items) = [] ∧
    deviceLinkFrames (udpRanSeen (p := p) run items) = [] ∧ device (udpRanSeen (p := p) run items) = [] ∧
    framesRead (udpRanSeen (p := p) run items) = [] ∧ framesOverLimit (udpRanSeen (p := p) run items) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [udpRanSeen, linkSteps, links, ipSteps, ips, tcpSteps, tcps, udpEnds, deviceLinkFrames, device, framesRead,
      framesOverLimit]

end Seen

/-- Such items cross nothing below UDP. -/
theorem udpRan_host_items_lifted {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    {Ab' Rq' Ur' Rf' Q' A' : Type} (fa : _ → Ab') (fr : _ → Rq') (fu : _ → Ur') (ff : _ → Rf')
    (fq : _ → Q') (fx : _ → A') :
    came ((items.map PublicUdpHistoryItem.layerEvent).map (Ev.lift fa fr fu ff fq fx)) = [] ∧
      downs ((items.map PublicUdpHistoryItem.layerEvent).map (Ev.lift fa fr fu ff fq fx)) = [] := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    have tail := ih fun item here => host item (.tail _ here)
    rcases host head (.head _) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact tail

theorem udpRan_host_items_below {items : List UdpPullHistoryItem} (host : UdpHostItems items) :
    arrivals (items.map PublicUdpHistoryItem.layerEvent) = [] ∧
      faileds (items.map PublicUdpHistoryItem.layerEvent) = [] := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    have tail := ih fun item here => host item (.tail _ here)
    rcases host head (.head _) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact tail

theorem udpRan_host_items_cross {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (crossed : List PublicUdpHistoryItem) : CrossAfter crossed (items.map PublicUdpHistoryItem.layerEvent) := by
  induction items generalizing crossed with
  | nil => trivial
  | cons head rest ih =>
    refine ⟨?_, ih (fun item here => host item (.tail _ here)) _⟩
    rcases host head (.head _) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial

/-- No SEND comes back among them. -/
theorem UdpTooLongTold.host {UM U P Rows Addr : Type} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {accepted : List PublicUdpOrdinalEntry} {log : PublicUdpLog} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (told : UdpTooLongTold u accepted log ended owing) {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (slot : u'.send_error = u.send_error) :
    UdpTooLongTold u' accepted (log ++ items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)) ended owing :=
  told.passes (fun below => by
      have through := below.items (items.map PublicUdpHistoryItem.layerEvent) (udpRan_host_items_cross host _)
      rwa [List.map_map] at through)
    (fun why here => by
      obtain ⟨item, there, is_⟩ := List.mem_map.mp here
      rcases host item there with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is_) slot

/-- They finish no datagram. -/
def UdpFinishNothing (items : List UdpPullHistoryItem) : Prop :=
  ∀ item ∈ items, (PublicUdpHistoryItem.layerEvent item).finish = none

/-- Sockets that are asked to have other queues, and have them. -/
theorem UdpRefits.host {tells : Nat → Nat → Prop} {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
    (refits : UdpRefits tells run items) :
    UdpHostItems items := fun item here => by
  obtain ⟨_, _, _, rfl⟩ | rfl := refits.items item here
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]

theorem UdpRefits.finish {tells : Nat → Nat → Prop} {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
    (refits : UdpRefits tells run items) :
    UdpFinishNothing items := fun item here => by
  obtain ⟨_, _, _, rfl⟩ | rfl := refits.items item here <;> rfl

/-- The model after a call that adds `run` to UDP's ordinary history and `items` at its boundary. -/
abbrev PublicModel.udpRan (model : PublicModel p) (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) :
    PublicModel p :=
  { model with udp := { model.udp with
    ordinary := model.udp.ordinary ++ run
    log := model.udp.log ++ items.map fun item => PublicUdpEvent.model (PublicUdpHistoryItem.layerEvent item) } }

/-- What moves the history of any run at the state moves the one that the datagrams are numbered in. -/
theorem PublicUdpReached.moved {sockets : p.Sockets} (reached : PublicUdpReached p sockets model) {next : p.UdpTable}
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} {capacity : Usize}
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.udpRows sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        capacity next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged model.udp.entries
        model.udp.refusal) :
    ∃ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        capacity next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q tagged model.udp.entries
        model.udp.refusal ∧ PublicUdpOrdinalAlignment model.accepted model.udp tagged := by
  obtain ⟨q, tagged, st, ordinals⟩ := reached.aligned
  obtain ⟨q', st⟩ := moved q tagged st
  exact ⟨q', tagged, st, ordinals⟩

/-- The reached state after a call that adds `run` to the model and `items` at its
boundary and leaves `capacity` rows, and the receipt of any call that gave it and no device event. -/
theorem PublicReached.udpRanExact {next : p.UdpTable} {capacity : Usize} (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (table : UdpSocketOccupiedTable p.udp next capacity) (made : UdpRowsMade model.udpRows (rowsMade run) capacity)
    (rooms : UdpRoomsMade p.udp next)
    (slot : UdpCallKept before.sockets.udp next)
    (moved : ∃ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts capacity next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q tagged model.udp.entries
        model.udp.refusal ∧ PublicUdpOrdinalAlignment model.accepted model.udp tagged)
    (passes : UdpFinishNothing items := by intro _ here; cases here) :
    (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
        call.Valid p model { model.udpRan run items with udpRows := capacity } (udpRanSeen run items)) ∧
      PublicReached p (before.withUdp next) { model.udpRan run items with udpRows := capacity } := by
  let items' : PublicUdpLog := items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
  let history : PublicSourceHistory := { model.udp with
    ordinary := model.udp.ordinary ++ run, log := model.udp.log ++ items' }
  change (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
      call.Valid p model { model with udpRows := capacity, udp := history } (udpRanSeen run items)) ∧
    PublicReached p (before.withUdp next) { model with udpRows := capacity, udp := history }
  have log : history.log.model = model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent := by
    change PublicUdpLog.model (model.udp.log ++ items') = _
    rw [PublicUdpLog.model_append]
    congr 1
    simp [items', PublicUdpLog.model, List.filterMap_map]
  have lookups : history.log.lookups = model.udp.log.lookups := by
    change PublicUdpLog.lookups (model.udp.log ++ items') = _
    rw [PublicUdpLog.lookups_append]; simp [items', PublicUdpLog.lookups]
  have sends : history.log.sends = model.udp.log.sends := by
    change PublicUdpLog.sends (model.udp.log ++ items') = _
    rw [PublicUdpLog.sends_append]; simp [items', PublicUdpLog.sends]
  obtain ⟨⟨⟨logged, _⟩, _, _, _⟩, _, ledger, _⟩ := reached.udp
  obtain ⟨q', tagged, st', ordinals⟩ := moved
  rw [← log] at st'
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts capacity
      { before.sockets with udp := next } := ⟨by rw [lookups]; exact logged, _, tagged, st'⟩
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :=
    udpRan_seen_others (p := p) run items
  refine ⟨fun call device ip =>
    .stepless ?_ (none_ ▸ device) ip rfl rfl rfl rfl List.prefix_rfl links ?_ ?_ ?_ ?_,
    reached.of_same_link rfl rfl rfl { reached.lower with } reached.tcp ⟨rows.carrier table ordinals.source_positions,
      ⟨q', tagged, st', ⟨ordinals.sources, ordinals.ordinary, ordinals.owed, ordinals.sends.trans sends.symm⟩⟩,
      ledger.imp fun _ held => ⟨held.1, held.2.1.kept slot, held.2.2.host host slot.1⟩, rooms, reached.udp.order⟩ ?_
      reached.synced⟩
  · obtain ⟨udpSteps, udps⟩ := udpRan_seen_udp (p := p) run items
    constructor <;> simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      history, items', UdpLedgerKept.refl]
    exact made
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨lower, ip, tcp, _, stays, crossed, H, below, written, linked, merge, answered⟩ := reached.crossed
    have through := below.items (items.map PublicUdpHistoryItem.layerEvent)
      (udpRan_host_items_cross host _)
    rw [List.map_map] at through
    refine ⟨lower, ip, tcp, st'.kept.toKept, stays, _, _, through, written.quiet (fun item here => by
        obtain ⟨_, at_, rfl⟩ := List.mem_map.mp here
        exact passes _ at_), ?_,
      .second (items.map PublicUdpHistoryItem.layerEvent) merge
      (fun b here => by rw [(udpRan_host_items_below host).1] at here; cases here) (udpRan_host_items_below host).2,
      answered.on_second (udpRan_host_items_lifted host _ _ _ _ _ _)⟩
    constructor
    · rw [linked.1, came_append, (udpRan_host_items_lifted host _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (udpRan_host_items_lifted host _ _ _ _ _ _).2, List.append_nil]

#print axioms PublicReached.udpRanExact
end StackGlue.Poll
