import StackProofs.Top.Glue.PollNetTraceFrame

/-! # Calls that reach the UDP layer and queue, send and report nothing

Such a call is, for the layer, host calls with their answers, as `TcpHostRan` is for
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

theorem udpRan_host_items_taken {items : List UdpPullHistoryItem} (host : UdpHostItems items) (b : Bl) :
    .offered b ∉ items.map PublicUdpHistoryItem.layerEvent := by
  intro here
  obtain ⟨item, mem, is⟩ := List.mem_map.mp here
  rcases host item mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is

/-- They finish no datagram. -/
def UdpFinishNothing (items : List UdpPullHistoryItem) : Prop :=
  ∀ item ∈ items, (PublicUdpHistoryItem.layerEvent item).finish = none

/-- The model after a call that adds `run` to UDP's ordinary history and `items` at its boundary. -/
abbrev PublicModel.udpRan (model : PublicModel p) (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) :
    PublicModel p :=
  { model with udp := { model.udp with
    ordinary := model.udp.ordinary ++ run
    log := model.udp.log ++ items.map fun item => PublicUdpEvent.model (PublicUdpHistoryItem.layerEvent item) } }

/-- The reached state after a call that adds `run` to the model and `items` at its
boundary, and the receipt of any call that gave it and no device event. -/
theorem PublicReached.udpRanExact {next : p.UdpTable} (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next)
    (slot : next.udp.send_error = before.sockets.udp.udp.send_error ∧
      next.udp.send_error_at = before.sockets.udp.udp.send_error_at)
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.lookups model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        model.base.udpRows next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged model.udp.entries
        model.udp.lookups model.udp.refusal)
    (passes : UdpFinishNothing items := by intro _ here; cases here) :
    (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
        call.Valid p model (model.udpRan run items) (udpRanSeen run items)) ∧
      PublicReached p (before.withUdp next) (model.udpRan run items) := by
  let items' : PublicUdpLog := items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
  let history : PublicSourceHistory := { model.udp with
    ordinary := model.udp.ordinary ++ run, log := model.udp.log ++ items' }
  change (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
      call.Valid p model { model with udp := history } (udpRanSeen run items)) ∧
    PublicReached p (before.withUdp next) { model with udp := history }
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
  obtain ⟨⟨⟨logged, q₀, tagged₀, st₀⟩, _, _, aligned⟩, ⟨q, tagged, st, ordinals⟩, ledger, _⟩ := reached.udp
  obtain ⟨_, st₀'⟩ := moved q₀ tagged₀ st₀
  obtain ⟨q', st'⟩ := moved q tagged st
  rw [← log] at st₀' st'
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.base.udpRows
      { before.sockets with udp := next } := ⟨by rw [lookups]; exact logged, _, tagged₀, st₀'⟩
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :=
    udpRan_seen_others (p := p) run items
  refine ⟨fun call device ip =>
    .stepless ?_ (none_ ▸ device) ip rfl rfl rfl List.prefix_rfl ?_ ?_ ?_ ?_,
    reached.of_same_link rfl rfl rfl { reached.lower with } reached.tcp ⟨rows.carrier table aligned,
      ⟨q', tagged, st', ⟨ordinals.sources, ordinals.ordinary, ordinals.owed, ordinals.sends.trans sends.symm⟩⟩,
      ledger.imp fun _ held => ⟨held.1, held.2.kept slot⟩, rooms⟩ ?_ reached.synced⟩
  · obtain ⟨udpSteps, udps⟩ := udpRan_seen_udp (p := p) run items
    constructor <;> simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      history, items']
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨lower, ip, tcp, _, crossed, H, below, written, linked, merge⟩ := reached.crossed
    have through := below.items (items.map PublicUdpHistoryItem.layerEvent)
      (udpRan_host_items_taken host)
    rw [List.map_map] at through
    refine ⟨lower, ip, tcp, st'.kept.toKept, _, _, through, written.quiet (fun item here => by
        obtain ⟨_, at_, rfl⟩ := List.mem_map.mp here
        exact passes _ at_), ?_,
      .second (items.map PublicUdpHistoryItem.layerEvent) merge
      (fun b here => by rw [(udpRan_host_items_below host).1] at here; cases here) (udpRan_host_items_below host).2⟩
    constructor
    · rw [linked.1, came_append, (udpRan_host_items_lifted host _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (udpRan_host_items_lifted host _ _ _ _ _ _).2, List.append_nil]

theorem PublicReached.udpRan {next : p.UdpTable} (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next)
    (slot : next.udp.send_error = before.sockets.udp.udp.send_error ∧
      next.udp.send_error_at = before.sockets.udp.udp.send_error_at)
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.lookups model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        model.base.udpRows next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged model.udp.entries
        model.udp.lookups model.udp.refusal)
    (passes : UdpFinishNothing items := by intro _ here; cases here) :
    ∃ after seen, (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
        call.Valid p model after seen) ∧ PublicReached p (before.withUdp next) after := by
  obtain ⟨valid, there⟩ := reached.udpRanExact host table rooms slot moved passes
  exact ⟨_, _, valid, there⟩

/-- A call on the UDP table that adds `run` to the model and `items` at its boundary. -/
theorem PublicCall.Steps.udpRan {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next)
    (slot : next.udp.send_error = before.sockets.udp.udp.send_error ∧
      next.udp.send_error_at = before.sockets.udp.udp.send_error_at)
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.lookups model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        model.base.udpRows next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged model.udp.entries
        model.udp.lookups model.udp.refusal)
    (passes : UdpFinishNothing items := by intro _ here; cases here)
    (ip : call.IpSteps [] := by exact rfl) :
    call.Steps model := by
  obtain ⟨after, seen, valid, there⟩ := PublicReached.udpRan reached host table rooms slot moved passes
  exact ⟨after, seen, valid call device ip, there⟩

#print axioms PublicReached.udpRanExact
#print axioms PublicReached.udpRan
#print axioms PublicCall.Steps.udpRan

end StackGlue.Poll
