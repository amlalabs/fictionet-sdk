import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollNetTraceUdpRecv
import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollNetTraceUdpPermission
import UdpLayer.Top.QuietHelpers

/-! # Public calls that emit no Link or IP log events

Helpers for public calls whose observations leave both Link's and IP's logs untouched.
Such a call shows no IP setting or commit event and no Link station or neighbour event. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp
open UdpLayerTop Machines Machines.Calls
open IpLayerTop LinkLayerForm
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

open private lifted_app_events app_events_below seen_tcp seen_others from StackProofs.Top.Glue.PollNetTraceTcpFrame
open private received_finish_nothing received_host_items from StackProofs.Top.Glue.PollNetTraceUdpRecv
open private seen_udp send_items_lifted send_items_below send_items_finish from StackProofs.Top.Glue.PollNetTraceUdpSendAccept

/-- An IP log event is neither a setting change nor a configuration commit. -/
def IpEvQuiet (e : IpNativeRoutedEv) : Prop :=
  (∀ ev, e ≠ .evolved (.setting ev)) ∧ (∀ c, e ≠ .evolved (.commit c))

/-- A Link log event is neither a station address change nor a taught neighbour. -/
def LinkEvQuiet (e : LinkConfigEv) : Prop :=
  (∀ a, e ≠ .directSetAddress a) ∧ (∀ a m clk, e ≠ .directLearn4 a m clk)

/-- What `seen` shows holds no IP setting or commit event and no Link station or neighbour event. -/
def PublicSeenQuiet {p : PublicProfile} (seen : List (PublicObservation p)) : Prop :=
  (∀ e ∈ PublicObservation.ipSteps seen, IpEvQuiet e) ∧
  (∀ e ∈ PublicObservation.linkSteps seen, LinkEvQuiet e)

/-- A call moves a reached state to a reached state with neither Link nor IP log events. -/
def PublicCall.ShowsNoLower {p : PublicProfile} {before after : p.State}
    (call : PublicCall p before after) (start : PublicModel p) : Prop :=
  ∃ next seen, call.Valid p start next seen ∧ PublicReached p after next ∧
    PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []

theorem PublicCall.ShowsNoLower.steps {p : PublicProfile} {before after : p.State}
    {call : PublicCall p before after} {start : PublicModel p}
    (shown : call.ShowsNoLower start) : call.Steps start :=
  let ⟨next, seen, valid, reached, _, _⟩ := shown
  ⟨next, seen, valid, reached⟩

theorem PublicCall.ShowsNoLower.quiet {p : PublicProfile} {before after : p.State}
    {call : PublicCall p before after} {start : PublicModel p}
    (shown : call.ShowsNoLower start) :
    ∃ next seen, call.Valid p start next seen ∧ PublicReached p after next ∧ PublicSeenQuiet seen := by
  obtain ⟨next, seen, valid, reached, noLink, noIp⟩ := shown
  exact ⟨next, seen, valid, reached,
    (fun e here => by rw [noIp] at here; cases here),
    (fun e here => by rw [noLink] at here; cases here)⟩

variable {p : PublicProfile} {before after : p.State} {model : PublicModel p}

/-- A call that shows nothing at all leaves both Link's and IP's logs untouched. -/
theorem PublicCall.ShowsNoLower.quietCall {call : PublicCall p before after} (device : call.DeviceCalls [])
    (reached : PublicReached p after model) (ip : call.IpSteps [] := by exact rfl) :
    call.ShowsNoLower model :=
  ⟨model, [], .quiet call device ip, reached, rfl, rfl⟩

/-- A call on the TCP table adds only TCP steps and events, leaving Link's and IP's logs untouched. -/
theorem PublicCall.ShowsNoLower.tcpRanOn {next : p.TcpTable} {iface : p.Iface}
    {call : PublicCall p before { before.withTcp next with ifaceState := iface }}
    (lower : PublicLowerReached p iface model)
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu
      (tcpAtMtu before.sockets.tcp.host model.base.mtu) calls (tcpAtMtu next.host model.base.mtu))
    (mtu : next.host.device_mtu = before.sockets.tcp.host.device_mtu ∨ next.host.device_mtu = model.base.mtu)
    (ip : call.IpSteps [] := by exact rfl) :
    call.ShowsNoLower model := by
  obtain ⟨steps, live⟩ := ran.related reached.tcp
  obtain ⟨linkSteps, links, ipSteps, ips, udpSteps, udps, ends, deviceFrames, none_, read, over⟩ :=
    seen_others (p := p) steps calls
  refine ⟨{ model with
      tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ tcpHostEvents calls },
    tcpRanSeen steps calls, .stepless ?_ (none_ ▸ device) ip rfl rfl rfl List.prefix_rfl ?_ ?_ ?_ ?_,
    ⟨?_, live, ?_, ?_, ?_⟩, linkSteps, ipSteps⟩
  · obtain ⟨tcpSteps, tcps⟩ := seen_tcp (p := p) steps calls
    constructor <;> simp only [linkSteps, links, ipSteps, ips, udpSteps, udps, ends, tcpSteps, tcps, List.append_nil]
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [tcpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · exact { lower with }
  · have udp := reached.udp.withTcp next
    exact ⟨udp.carrier, udp.aligned, udp.ledger, udp.rooms⟩
  · obtain ⟨lower, ip, _, udp, crossed, H, below, written, linked, merge⟩ := reached.crossed
    refine ⟨lower, ip, live.1, udp, crossed, _, below, written, ?_, .first (tcpHostEvents calls) merge ?_ ?_⟩
    · constructor
      · rw [linked.1, came_append, (lifted_app_events calls _ _ _ _ _ _).1, List.append_nil]
      · rw [linked.2, downs_append, (lifted_app_events calls _ _ _ _ _ _).2, List.append_nil]
    · intro b here; rw [(app_events_below calls).1] at here; cases here
    · exact (app_events_below calls).2
  · rcases mtu with hSame | hSet
    · exact reached.synced.imp hSame.trans id
    · exact .inl hSet

theorem PublicCall.ShowsNoLower.tcpRan {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu
      (tcpAtMtu before.sockets.tcp.host model.base.mtu) calls (tcpAtMtu next.host model.base.mtu))
    (mtu : next.host.device_mtu = before.sockets.tcp.host.device_mtu ∨ next.host.device_mtu = model.base.mtu)
    (ip : call.IpSteps [] := by exact rfl) :
    call.ShowsNoLower model :=
  .tcpRanOn (iface := before.ifaceState) reached.lower device reached ran mtu ip

/-- A call on the UDP table that adds `run` and `items` leaves Link's and IP's logs untouched. -/
theorem PublicReached.udpRan_quiet {next : p.UdpTable} (reached : PublicReached p before model)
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
        call.Valid p model after seen) ∧ PublicReached p (before.withUdp next) after ∧
      PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  let items' : PublicUdpLog := items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
  let history : PublicSourceHistory := { model.udp with
    ordinary := model.udp.ordinary ++ run, log := model.udp.log ++ items' }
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
  refine ⟨{ model with udp := history }, udpRanSeen run items, fun call device ip =>
    .stepless ?_ (none_ ▸ device) ip rfl rfl rfl List.prefix_rfl ?_ ?_ ?_ ?_,
    ⟨{ reached.lower with }, reached.tcp, ⟨rows.carrier table aligned,
      ⟨q', tagged, st', ⟨ordinals.sources, ordinals.ordinary, ordinals.owed, ordinals.sends.trans sends.symm⟩⟩,
      ledger.imp fun _ held => ⟨held.1, held.2.kept slot⟩, rooms⟩, ?_, reached.synced⟩, linkSteps, ipSteps⟩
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

theorem PublicCall.ShowsNoLower.udpRan {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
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
    call.ShowsNoLower model := by
  obtain ⟨after, seen, valid, there, noLink, noIp⟩ :=
    PublicReached.udpRan_quiet reached host table rooms slot moved passes
  exact ⟨after, seen, valid call device ip, there, noLink, noIp⟩

/-- `PublicReached.udpRewritten` keeping the fact that Link's and IP's logs are untouched. -/
theorem PublicReached.udpRewritten_quiet {next : p.UdpTable} (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (g : PublicSourceEntry → PublicSourceEntry) (keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next)
    (slot : next.udp.send_error = before.sockets.udp.udp.send_error ∧
      next.udp.send_error_at = before.sockets.udp.udp.send_error_at)
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.lookups model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        model.base.udpRows next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged (model.udp.entries.map g)
        model.udp.lookups model.udp.refusal)
    (passes : UdpFinishNothing items) :
    ∃ after seen, (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
        call.Valid p model after seen) ∧ PublicReached p (before.withUdp next) after ∧
      PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  let items' : PublicUdpLog := items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
  let history : PublicSourceHistory := { model.udp with
    ordinary := model.udp.ordinary ++ run, log := model.udp.log ++ items', entries := model.udp.entries.map g }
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
  obtain ⟨⟨⟨logged, q₀, tagged₀, st₀⟩, _, _, _⟩, ⟨q, tagged, st, ordinals⟩, ledger, _⟩ := reached.udp
  obtain ⟨_, st₀'⟩ := moved q₀ tagged₀ st₀
  obtain ⟨q', st'⟩ := moved q tagged st
  rw [← log] at st₀' st'
  let accepted := model.accepted.map (PublicUdpOrdinalEntry.mapSource g)
  have ordinals' : PublicUdpOrdinalAlignment accepted history tagged := ordinals.of_source_map g rfl rfl sends
  have numbers : accepted.map (·.accepted) = model.accepted.map (·.accepted) ++ [] := by
    rw [List.append_nil, List.map_map]; rfl
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.base.udpRows
      { before.sockets with udp := next } := ⟨by rw [lookups]; exact logged.map g keeps, _, tagged₀, st₀'⟩
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :=
    udpRan_seen_others (p := p) run items
  refine ⟨{ model with udp := history, accepted := accepted }, udpRanSeen run items, fun call device ip =>
    .stepless ?_ (none_ ▸ device) ip rfl rfl rfl ⟨[], numbers.symm⟩ ?_ ?_ ?_ ?_,
    ⟨{ reached.lower with }, reached.tcp, ⟨rows.carrier table ordinals'.source_positions,
      ⟨q', tagged, st', ordinals'⟩, ledger.imp fun owing held => ⟨held.1.map _ (PublicUdpOrdinalEntry.mapSource_stays
        fun e => (keeps e).1), ⟨held.2.slot.trans (by rw [slot.1]), fun id here => ?_⟩⟩, rooms⟩, ?_, reached.synced⟩,
    linkSteps, ipSteps⟩
  · obtain ⟨udpSteps, udps⟩ := udpRan_seen_udp (p := p) run items
    constructor <;> simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      history, items']
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨entry, read, row⟩ := held.2.row id here
    exact ⟨entry.mapSource g, (List.getElem?_map ..).trans (congrArg _ read), slot.2.trans row⟩
  · obtain ⟨lower, ip, tcp, _, crossed, H, below, written, linked, merge⟩ := reached.crossed
    have through := below.items (items.map PublicUdpHistoryItem.layerEvent)
      (udpRan_host_items_taken host)
    rw [List.map_map] at through
    refine ⟨lower, ip, tcp, st'.kept.toKept, _, _, through, (written.kept numbers).quiet (fun item here => by
        obtain ⟨_, at_, rfl⟩ := List.mem_map.mp here
        exact passes _ at_), ?_,
      .second (items.map PublicUdpHistoryItem.layerEvent) merge
      (fun b here => by rw [(udpRan_host_items_below host).1] at here; cases here) (udpRan_host_items_below host).2⟩
    constructor
    · rw [linked.1, came_append, (udpRan_host_items_lifted host _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (udpRan_host_items_lifted host _ _ _ _ _ _).2, List.append_nil]

/-- A UDP send acceptance leaves Link's and IP's logs untouched. -/
theorem PublicCall.ShowsNoLower.udpAccepted {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows) (rooms : UdpRoomsMade p.udp next)
    (slot : next.udp.send_error = before.sockets.udp.udp.send_error ∧
      next.udp.send_error_at = before.sockets.udp.udp.send_error_at) (s : PublicUdpSend) (pos : Nat)
    (accepted : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.lookups model.udp.refusal →
      ∃ run added queue, UdpSendAccepted p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows next.udp model.udp s pos tagged run added queue)
    (ip : call.IpSteps [] := by exact rfl) :
    call.ShowsNoLower model := by
  obtain ⟨⟨⟨logged, _⟩, _, _, _⟩, ⟨q, tagged, st, ordinals⟩, ledger, _⟩ := reached.udp
  obtain ⟨run, added, queue, events, _, _, holds, q', st'⟩ := accepted q tagged st
  let history : PublicSourceHistory := { model.udp with
    ordinary := model.udp.ordinary ++ run, log := model.udp.log ++ added
    entries := model.udp.entries ++ queue.sourceEntry.toList }
  have log : history.log.model = model.udp.log.model ++ added.model := PublicUdpLog.model_append _ _
  have lookups : history.log.lookups = model.udp.log.lookups := by
    change PublicUdpLog.lookups (model.udp.log ++ added) = _
    rw [PublicUdpLog.lookups_append, events.lookups, List.append_nil]
  have sends : history.log.sends = model.udp.log.sends ++ [s] := by
    change PublicUdpLog.sends (model.udp.log ++ added) = _
    rw [PublicUdpLog.sends_append, events.sends]
  rw [← log] at st'
  have aligned := ordinals.born (after := history) s pos queue rfl rfl sends
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.base.udpRows
      { before.sockets with udp := next } := by
    refine ⟨?_, _, _, st'⟩
    rw [lookups]
    intro i hop some_
    obtain ⟨e, here, rest⟩ := logged i hop some_
    exact ⟨e, List.mem_append_left _ here, rest⟩
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :
      PublicObservation.linkSteps (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.links (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.ipSteps (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.ips (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.tcpSteps (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.tcps (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.udpEnds (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.deviceLinkFrames (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.device (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.framesRead (udpSendSeen (p := p) run added) = [] ∧
      PublicObservation.framesOverLimit (udpSendSeen (p := p) run added) = [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [udpSendSeen, PublicObservation.linkSteps, PublicObservation.links, PublicObservation.ipSteps,
        PublicObservation.ips, PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udpEnds,
        PublicObservation.deviceLinkFrames, PublicObservation.device, PublicObservation.framesRead,
        PublicObservation.framesOverLimit]
  refine ⟨{ model with udp := history, accepted := model.accepted ++ [publicUdpOrdinalBirth s pos queue] },
    udpSendSeen run added, .stepless ?_ (none_ ▸ device) ip rfl rfl rfl
      (by rw [List.map_append]; exact List.prefix_append ..) ?_ ?_ ?_ ?_,
    ⟨{ reached.lower with }, reached.tcp,
      ⟨rows.carrier table aligned.source_positions, ⟨q', _, st', aligned⟩,
        ledger.imp fun _ held => ⟨held.1.born s pos queue holds, (held.2.kept slot).born _⟩, rooms⟩, ?_, reached.synced⟩,
    linkSteps, ipSteps⟩
  · obtain ⟨udpSteps, udps⟩ := seen_udp (p := p) run added
    constructor <;> simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      history]
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpSendSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨lower, ip, tcp, _, crossed, H, below, written, linked, merge⟩ := reached.crossed
    refine ⟨lower, ip, tcp, st'.kept.toKept, _, _, events.crossed below, (written.quiet (send_items_finish events.model)).born _, ?_,
      .second added.model merge
      (fun b here => by rw [(send_items_below events.model).1] at here; cases here) (send_items_below events.model).2⟩
    constructor
    · rw [linked.1, came_append, (send_items_lifted events.model _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (send_items_lifted events.model _ _ _ _ _ _).2, List.append_nil]

/-- Taking the first datagram of a UDP row leaves Link's and IP's logs untouched. -/
theorem PublicCall.ShowsNoLower.udpTaken {handle : sockets.UdpHandle} {slot : Usize} {row : Socket p.U p.P}
    {back : Option (Socket p.U p.P) → p.Rows} {rx' : Queue p.U p.P} {m : Meta} {rest : List Meta} {met : Slice Meta}
    {pay : Slice U8}
    {call : PublicCall p before (before.withUdp (udpRowPut before.sockets.udp back { row with rx := rx' }))}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (head : UdpHeadFound p.udp before.sockets.udp handle slot row back m rest met pay)
    (popped : UdpHeadPopped p.udp row rx' rest met pay)
    (ip : call.IpSteps [] := by exact rfl) : call.ShowsNoLower model := by
  have received := reached.udp.carrier.rows.received p.storage.udpLayer head popped
  obtain ⟨run, run', copied, record, _⟩ := received.recorded
  refine .udpRan (ip := ip) (passes := received_finish_nothing slot) device reached
    (run := (udpReceivedEvents slot row m pay run run' copied).ordinary)
    (received_host_items slot (row := row) (m := m) (pay := pay) (run := run) (run' := run') (copied := copied))
    (reached.udp.carrier.table.rowWritten rfl received.write rfl)
    (reached.udp.rooms.sameEntries rfl fun i old read => ?_) ⟨rfl, rfl⟩ fun q tagged st => ?_
  · by_cases hit : i = slot
    · subst hit
      obtain rfl := Option.some.inj (Library.ok_inj (received.write.read.symm.trans read))
      exact ⟨_, received.write.written, rfl⟩
    · exact ⟨old, (received.write.other i hit).trans read, rfl⟩
  have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
  have bound : row.port ≠ 0#u16 := by
    have inside : slot.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (head.read.symm.trans (p.storage.udpLayer.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
    obtain ⟨_, _, _, rx⟩ := (st.body.fifo slot row inside head.read).rx
    exact UdpLayerTop.rxQueue_bound_of_cons rx head.view
  exact st.datagram_taken rows received.write bound record

/-- A UDP call that leaves every row reading the same leaves Link's and IP's logs untouched. -/
theorem PublicCall.ShowsNoLower.udpSameRows {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (facade : next = { before.sockets.udp with udp := next.udp })
    (same_ : UdpRowsExtEq p.udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.udp next.udp)
    (ip : call.IpSteps [] := by exact rfl) :
    call.ShowsNoLower model := by
  have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
  refine .udpRan (ip := ip) device reached (run := []) (items := []) (fun _ here => nomatch here)
    (reached.udp.carrier.table.framed rows facade (same_.sourceFrame _))
    (reached.udp.rooms.sameEntries (by rw [facade]) fun i row read => ⟨row, (same_.rowEq i).trans read, rfl⟩)
    (by rw [same_.sameFields]; exact ⟨rfl, rfl⟩) fun q tagged st => ⟨q, ?_⟩
  have framed := (st.framed rows (same_.sourceFrame _)).2 (by rw [same_.sameFields])
  simpa using framed

/-- A UDP receive that found nothing leaves Link's and IP's logs untouched. -/
theorem PublicCall.ShowsNoLower.udpNothing {next : p.UdpTable} {handle : sockets.UdpHandle}
    {why : sockets.udp.UdpRecvError} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (none_ : UdpNoHead p.udp before.sockets.udp handle why next)
    (ip : call.IpSteps [] := by exact rfl) : call.ShowsNoLower model := by
  cases none_ with
  | stale | missing => exact .quietCall device reached ip
  | empty _ read access =>
    exact .udpSameRows (ip := ip) device reached rfl (.of_row_write_same p.storage.udpLayer.rows read access)

#print axioms PublicCall.ShowsNoLower.quiet
#print axioms PublicCall.ShowsNoLower.tcpRanOn
#print axioms PublicCall.ShowsNoLower.udpRan
#print axioms PublicCall.ShowsNoLower.udpAccepted
#print axioms PublicCall.ShowsNoLower.udpTaken

end StackGlue.Poll
