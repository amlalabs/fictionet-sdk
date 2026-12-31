import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollNetTraceConfigGen
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicPollJoinUdpLeave
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePermissionPermit

/-! # A reached state after a permission is given or ended

Every accepted datagram keeps its number, its row and its place. One from 0.0.0.0 may get
another check: a new permission on its port revokes it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- The model after a call that adds `run` and `items` and rewrites every queued entry by `g`. -/
abbrev PublicModel.udpRewritten (model : PublicModel p) (run : List RetainedUdpEvent)
    (items : List UdpPullHistoryItem) (g : PublicSourceEntry → PublicSourceEntry) : PublicModel p :=
  { model with
    udp := { model.udp with
      ordinary := model.udp.ordinary ++ run
      log := model.udp.log ++ items.map fun item => PublicUdpEvent.model (PublicUdpHistoryItem.layerEvent item)
      entries := model.udp.entries.map g }
    accepted := model.accepted.map (PublicUdpOrdinalEntry.mapSource g) }

theorem KeepsBootstraps.permittedOn (port : U16) : KeepsBootstraps (·.permittedOn port) where
  was e t' is_ := by
    cases e with
    | bootstrap t =>
      cases is_
      refine ⟨t, rfl, (t.permittedOn_occ port).1, ?_⟩
      unfold BootstrapUdpTracked.permittedOn
      split
      · split
        · exact .inr rfl
        · exact .inl rfl
      · exact .inl rfl
    | wildcard _ | named _ => cases is_
  place e :=
    have rewrite := publicSource_permittedOn_rewrite port
    ⟨congrArg (·.slot) (rewrite.occ e), rewrite.pos e⟩

/-- `PublicReached.udpRan` for a call that rewrites entries of the history by `g`. -/
theorem PublicReached.udpRewritten {next : p.UdpTable} (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (host : UdpHostItems items)
    (g : PublicSourceEntry → PublicSourceEntry) (keeps : ∀ e, (g e).occ = e.occ ∧ (g e).wait = e.wait)
    (keepsBoot : KeepsBootstraps g)
    (table : UdpSocketOccupiedTable p.udp next model.udpRows)
    (rooms : UdpRoomsMade p.udp next)
    (slot : UdpCallKept before.sockets.udp next)
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        model.udpRows next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged (model.udp.entries.map g) model.udp.refusal)
    (passes : UdpFinishNothing items) :
    (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
        call.Valid p model (model.udpRewritten run items g) (udpRanSeen run items)) ∧
      PublicReached p (before.withUdp next) (model.udpRewritten run items g) := by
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
  change (∀ {state : p.State} (call : PublicCall p before state), call.DeviceCalls [] → call.IpSteps [] →
      call.Valid p model { model with udp := history, accepted := accepted } (udpRanSeen run items)) ∧
    PublicReached p (before.withUdp next) { model with udp := history, accepted := accepted }
  have ordinals' : PublicUdpOrdinalAlignment accepted history tagged := ordinals.of_source_map g rfl rfl sends
  have numbers : accepted.map (·.accepted) = model.accepted.map (·.accepted) ++ [] := by
    rw [List.append_nil, List.map_map]; rfl
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.udpRows
      { before.sockets with udp := next } := ⟨by rw [lookups]; exact logged.map g keeps, _, tagged₀, st₀'⟩
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :=
    udpRan_seen_others (p := p) run items
  refine ⟨fun call device ip =>
    .stepless ?_ (none_ ▸ device) ip rfl rfl rfl rfl ⟨[], numbers.symm⟩ links ?_ ?_ ?_ ?_,
    reached.of_same_link rfl rfl rfl { reached.lower with } reached.tcp ⟨rows.carrier table ordinals'.source_positions,
      ⟨q', tagged, st', ordinals'⟩, ledger.imp fun owing held => ⟨held.1.map _ (PublicUdpOrdinalEntry.mapSource_stays
        fun e => (keeps e).1), ⟨held.2.1.slot.trans (by rw [slot.1]), fun id here => ?_⟩,
        (held.2.2.host host slot.1).source g⟩, rooms,
        (UdpLedgerKept.mapSource _ keepsBoot).order reached.udp.order⟩ ?_
      reached.synced⟩
  · obtain ⟨udpSteps, udps⟩ := udpRan_seen_udp (p := p) run items
    constructor <;> try exact .mapSource _ keepsBoot
    all_goals simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      history, items', UdpRowsMade.same]
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨entry, read, row⟩ := held.2.1.row id here
    exact ⟨entry.mapSource g, (List.getElem?_map ..).trans (congrArg _ read), slot.2.trans row⟩
  · obtain ⟨lower, ip, tcp, _, stays, crossed, H, below, written, linked, merge, answered⟩ := reached.crossed
    have through := below.items (items.map PublicUdpHistoryItem.layerEvent)
      (udpRan_host_items_cross host _)
    rw [List.map_map] at through
    refine ⟨lower, ip, tcp, st'.kept.toKept, stays, _, _, through, (written.kept numbers).quiet (fun item here => by
        obtain ⟨_, at_, rfl⟩ := List.mem_map.mp here
        exact passes _ at_), ?_,
      .second (items.map PublicUdpHistoryItem.layerEvent) merge
      (fun b here => by rw [(udpRan_host_items_below host).1] at here; cases here) (udpRan_host_items_below host).2,
      answered.on_second (udpRan_host_items_lifted host _ _ _ _ _ _)⟩
    constructor
    · rw [linked.1, came_append, (udpRan_host_items_lifted host _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (udpRan_host_items_lifted host _ _ _ _ _ _).2, List.append_nil]

theorem udpPermissionItems_host (slot : Usize) (out : Slice U8)
    (o : fictionet_interface_datagrams_with_ports.BootstrapOutcome) :
    UdpHostItems (udpPermitItems slot o out) ∧ UdpHostItems (udpEndItems slot out) ∧
      UdpFinishNothing (udpPermitItems slot o out) ∧ UdpFinishNothing (udpEndItems slot out) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro item here <;> rcases List.mem_cons.mp here with rfl | here
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | rfl
    | (obtain rfl := List.mem_singleton.mp here; first | exact .inr ⟨_, rfl⟩ | rfl)

/-- A permission, given or refused, writes no entry of the table, no port and no length. -/
theorem UdpPermitCall.facade {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} {capacity : Usize}
    (call : UdpPermitCall udp before handle answer after) (table : UdpSocketOccupiedTable udp before.udp capacity)
    (rooms : UdpRoomsMade udp before.udp) :
    UdpSocketOccupiedTable udp after.udp capacity ∧ UdpRoomsMade udp after.udp ∧
      after.udp = { before.udp with udp := after.udp.udp } ∧
      UdpCallKept before.udp after.udp := by
  refine ⟨(udpPermit_aged call).steady.occupied table storage.rows,
    rooms.steady_same (udpPermit_aged call).steady call.entries, ?_⟩
  cases call with
  | invalidHandle | refused => exact ⟨rfl, rfl, rfl⟩
  | again _ _ _ _ _ frame | fresh _ _ _ _ _ _ _ frame => rw [frame]; exact ⟨rfl, rfl, rfl⟩

/-- What a permitted call writes beside the UDP rows. -/
theorem UdpPermitCall.generation {TM UM TE UE B G C O U P Rows Addr : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {handle : sockets.UdpHandle} (call : UdpPermitCall udp before handle (.Ok ()) after) :
    facade.aux_gen_set before.config_gen true = ok after.config_gen ∧
      after = { before with udp := after.udp, config_gen := after.config_gen } := by
  cases call with
  | again _ _ _ _ gen frame | fresh _ _ _ _ _ _ gen frame => exact ⟨gen, by rw [frame]⟩

end StackGlue.Poll
