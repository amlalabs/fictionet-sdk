import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollNetTraceConfigGen
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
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

/-- The entries are as they were, and so is the length of every row's send queue. -/
theorem UdpSocketOccupiedTable.rewritten {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us us' : sockets.udp.UdpSockets UM UE U P Rows Addr} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) (facade : us'.entries = us.entries ∧ us'.count = us.count ∧ us'.set = us.set)
    (count : (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows)
    (rows : ∀ i new, (udpRowsOf udp).row us'.udp.rows i = ok (some new) →
      ∃ old, (udpRowsOf udp).row us.udp.rows i = ok (some old) ∧ new.tx.len = old.tx.len) :
    UdpSocketOccupiedTable udp us' capacity := by
  obtain ⟨entries, read, length, occupied, all⟩ := table.backing
  refine ⟨count.trans table.rowCount, entries, by rw [facade.1]; exact read, length, by rw [facade.2.1]; exact occupied,
    fun i entry inside here => ?_⟩
  have old := all i entry inside here
  revert old
  cases entry.state with
  | Named => rw [facade.2.2]; exact id
  | Leaving => exact id
  | Free =>
    refine fun ⟨zero, empty⟩ => ⟨zero, fun sock now => ?_⟩
    obtain ⟨old, was, same_⟩ := rows i sock now
    rw [same_]; exact empty old was

/-- The model after a call that adds `run` and `items` and rewrites every queued entry by `g`. -/
abbrev PublicModel.udpRewritten (model : PublicModel p) (run : List RetainedUdpEvent)
    (items : List UdpPullHistoryItem) (g : PublicSourceEntry → PublicSourceEntry) : PublicModel p :=
  { model with
    udp := { model.udp with
      ordinary := model.udp.ordinary ++ run
      log := model.udp.log ++ items.map fun item => PublicUdpEvent.model (PublicUdpHistoryItem.layerEvent item)
      entries := model.udp.entries.map g }
    accepted := model.accepted.map (PublicUdpOrdinalEntry.mapSource g) }

/-- `PublicReached.udpRan` for a call that rewrites entries of the history by `g`. -/
theorem PublicReached.udpRewritten {next : p.UdpTable} (reached : PublicReached p before model)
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
  have rows : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.base.udpRows
      { before.sockets with udp := next } := ⟨by rw [lookups]; exact logged.map g keeps, _, tagged₀, st₀'⟩
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, none_, read, over⟩ :=
    udpRan_seen_others (p := p) run items
  refine ⟨fun call device ip =>
    .stepless ?_ (none_ ▸ device) ip rfl rfl rfl ⟨[], numbers.symm⟩ ?_ ?_ ?_ ?_,
    ⟨{ reached.lower with }, reached.tcp, ⟨rows.carrier table ordinals'.source_positions,
      ⟨q', tagged, st', ordinals'⟩, ledger.imp fun owing held => ⟨held.1.map _ (PublicUdpOrdinalEntry.mapSource_stays
        fun e => (keeps e).1), ⟨held.2.slot.trans (by rw [slot.1]), fun id here => ?_⟩⟩, rooms⟩, ?_, reached.synced⟩⟩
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

theorem udpPermissionItems_host (slot : Usize) (out : Slice U8)
    (o : fictionet_interface_datagrams_with_ports.BootstrapOutcome) :
    UdpHostItems (udpPermitItems slot o out) ∧ UdpHostItems (udpEndItems slot out) ∧
      UdpFinishNothing (udpPermitItems slot o out) ∧ UdpFinishNothing (udpEndItems slot out) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro item here <;> rcases List.mem_cons.mp here with rfl | here
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | rfl
    | (obtain rfl := List.mem_singleton.mp here; first | exact .inr ⟨_, rfl⟩ | rfl)

/-- No entry's reservation stands after the end that did not stand before with the same
text, and no row lost its port. -/
theorem UdpEndCall.rooms_made {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpEndCall udp before handle answer after)
    (rooms : UdpRoomsMade udp before.udp) : UdpRoomsMade udp after.udp := by
  have each : ∀ {slot entry}, UdpSplitEntryWritten udp before.udp.entries after.udp.entries slot entry
        (udpEntryEnded entry) →
      (∀ j row, (udpRowsOf udp).row before.udp.udp.rows j = ok (some row) →
        ∃ next, (udpRowsOf udp).row after.udp.udp.rows j = ok (some next) ∧ next.port = row.port) →
      UdpRoomsMade udp after.udp := by
    intro slot entry wrote rows
    obtain ⟨old, new, readOld, readNew, was, is_⟩ := wrote
    refine rooms.carried fun new' j here read at_ stands => ?_
    obtain rfl := Library.ok_inj (readNew.symm.trans read)
    rw [is_] at at_
    by_cases same_ : slot.val = j.val
    · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at at_
      obtain rfl := Option.some.inj at_
      refine ⟨old, entry, readOld, by rw [← same_]; exact was, ?_, rows j⟩
      unfold udpEntryEnded at stands ⊢
      cases source : entry.pending.source <;> simp only [source] at stands ⊢
      exact (stands rfl).elim
    · rw [List.getElem?_set_ne same_] at at_
      exact ⟨old, here, readOld, at_, rfl, rows j⟩
  cases call with
  | invalidHandle => exact rooms
  | noRow _ _ wrote frame => exact each wrote fun j row read => ⟨row, by rw [frame]; exact read, rfl⟩
  | @ended _ slot entry row _ rows wrote frame =>
    refine each wrote fun j old read => ?_
    by_cases here : j = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (rows.read.symm.trans read))
      exact ⟨_, rows.wrote, rfl⟩
    · exact ⟨old, (rows.other j here).trans read, rfl⟩

theorem UdpEndCall.occupied {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} {capacity : Usize}
    (call : UdpEndCall udp before handle answer after) (table : UdpSocketOccupiedTable udp before.udp capacity)
    (minted : handle.tag ≠ 0#u64) : UdpSocketOccupiedTable udp after.udp capacity := by
  have same_ : ∀ entry : sockets.UdpEntry, (udpEntryEnded entry).state = entry.state ∧
      (udpEntryEnded entry).tag = entry.tag ∧ (udpEntryEnded entry).generation = entry.generation := by
    intro entry; unfold udpEntryEnded; split <;> exact ⟨rfl, rfl, rfl⟩
  cases call with
  | invalidHandle => exact table
  | noRow selected _ wrote frame =>
    exact UdpSlotWritten.occupied ⟨wrote, fun j _ => by rw [frame]⟩ table (by rw [frame]) (by rw [frame])
      (by rw [frame]) (selected.named table minted) (same_ _).1 (same_ _).2.1 (same_ _).2.2
  | ended selected rows wrote frame =>
    exact UdpSlotWritten.occupied ⟨wrote, rows.other⟩ table (by rw [frame]) (by rw [frame]) rows.count
      (selected.named table minted) (same_ _).1 (same_ _).2.1 (same_ _).2.2

/-- A permission, given or refused, writes no entry of the table, no port and no length. -/
theorem UdpPermitCall.facade {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} {capacity : Usize}
    (call : UdpPermitCall udp before handle answer after) (table : UdpSocketOccupiedTable udp before.udp capacity)
    (views : ∀ i row, (udpRowsOf udp).row before.udp.udp.rows i = ok (some row) →
      ∃ es met pay, UdpTxView udp.fictionet_layer_udpmemoryMemoryInst row.tx es met pay)
    (rooms : UdpRoomsMade udp before.udp) :
    UdpSocketOccupiedTable udp after.udp capacity ∧ UdpRoomsMade udp after.udp ∧
      after.udp = { before.udp with udp := after.udp.udp } ∧
      (after.udp.udp.send_error = before.udp.udp.send_error ∧
        after.udp.udp.send_error_at = before.udp.udp.send_error_at) := by
  have laws := storage.rows
  have rewritten : ∀ {f}, UdpRowsRechecked udp.fictionet_layer_udpmemoryMemoryInst f before.udp.udp.rows
        after.udp.udp.rows → after.udp = { before.udp with udp := after.udp.udp } →
      UdpSocketOccupiedTable udp after.udp capacity ∧ UdpRoomsMade udp after.udp := by
    intro f kept facade
    refine ⟨table.rewritten ⟨by rw [facade], by rw [facade], by rw [facade]⟩ kept.count fun i new now => ?_,
      rooms.sameEntries (by rw [facade]) fun i row read => ?_⟩
    · obtain ⟨o, _, was, _⟩ := laws.1 before.udp.udp.rows i
      cases o with
      | none => cases Library.ok_inj ((kept.none_ i was).symm.trans now)
      | some old =>
        obtain ⟨new', now', _, viewed⟩ := kept.row i old was
        obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans now'))
        obtain ⟨es, met, pay, view⟩ := views i old was
        obtain ⟨met', view'⟩ := viewed es met pay view
        exact ⟨old, was, UScalar.eq_of_val_eq (by rw [view'.len, view.len, List.length_map])⟩
    · obtain ⟨new, now, same_, _⟩ := kept.row i row read
      exact ⟨new, now, by rw [same_]⟩
  cases call with
  | invalidHandle | refused => exact ⟨table, rooms, rfl, rfl, rfl⟩
  | again _ _ _ rows _ frame =>
    have facade : after.udp = { before.udp with udp := after.udp.udp } := by rw [frame]
    obtain ⟨one, two⟩ := rewritten (f := id) (.of_same rows.count rows.rows) facade
    exact ⟨one, two, facade, by rw [frame], by rw [frame]⟩
  | fresh _ _ _ count revoke rows _ frame =>
    have facade : after.udp = { before.udp with udp := after.udp.udp } := by rw [frame]
    obtain ⟨one, two⟩ := rewritten (udpRowsRechecked_of_fresh storage count revoke rows).1 facade
    exact ⟨one, two, facade, by rw [frame], by rw [frame]⟩

/-- What a permitted call writes beside the UDP rows. -/
theorem UdpPermitCall.generation {TM UM TE UE B G C O U P Rows Addr : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {handle : sockets.UdpHandle} (call : UdpPermitCall udp before handle (.Ok ()) after) :
    facade.aux_gen_set before.config_gen true = ok after.config_gen ∧
      after = { before with udp := after.udp, config_gen := after.config_gen } := by
  cases call with
  | again _ _ _ _ gen frame | fresh _ _ _ _ _ _ gen frame => exact ⟨gen, by rw [frame]⟩

end StackGlue.Poll
