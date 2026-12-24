import StackProofs.Top.Glue.PollNetTraceStepQuietLower
import StackProofs.Top.Glue.PollNetTraceStepAddUdp
import StackProofs.Top.Glue.PollNetTraceStepCloseUdp
import StackProofs.Top.Glue.PollNetTraceStepBindUdp
import StackProofs.Top.Glue.PollNetTraceStepUdpSendRoom
import StackProofs.Top.Glue.PollNetTraceStepSetUdpOptions
import StackProofs.Top.Glue.PollNetTraceStepTakeUdpError
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollNetTraceUdpSendWritten
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOccupied
import StackProofs.Effect.AddUdp
import UdpLayer.Top.QuietHelpers

/-! # Every public UDP socket call emits no Link or IP log events -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindOutcome BindRequest)
open UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

open private bindSourceEntries selectedBindItems selectedBindEvent public_bind_source_state selectedBindItems_host
  selectedBindItems_quiet public_bind_rooms from StackProofs.Top.Glue.PollNetTraceStepBindUdp

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicCall.addUdp_shows_quiet (reached : PublicReached p before model)
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {next : p.Sockets}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addUdp (p := p) (before := before) answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  have rows := p.storage.udpLayer.rows
  obtain ⟨_, table, _, frame⟩ :=
    socketSet_add_udp_layer_frame rows p.storage.udpEntries reached.udp.carrier.table ran
  obtain ⟨inner, same_⟩ := StackEffect.add_udp_inner ran
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } := ⟨next.udp, same_⟩
  have rooms : UdpRoomsMade p.udp us :=
    (udpSockets_add_added p.storage.udpLayer p.storage.udpEntries reached.udp.carrier.table inner).1.rooms_made
      p.storage.udpEntries reached.udp.rooms
  obtain ⟨after, seen, valid, there, noLink, noIp⟩ := PublicReached.udpRan_quiet reached (run := []) (items := [])
    (fun _ here => nomatch here) table rooms (by rw [frame.fields]; exact ⟨rfl, rfl⟩)
    fun q tagged st => ⟨q, by simpa using frame.source_state rows st⟩
  exact ⟨after, seen, valid _ rfl rfl, there, noLink, noIp⟩

theorem PublicCall.closeUdp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.closeUdp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  have rows := p.storage.udpLayer.rows
  obtain ⟨table, outcome⟩ :=
    udpSockets_close_outcome rows p.storage.udpEntries reached.udp.carrier.table minted ran
  cases answer with
  | Err _ =>
    obtain ⟨_, rfl⟩ := outcome
    exact .quietCall rfl reached
  | Ok _ =>
    obtain ⟨slot, _, _, row, closed⟩ := outcome
    exact .udpRan (passes := udpCloseCalls_finish slot row) rfl reached (udpCloseCalls_host slot row) table
      (closed.rooms_made reached.udp.rooms) (by rw [closed.fields]; exact ⟨rfl, rfl⟩)
      fun _ _ st => closed.source_state rows st

theorem PublicCall.removeUdp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.removeUdp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  obtain ⟨close, rest⟩ := socketSet_remove_udp_closes ran
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } := ⟨_, rest⟩
  obtain ⟨after, seen, valid, there, noLink, noIp⟩ := PublicCall.closeUdp_shows_quiet reached (minted := minted) close
  exact ⟨after, seen,
    ⟨valid.follows, valid.device, valid.ipSteps, valid.frames, valid.bypass, valid.read, valid.overLimit⟩,
    there, noLink, noIp⟩

private theorem public_bind_valid_quiet (reached : PublicReached p before model) {next : p.UdpTable}
    (call : PublicCall p before (before.withUdp next)) (deviceCall : call.DeviceCalls []) (ipCall : call.IpSteps [])
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
    (host : UdpHostItems items) {history : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry}
    (runEq : history.ordinary = model.udp.ordinary ++ run)
    (logEq : history.log = model.udp.log ++ items.map (fun item => .model (PublicUdpHistoryItem.layerEvent item)))
    (udp : PublicUdpReached p { before.sockets with udp := next } { model with udp := history, accepted := accepted })
    (terminal : ∀ {past}, UdpEndsRead model.accepted model.ended past →
      UdpEndsRead accepted model.ended (past ++ items.map PublicUdpHistoryItem.layerEvent)) :
    call.ShowsNoLower model := by
  have grows : model.accepted.map (·.accepted) <+: accepted.map (·.accepted) := by
    obtain ⟨_, _, _, was⟩ := reached.udp.aligned
    obtain ⟨_, _, _, is_⟩ := udp.aligned
    have now : accepted.map (·.accepted) = history.log.sends := is_.sends
    rw [was.sends, now, logEq, PublicUdpLog.sends_append]
    exact List.prefix_append ..
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, deviceFrames, noDevice, read, over⟩ :=
    udpRan_seen_others (p := p) run items
  refine ⟨{ model with udp := history, accepted := accepted }, udpRanSeen run items,
    .stepless ?_ (noDevice ▸ deviceCall) ipCall rfl rfl rfl grows ?_ ?_ ?_ ?_,
    ⟨{ reached.lower with }, reached.tcp, udp, ?_, reached.synced⟩, linkSteps, ipSteps⟩
  · obtain ⟨udpSteps, udps⟩ := udpRan_seen_udp (p := p) run items
    constructor <;> simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      runEq, logEq]
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [udpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · obtain ⟨lower, ip, tcp, _, crossed, H, below, written, linked, merge⟩ := reached.crossed
    obtain ⟨_, _, state, _⟩ := udp.aligned
    have through := below.items (items.map PublicUdpHistoryItem.layerEvent)
      (udpRan_host_items_taken host)
    rw [List.map_map] at through
    refine ⟨lower, ip, tcp, state.kept.toKept, _, _, ?_, terminal written, ?_,
      .second (items.map PublicUdpHistoryItem.layerEvent) merge
        (fun b here => by rw [(udpRan_host_items_below host).1] at here; cases here)
        (udpRan_host_items_below host).2⟩
    · change PublicUdpCrossing [] history.log (crossed ++ items.map PublicUdpHistoryItem.layerEvent)
      rw [logEq]
      exact through
    constructor
    · rw [linked.1, came_append, (udpRan_host_items_lifted host _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (udpRan_host_items_lifted host _ _ _ _ _ _).2, List.append_nil]

theorem PublicCall.bindUdp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (answer, next)) :
    (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
  obtain ⟨native, table, _⟩ :=
    public_udp_checked_bind_occupied p.storage.udpLayer.rows reached.udp.carrier.table minted ran
  obtain ⟨_, errEq, errAtEq, _⟩ := public_udp_checked_bind_keeps_bound_rows rows ran
  have rooms := public_bind_rooms reached.udp.rooms ran
  cases native with
  | invalidHandle | missingRow | occupiedRow => exact .quietCall rfl reached
  | checked slot row result final lookup read free layer =>
    let next' : p.UdpTable := { before.sockets.udp with udp := final }
    let call : PublicCall p before (before.withUdp next') :=
      .bindUdp handle minted endpoint (publicUdpBindResult result) next' ran
    let req : BindRequest := { address := endpoint.address, port := endpoint.port, remote := none }
    let out := Slice.new U8
    let items := selectedBindItems slot req result out
    let extension : PublicUdpLog := items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
    have refused : ∀ why, result = .Refused why → final.rows = before.sockets.udp.udp.rows := by
      intro why eq
      subst result
      cases why <;>
        rcases udpSockets_checked_bind_refused_state p.storage.udpLayer.rows ran with stutter | ⟨_, _, drawn⟩
      all_goals
        first
        | exact congrArg (fun t : p.UdpTable => t.udp.rows) stutter
        | exact congrArg (fun t : p.UdpTable => t.udp.rows) drawn
    obtain ⟨q, tagged, st, aligned⟩ := reached.udp.aligned
    obtain ⟨reply, q', advanced⟩ :=
      public_bind_source_state rows
        (fun x => by
          obtain ⟨v, back, href, hmut, hset⟩ := p.storage.udpLayer.metas x
          exact ⟨v, back, href, hmut, hset⟩)
        model.base.udpLayer st read free out layer refused
    let cfg := cfgWithLive model.base.udpCfg q.live
    let run := [RetainedUdpEvent.configured (.pull (.base (.ordinary (selectedBindEvent cfg q.res req reply))))]
    let history : PublicSourceHistory := { model.udp with
      ordinary := model.udp.ordinary ++ run
      log := model.udp.log ++ extension
      entries := bindSourceEntries cfg slot result model.udp.entries }
    have modelLog : history.log.model = model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent := by
      change PublicUdpLog.model (model.udp.log ++ extension) = _
      rw [PublicUdpLog.model_append]
      congr 1
    have lookupLog : history.log.lookups = model.udp.log.lookups := by
      change PublicUdpLog.lookups (model.udp.log ++ extension) = _
      rw [PublicUdpLog.lookups_append]
      simp [extension, PublicUdpLog.lookups]
    have sends : history.log.sends = model.udp.log.sends := by
      change PublicUdpLog.sends (model.udp.log ++ extension) = _
      rw [PublicUdpLog.sends_append]
      simp [extension, PublicUdpLog.sends]
    have logged := reached.udp.carrier.rows.1
    have slotReport : final.send_error = before.sockets.udp.udp.send_error ∧
        final.send_error_at = before.sockets.udp.udp.send_error_at := ⟨errEq, errAtEq⟩
    obtain ⟨owing, ledger, owed⟩ := reached.udp.ledger
    have host := selectedBindItems_host slot req result out
    have quiet := selectedBindItems_quiet slot req result out
    have quietItems : ∀ item ∈ items.map PublicUdpHistoryItem.layerEvent, item.finish = none := by
      intro item member
      obtain ⟨entry, old, rfl⟩ := List.mem_map.mp member
      exact quiet entry old
    rw [← modelLog] at advanced
    cases result with
    | Refused why =>
      have aligned' : PublicUdpOrdinalAlignment model.accepted history tagged :=
        ⟨aligned.sources, aligned.ordinary, aligned.owed, aligned.sends.trans sends.symm⟩
      have rows' : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.base.udpRows
          { before.sockets with udp := next' } :=
        ⟨by rw [lookupLog]; exact logged, q', tagged, advanced⟩
      exact public_bind_valid_quiet reached call rfl rfl host (history := history) (accepted := model.accepted) rfl rfl
        ⟨rows'.carrier table aligned'.source_positions, ⟨q', tagged, advanced, aligned'⟩,
          ⟨owing, ledger, owed.kept slotReport⟩, rooms⟩
        (fun ended => ended.quiet quietItems)
    | Bound port =>
      have frame {past} (terminal : UdpEndsRead model.accepted model.ended past) :=
        publicUdp_bind_source_ordinal_frame cfg slot aligned logged ledger owed terminal
          (next := history) rfl rfl sends rfl lookupLog slotReport quietItems
      obtain ⟨_, _, _, _, past, _, _, terminal, _, _⟩ := reached.crossed
      obtain ⟨ordinal, positions, logged', ledger', owed', _, _⟩ := frame terminal
      have rows' : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.base.udpRows
          { before.sockets with udp := next' } :=
        ⟨logged', q', tagged, advanced⟩
      exact public_bind_valid_quiet reached call rfl rfl host (history := history) rfl rfl
        ⟨rows'.carrier table positions, ⟨q', tagged, advanced, ordinal⟩, ⟨owing, ledger', owed'⟩, rooms⟩
        (fun terminal => (frame terminal).2.2.2.2.2.1)

theorem PublicCall.setUdpOptions_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {options : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle options = ok (answer, next)) :
    (PublicCall.setUdpOptions (p := p) (before := before) handle minted options answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  obtain ⟨set, fields⟩ := udp_set_options_of_run p.storage.udpEntries ran
  refine .quietCall rfl (reached.udpFacade (by rw [fields]) ?_ ?_)
  · have table := reached.udp.carrier.table
    cases set with
    | stale _ same | zeroHop _ _ _ same => rw [same]; exact table
    | set _ _ _ _ _ written => exact table.settings fields written rfl rfl rfl rfl (.inl rfl)
  · cases set with
    | stale _ same | zeroHop _ _ _ same => rw [same]; exact reached.udp.rooms
    | set _ _ _ _ _ written => exact reached.udp.rooms.entryWritten fields written rfl

theorem PublicCall.takeUdpError_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.takeUdpError (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  obtain ⟨taken, fields⟩ := udp_take_error_of_run p.storage.udpEntries ran
  refine .quietCall rfl (reached.udpFacade (by rw [fields]) ?_ ?_)
  · have table := reached.udp.carrier.table
    cases taken with
    | stale _ same => rw [same]; exact table
    | taken _ _ _ _ written => exact table.settings fields written rfl rfl rfl rfl (.inr rfl)
  · cases taken with
    | stale _ same => rw [same]; exact reached.udp.rooms
    | taken _ _ _ _ written => exact reached.udp.rooms.entryWritten fields written rfl

theorem PublicCall.permitBootstrap_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} {next : p.Sockets}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.permitBootstrap (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  have storage := p.storage.udpLayer
  have call := socketSet_permit_ipv4_bootstrap_call storage.rows ran
  let out : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)
  obtain ⟨⟨⟨_, q₀, tagged₀, st₀⟩, _, _, _⟩, _⟩ := reached.udp
  have views : ∀ i row, (udpRowsOf p.udp).row before.sockets.udp.udp.rows i = ok (some row) →
      ∃ es met pay, UdpTxView p.udp.fictionet_layer_udpmemoryMemoryInst row.tx es met pay := by
    intro i row read
    have inside : i.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ i st₀.body.count (Nat.le_of_not_lt past)))
    obtain ⟨es, met, pay, tx⟩ := (st₀.body.fifo i row inside read).tx
    exact ⟨es, met, pay, tx.view⟩
  obtain ⟨table, rooms, facade, slots⟩ := call.facade storage reached.udp.carrier.table views reached.udp.rooms
  rcases st₀.permit storage call out with ⟨_, rfl⟩ | ⟨slot, named, ⟨why, _, rfl, same_, _⟩ | ⟨row, _, rfl, may, _⟩⟩
  · exact .quietCall rfl reached
  · subst same_
    obtain ⟨host, _, passes, _⟩ := udpPermissionItems_host slot out .Refused
    obtain ⟨after, seen, valid, there, noLink, noIp⟩ := reached.udpRan_quiet (next := before.sockets.udp) host
      table rooms ⟨rfl, rfl⟩
      (fun q tagged st => by
        rcases st.permit storage call out with ⟨no, _⟩ | ⟨slot', named', ⟨_, q', _, _, next⟩ | ⟨_, _, no, _⟩⟩
        · cases no
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans named'))
          exact ⟨q', next⟩
        · cases no) passes
    exact ⟨after, seen, valid _ rfl rfl, there, noLink, noIp⟩
  · obtain ⟨gen, shape⟩ := call.generation
    obtain ⟨host, _, passes, _⟩ := udpPermissionItems_host slot out .Permitted
    let g : PublicSourceEntry → PublicSourceEntry :=
      match row.bootstrap with | .Acquiring => id | .Off => .permittedOn row.port
    have keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos := by
      intro e
      have moved := publicSource_permittedOn_rewrite row.port
      cases flag : row.bootstrap <;> simp only [g, flag]
      · exact ⟨moved.occ e, moved.pos e⟩
      · exact ⟨rfl, rfl⟩
    obtain ⟨after, seen, valid, there, noLink, noIp⟩ := reached.udpRewritten_quiet (next := next.udp) host g keeps
      table rooms slots
      (fun q tagged st => by
        rcases st.permit storage call out with ⟨no, _⟩ | ⟨slot', named', ⟨_, _, no, _⟩ | ⟨row', q', _, may', next⟩⟩
        · cases no
        · cases no
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans named'))
          obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans may'.read))
          exact ⟨q', next⟩) passes
    refine ⟨after, seen, valid _ rfl rfl, ?_, noLink, noIp⟩
    rw [shape]
    exact there.withAuxGen gen

theorem PublicCall.endBootstrap_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.endBootstrap (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  have call := socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran
  have table := call.occupied reached.udp.carrier.table minted
  have rooms := call.rooms_made reached.udp.rooms
  have same_ : next = { before.sockets with udp := next.udp } := by
    cases call with
    | invalidHandle => rfl
    | noRow _ _ _ frame | ended _ _ _ frame => rw [frame]
  cases call with
  | invalidHandle => exact .quietCall rfl reached
  | noRow _ _ _ frame =>
    have there : PublicReached p (before.withSockets next) model := by
      rw [same_]; exact reached.udpFacade (next := next.udp) (by rw [frame]) table rooms
    exact .quietCall rfl there
  | @ended _ slot _ row _ rows _ frame =>
    let out : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)
    obtain ⟨_, host, _, passes⟩ := udpPermissionItems_host slot out .Ended
    obtain ⟨after, seen, valid, there, noLink, noIp⟩ := reached.udpRan_quiet (next := next.udp) host table rooms
      (by rw [frame]; exact ⟨rfl, rfl⟩) (fun _ _ st => st.end_permission (slot := slot) p.storage.udpLayer rows.count
        rows.read rows.wrote rows.other (by rw [frame]) out) passes
    refine ⟨after, seen, valid _ rfl rfl, ?_, noLink, noIp⟩
    rw [same_]; exact there

theorem PublicCall.udpSendSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ =
      ok (answer, next)) :
    (PublicCall.udpSendSlice (p := p) (before := before) handle minted data to_ answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have table := udpSockets_send_slice_occupied storage p.storage.udpEntries reached.udp.carrier.table minted ran
  have rooms := udpSockets_send_slice_rooms storage p.storage.udpEntries reached.udp.rooms ran
  cases answer with
  | Err why =>
    obtain ⟨_, same_, _⟩ := udp_send_slice_refused_of_run storage p.storage.udpEntries ran
    exact .udpRan (run := []) (items := []) rfl reached (fun _ here => nomatch here) table rooms
      (by rw [same_.sameFields]; exact ⟨rfl, rfl⟩) fun q tagged st =>
      ⟨q, by simpa using (st.framed laws (same_.sourceFrame _)).2 (by rw [same_.sameFields])⟩
  | Ok _ =>
    obtain ⟨slot, row, entry, loc, sc, tx', input, push, wrote⟩ :=
      udpSockets_send_slice_pushed storage p.storage.udpEntries ran
    have inside : slot.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (input.rowAt.symm.trans
        (storage.rows.2.2.1 _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
    obtain ⟨_, q₀, tagged₀, st₀⟩ := reached.udp.carrier.rows
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row inside input.rowAt).tx
    obtain ⟨at', met', pay', pushed, reads⟩ := udpQueue_push_pushed storage queue.view push
    let s := publicUdpSendOf slot row entry to_ data loc sc
    refine .udpAccepted rfl reached table rooms (by rw [wrote.fields]; exact ⟨rfl, rfl⟩) s es.length fun q tagged st => ?_
    have ends := udpSendEnds_of_run (st.checks slot row input.rowAt) input.source
    refine st.pushed (s := s) (UdpLayerTop.layerFacts_send_facts model.base.udpLayer) inside wrote pushed
      ⟨rfl, rfl, rfl, rfl, reads, by simp [s, publicUdpSendOf]⟩
      ⟨ends.srcPort, ends.dstPort, ends.family, ends.nonzero⟩ ?_
    rcases ends.check with ⟨boot, permitted, _, zero⟩ | unchecked | ⟨held, _⟩
    · refine .inr (.inr ⟨boot, ⟨_, zero, ?_⟩, (st.checks slot row input.rowAt).1 permitted⟩)
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    · exact .inl unchecked
    · exact .inr (.inl held)

theorem PublicCall.udpSendRoom_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → p.UdpTable} {written : Slice U8}
    (ran : sockets.udp_calls.UdpSockets.send_room p.udp before.sockets.udp before.ifaceState.stack handle len to_ =
      ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    (PublicCall.udpSendRoom (p := p) (before := before) handle minted len to_ answer back written ran length :
      PublicCall p before (before.withUdp (back (loanReturned answer written)))).ShowsNoLower model := by
  have same_ : loanReturned answer written = udpRoomReturned answer written := by cases answer <;> rfl
  have call := udpSockets_send_room_call p.storage.udpLayer p.storage.udpEntries ran written length
  rw [← same_] at call
  exact .udpRan (run := []) (items := []) rfl reached (fun _ here => nomatch here)
    (call.occupied p.storage.udpLayer.rows reached.udp.carrier.table minted)
    (call.rooms_made p.storage.udpEntries reached.udpRowsPlain reached.udp.rooms)
    (by rw [(call.filled length).fields]; exact ⟨rfl, rfl⟩)
    fun q tagged st => ⟨q, by simpa using st.filled p.storage.udpLayer (call.filled length)⟩

theorem PublicCall.udpSendWritten_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.udpSendWritten (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have call := udpSockets_send_written_call storage p.storage.udpEntries ran
  have table := call.occupied reached.udp.carrier.table minted
  have rooms := reached.udp.rooms
  have roomsNext := call.rooms_made rooms
  have slot_ := call.report_slot
  cases answer with
  | Err why =>
    have same_ := call.refused
    exact .udpRan (run := []) (items := []) rfl reached (fun _ here => nomatch here) table
      roomsNext slot_ fun q tagged st =>
      ⟨q, by simpa using (st.framed laws (same_.sourceFrame _)).2 (by rw [same_.sameFields])⟩
  | Ok _ =>
    cases call with
    | @queued _ slot entry row tx selected reserved placed _ appended rows entries frame =>
    obtain ⟨old, read, here⟩ := selected.read
    obtain ⟨row', at_, made, boots⟩ := rooms old slot entry read here reserved
    obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans rows.read))
    obtain ⟨_, q₀, tagged₀, st₀⟩ := reached.udp.carrier.rows
    have inside : slot.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (rows.read.symm.trans
        (storage.rows.2.2.1 _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row' inside rows.read).tx
    obtain ⟨met', view⟩ := appended.view (m := udpSplitMeta row' entry) queue.view placed
    have fits := UdpLayerTop.placement_fits (udpPlace_placement queue.view placed)
    have wrote : UdpSendRowWritten (udpMemOf p.udp) before.sockets.udp.udp next.udp slot row' { row' with tx := tx } :=
      ⟨by rw [frame], rows.count, rows.read, rows.wrote, rows.other, rfl, rfl, rfl, rfl, rfl⟩
    let octets := (pay.val.drop (udpSplitMeta row' entry).offset.val).take (udpSplitMeta row' entry).len.val
    let s := udpWrittenSend slot row' entry octets
    refine .udpAccepted rfl reached table roomsNext slot_ s es.length fun q tagged st => ?_
    refine st.pushed (s := s) (UdpLayerTop.layerFacts_send_facts model.base.udpLayer) inside wrote
      ⟨queue.view, view, rfl, fun _ _ => rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩ (made.shape slot) ?_
    · show entry.pending.len.val = octets.length
      have : pay.val.length = pay.length := rfl
      simp only [octets, udpSplitMeta, List.length_take, List.length_drop]
      omega
    · refine made.check.imp id (Or.imp id fun ⟨boot, zero⟩ => ⟨boot, zero, ?_⟩)
      exact Library.ok_inj ((UdpLayerTop.bootOk_mode st.body.boot).symm.trans (boots boot))

theorem PublicCall.udpRecv_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.recv p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.udpRecv (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  have native := native_udp_recv_of_run p.storage.udpLayer (reached.udp.carrier.rows.readable p.storage.udpLayer) ran
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, head, popped, rfl, _, _⟩ := native
    exact .udpTaken rfl reached head popped
  | Err _ => exact .udpNothing rfl reached native

theorem PublicCall.udpRecvSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    {next : p.UdpTable} {filled : Slice U8}
    (ran : sockets.udp_calls.UdpSockets.recv_slice p.udp before.sockets.udp handle out = ok (answer, next, filled)) :
    (PublicCall.udpRecvSlice (p := p) (before := before) handle minted out answer next filled ran :
      PublicCall p before (before.withUdp next)).ShowsNoLower model := by
  have native := native_udp_recv_slice_of_run p.storage.udpLayer
    (reached.udp.carrier.rows.readable p.storage.udpLayer) ran
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, head, popped, rfl, _, _⟩ := native
    exact .udpTaken rfl reached head popped
  | Err why =>
    cases why with
    | Truncated =>
      obtain ⟨_, _, _, _, _, _, _, _, head, _, rfl⟩ := native
      exact .udpSameRows rfl reached rfl (.of_row_write_same p.storage.udpLayer.rows head.read head.access)
    | InvalidHandle | WouldBlock => exact .udpNothing rfl reached native.2

theorem PublicCall.udpStatus_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok answer) :
    (PublicCall.udpStatus (p := p) (before := before) handle minted answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.udpOptions_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.options p.udp before.sockets.udp handle = ok answer) :
    (PublicCall.udpOptions (p := p) (before := before) handle minted answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.udpPeek_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer) :
    (PublicCall.udpPeek (p := p) (before := before) handle minted answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.udpPeekSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError} {filled : Slice U8}
    (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled)) :
    (PublicCall.udpPeekSlice (p := p) (before := before) handle minted out answer filled ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

end StackGlue.Poll
