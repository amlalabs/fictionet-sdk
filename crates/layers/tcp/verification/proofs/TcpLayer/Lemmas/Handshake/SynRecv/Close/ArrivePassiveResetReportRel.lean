import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.Close.PassiveResetReportStepRel
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Arrive
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.EndNextStepListenCm
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rel
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.Frames
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickFrame (SlotUpdate) in
open TcpLayerTopTimersTickFrameRe (IncFacts) in
open TcpLayerTopTimersTickSlot (SlotInv slotInv_of_invs) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
open TcpLayerTopTimersTickReads (tickTag extendMany_log) in
open TcpLayerTopTimersTickReturnReads (endIncWith csEnd) in
open TcpLayerTopHandshakeSynRecvToListen in
open TcpLayerTopHandshakeSynRecvEndNextListenSlot in
/-- The positive pending-send arm validates and queues the report at the
selected passive reset, then preserves the arrival relation and timing
with the row back in LISTEN. -/
theorem arrive_passive_reset_report_rel {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {slot : Usize}
    {row after : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (oldSlot : SlotSome mem s slot row)
    (oldRecord : cs (slotRecordId slot row) = init ++ [inc])
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (state : row.state = .SynReceived) (passive : row.opened = .Passive)
    (action : x.d.action = .toListen)
    (maxSent : row.send.max.val ≤ row.send.iss.val + 1) (nonempty : 0 < row.send_buffer.len.val)
    (arrivalClock : s'.clock.val = max (callTime now) s.clock.val)
    (stamp : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (reportFlag : s'.reports_owed = (after.reports.pending || s.reports_owed))
    (adviceFlag : s'.advice_owed = s.advice_owed)
    (update : SlotUpdate mem { s with clock := s'.clock } s' slot after)
    (lower : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (receive : (endInc inc x m).Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs (slotRecordId slot row) inc)
      (hostHandedOff (toHostLog l) cs (slotRecordId slot row) inc))
    (receivePending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (syns : Uniq.SynsWsConsistent (endInc inc x m).proto)
    (rs : conn.ReopenState) (mask : U8) (changed : Bool) (clean : rs.from_tw = false)
    (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    let pending := core.num.U64.saturating_add row.reports.abandoned (UScalar.cast .U64 row.send_buffer.len)
    let report := { row.reports with abandoned := pending, pending := true }
    let listener := { listenRow { row with now := s'.clock, reports := report } rs with
      incarnation.cold_mask := mask, changed := changed }
    ColdMaskSound listener →
    after = listener →
    let es := [endEv (slotRecordId slot row) inc.pair x m,
      .queueReport (slotRecordId slot row) x.t (.abandoned pending.val)]
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := form.clock l now
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
      form.At t es ∧ OnTime form l es t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  classical
  intro pending report listener cold same es form t
  let nm := slotRecordId slot row
  let reportEntry : Entry Msg := .report x.t (.abandoned pending.val)
  let ending := endIncWith inc [.received x m] reportEntry
  let next := listenNext inc x m
  have hclock : s.clock.val ≤ s'.clock.val := by rw [arrivalClock]; exact Nat.le_max_right _ _
  have stampActual : x.t = s'.clock.val := by
    rw [stamp, arrivalClock]
    change max (callTime now) (form.latest l) = max (callTime now) s.clock.val
    rw [← rel.clock_inv.clock_eq]
  have beforeTime : ∀ e ∈ toHostLog l, ∀ z, e.time = some z → z ≤ x.t := by
    intro e member z atTime
    rw [stampActual]
    exact (rel.clock_inv.host_time_le e member z atTime).trans hclock
  have hmember : inc ∈ cs nm := by rw [oldRecord]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have entryTime := TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le reads beforeTime
    matched.in_names inc hmember
  have queue := queued_of_synRecvMax matched state maxSent
  have endOk := endInc_passive_reset_report_ok inc x m pending.val action
    (queue.symm ▸ nonempty) (queue.symm ▸ abandoned_total_covers_queue row) entryTime receive receivePending
  have endLog : ending.log = (endInc inc x m).log ++ [.entry reportEntry] := by
    change (endIncWith inc [.received x m] reportEntry).log = _
    rw [endIncWith, extendMany_log]
    simp [endInc, Conn.log, List.append_assoc]
  have oldLog : (endInc inc x m).log = inc.log ++ [.entry (.received x m)] := by
    change inc.carried ++ (inc.own ++ _) = (inc.carried ++ inc.own) ++ _
    rw [List.append_assoc]
  have projected : ending.proto = (endInc inc x m).proto := by
    change proj (entries ending.log) = proj (entries (endInc inc x m).log)
    rw [endLog, TcpLayerTopDataRfc.entries_snoc_entry, TcpLayerTopDataRfc.proj_append,
      show proj [reportEntry] = [] from rfl, List.append_nil]
  have oldEntries : entries (endInc inc x m).log = entries inc.log ++ [.received x m] := by
    rw [oldLog, TcpLayerTopDataRfc.entries_snoc_entry]
  have endPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m, .report x.t (.abandoned pending.val)]) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
    have after := TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction
      (e := reportEntry) receivePending rfl
    rw [oldEntries, List.append_assoc] at after
    exact after
  obtain ⟨notReopened, _, _, listenerProto, awaits, _, _⟩ := matched.syn_recv_listen_carried state passive
  obtain ⟨net, network, _, trace⟩ := receive
  have localAddress := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local matched state passive net
    (entries (endInc inc x m).log)
    (by rw [oldEntries]; exact List.sublist_append_left _ _)
    trace.open_ok
  have valid := validTraceUntimed_nil _ _ _ _ _ trace.valid_trace
  have nextOk := incOk_listenNext (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net
    matched state passive network x m rfl valid localAddress
  have oldReopens : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key 0 (init ++ [inc]) := by
    rw [← oldRecord]
    exact (reads.1 nm matched.in_names).2.2.2.1
  have phaseOld : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]; simp [rowPhase, state]
  have phaseReceived : phase inc.agreed (proj (entries (endInc inc x m).log)) ≠ .start := by
    rw [oldEntries, TcpLayerTopDataRfc.proj_append]
    exact phase_ne_start_of_synReceived _ _ _ phaseOld
  have endedFacts : IncFacts ending := by
    refine ⟨fun _ _ bad => (notReopened bad.1).elim, fun _ => ?_, ?_⟩
    · change proj (entries (startPrefix inc.agreed ending.log)) = []
      have phaseEnd : phase inc.agreed (proj (entries ((endInc inc x m).log ++ [.entry reportEntry]))) ≠ .start := by
        rw [← endLog]
        change phase inc.agreed ending.proto ≠ .start
        rw [projected]
        exact phaseReceived
      have fromReceive : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
        rwa [← oldLog]
      rw [endLog, Uniq.startPrefix_snoc _ _ _ phaseEnd, oldLog, Uniq.startPrefix_snoc _ _ _ fromReceive]
      unfold listenCarried at listenerProto
      dsimp only at listenerProto
      rw [Uniq.entries_append, Uniq.proj_append] at listenerProto
      exact (List.append_eq_nil_iff.mp listenerProto).1
    · change Uniq.SynsWsConsistent ending.proto
      rw [projected]
      exact syns
  have nextProto : next.proto = [] := listenNext_proto matched state passive x m
  have nextFacts : IncFacts next := by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ bad
      have impossible : Start.listen = .reopened := bad.1
      cases impossible
    · intro start
      unfold nextStart at start
      rw [show next.toConn.proto = [] from nextProto] at start
      cases start
    · change Uniq.SynsWsConsistent next.proto
      rw [nextProto]
      simp [Uniq.SynsWsConsistent, ourSyns, txs]
  have latest : form.latest (l ++ es) = x.t := by
    rw [Machines.Calls.latest_append, ← rel.clock_inv.clock_eq]
    change max s.clock.val (max x.t (max x.t 0)) = x.t
    rw [Nat.max_zero, Nat.max_self, Nat.max_eq_right (stampActual.symm ▸ hclock)]
  have tags : toHostLog es = [HostEv.conn nm (tickTag inc.pair (.received x m)),
      HostEv.conn nm (tickTag inc.pair reportEntry)] := rfl
  have times : ∀ e ∈ toHostLog (l ++ es), ∀ z, e.time = some z → z ≤ form.latest (l ++ es) := by
    intro e member z atTime
    rw [latest]
    rw [toHostLog_append, tags, List.mem_append] at member
    rcases member with old | new
    · exact beforeTime e old z atTime
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> exact (Option.some.inj atTime).symm.le
  have newName : nm ∈ names (toHostLog (l ++ es)) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have oldFacts (c : Inc Msg) (h : c ∈ init) : IncFacts c := by
    have hold : c ∈ cs nm := by rw [oldRecord]; exact List.mem_append_left _ h
    exact ⟨rows.reopen_no_syn_data nm matched.in_names c hold,
      rows.listen_start_clean nm matched.in_names c hold,
      rows.all_syns_ws nm matched.in_names c hold⟩
  have oldSlotInv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due oldSlot
  have afterAdvice : s'.advice_owed = false → row.retrans.negative_advice_owed = false := by
    intro off
    rw [adviceFlag] at off
    exact rel.host_queue.advice_owed_sound off _ _ oldSlot
  have hcloseReport : report.close = row.reports.close := rfl
  have reportStill : after.reports = report := by subst same; rfl
  have newFlag : s'.reports_owed = true := by rw [reportFlag, reportStill]; rfl
  let final := csEnd cs nm init ending [next]
  have recFinal : final nm = init ++ ending :: [next] := by simp [final, csEnd]
  have members (c : Inc Msg) (member : c ∈ final nm) : c ∈ init ∨ c = ending ∨ c = next := by
    rw [recFinal, List.mem_append, List.mem_cons] at member
    rcases member with old | same | kept
    · exact Or.inl old
    · exact Or.inr (Or.inl same)
    · exact Or.inr (Or.inr (by simpa using kept))
  have listening : after.state = .Listen := by subst same; rfl
  have notClosed {α : Prop} : after.state = .Closed → α := fun closed => by
    rw [listening] at closed; cases closed
  have slotRecords :
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) final (tcpCookieTags cookieKey) ∧
      SlotInv laws (config.places (slotRecordId slot row)) key cookieKey deviceMtu final (l ++ es) s'.clock s'.reports_owed s'.advice_owed slot after ∧
      (after.state ≠ .Closed → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm after next) := by
    have reopens := incReopens_end_next inc ending next init oldReopens
      (matched.syn_recv_not_resumed state) rfl (by change Start.listen ≠ .reopened; nofun)
      (fun _ _ impossible => (notReopened impossible).elim)
    have withReads := hostReads_passive_reset_listen pending.val reads oldRecord matched state passive
      action fits dispatch beforeTime rows.handOffs_complete endOk nextOk reopens
    have awaitsAfter : awaitsAt nm (toHostLog (l ++ es)) =
        some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
      rw [toHostLog_append, tags]
      exact (TcpLayerTopTimersTickLogParts.awaitsAt_append_conns nm nm (toHostLog l)
        [tickTag inc.pair (.received x m), tickTag inc.pair reportEntry]
        (by
          intro tag member
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl <;> rfl)).trans awaits
    have rowClock : row.now.val ≤ s'.clock.val := oldSlotInv.row_now_le.trans hclock
    let altered := { row with now := s'.clock, reports := report }
    have alteredMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm altered inc :=
      TcpLayerSizeRefusal.RowMatchesInc.sendFields (TcpLayerTopTimersTickRfc.rmi_now_bump matched rowClock)
        { reports := some report }
    have baseMatch := listenRow_match alteredMatch state passive x m rs newName awaitsAfter
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net rfl valid localAddress
    have listenerMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm listener next :=
      rmi_cold_changed (row := listenRow altered rs) mask changed baseMatch
    have last : (final nm).getLast? = some next := by rw [recFinal]; simp
    refine ⟨by simpa [final] using withReads, ?_, fun _ => by rw [same]; exact listenerMatch⟩
    rw [same, newFlag]
    exact passive_reset_listen_slot mask changed rs report oldSlotInv state clean hcloseReport afterAdvice cold last listenerMatch
  have cleanReopen : Uniq.AllReopenClean (final nm) := by
    intro c member
    rcases members c member with old | rfl | rfl
    · exact (oldFacts c old).1
    · exact endedFacts.1
    · exact nextFacts.1
  have cleanListen : Uniq.AllListenStartClean (final nm) := by
    intro c member
    rcases members c member with old | rfl | rfl
    · exact (oldFacts c old).2.1
    · exact endedFacts.2.1
    · exact nextFacts.2.1
  have endClosed := passive_reset_closed_record pending.val action endPending
    slotRecords.1 newName (by rw [recFinal]; exact List.mem_append_right _ List.mem_cons_self)
    cleanReopen cleanListen times
  have history : TcpLayerTopTimersTickFrameRe.ReincarnationHistory (toHostLog l) (toHostLog es)
      cs final nm := by
    refine TcpLayerTopTimersTickFrameRe.ReincarnationHistory.of_extension
      (events := [.entry (.received x m), .entry reportEntry]) (rest := [next])
      reads matched.in_names oldRecord ?_ (fun n different => by simp [final, csEnd, different])
      (by simp) endClosed.1 ?_
    · rw [recFinal]
      simp [ending, endIncWith, List.append_assoc]
    · intro n tag t member closes
      rw [tags] at member
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        HostEv.conn.injEq] at member
      rcases member with receive | queued
      · rw [receive.2] at closes
        cases closes
      · rw [queued.2] at closes
        dsimp only [tickTag, reportEntry] at closes
        cases closes
  have amount : after.reports.abandoned.val = pending.val :=
    congrArg (fun p : conn.Reports => p.abandoned.val) reportStill
  have events : [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] = es := by
    rw [amount]
  rw [← events]
  refine passive_reset_report_step_rel (cs' := final) (endedInc := ending) (nextInc := next) (nextAgreed := rfl) rel reads rows notBefore due oldSlot state oldRecord matched action
    update arrivalClock stampActual reportFlag (fun a => by rwa [adviceFlag])
    (by subst same; rfl) (by subst same; rfl) (by subst same; rfl) (by subst same; rfl)
    ((slotRecords.2.1.slot_wf.stored.held (LetGo.not_of_state listening)).trans
      ((rows.slot_wf slot row oldSlot).stored.held (LetGo.not_of_state state)).symm)
    (by subst same; exact clear)
    (Or.inl listening) nonempty reportStill lower (by rw [amount]) notClosed
    (fun closed => nomatch listening.symm.trans closed) ?_ ?_ ?_
  · rwa [amount]
  · dsimp only
    rw [amount]
    exact ⟨slotRecords.1, fun n ne => by have hn : n ≠ nm := ne; simp [final, csEnd, hn],
      fun c member => (members c member).imp_left fun old => by rwa [oldRecord, List.dropLast_concat],
      endedFacts, nextFacts, slotRecords.2.1, endClosed, slotRecords.2.2, notClosed⟩
  · dsimp only
    rw [amount]
    intro n c old named member reopen listen _ time
    refine ⟨old.1, old.2.1, fun rec => ?_⟩
    exact TcpLayerTopDataAlign.closed_inc_ackDeadlines_and_finished_of_recoverable
      rec slotRecords.1 named member old.1 reopen listen
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le slotRecords.1 time named c member)

#print axioms arrive_passive_reset_report_rel

end TcpLayerTopHandshakeSynRecvClose

namespace TcpLayerTopHandshakeSynRecvEndNextCases

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextRel
open TcpLayerTopHandshakeSynRecvEndNextArrive TcpLayerTopHandshakeSynRecvToListen TcpLayerTopDataRelOnTime

variable {M Bf Rn Rw Ow : Type}

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN, with the
LISTEN row's cold mask `cm` and `changed` flag as the row's step left them. -/
theorem arrive_toListen_listen_step_rel_cm {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool) (hcm : (cm.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }))
    (hrs : rs.from_tw = false)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ [ev]) := by
  intro r t ev
  obtain ⟨h1, h2, h3⟩ := endNext_inc1 hR hRows hrel.clock_inv hslot hst hcs_nm hm hact
    hxt hfits hretRoute hchallenge hrecv
  have H := endNextStep_listen_cm (hs'_ck := hs'_ck) (hs'_dev := hs'_dev) rs hR hRows hslot hst hop hcs_nm hm hact hxt hfits
    hdispatch h1 h2 h3 hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother n' hn hn' cm ch hcm hcold hat hrs
  obtain ⟨rel', at', on'⟩ := endNext_step_rel H hrel hR hRows hNB hDue hb
    (fun _ => listenNext_ack inc x m (listenNext_proto hm hst hop x m))
  -- The slot is LISTEN after the step: no records to carry.
  have gone : ¬ HasFourTuple
      ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } :
        conn.Conn Bf Rn).state := by
    show ¬ HasFourTuple conn.State.Listen; exact id
  exact ⟨rel', at', on', endNextStep_recordsStep H hrel hR hRows hNB hDue
    (fun _ => TcpLayerTopRowsInvPlus.rowRecords_of_not_four gone)
    (fun _ => TcpLayerPathRetry.RowRetry.of_not_four gone)⟩

#print axioms arrive_toListen_listen_step_rel_cm
end TcpLayerTopHandshakeSynRecvEndNextCases
