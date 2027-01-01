import LayerOnTime
import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Lemmas.Close.Arrive.Reopen.DonorEnd
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffOnTime
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SeatStep
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveReopen
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Array U8 32#usize}
  {original start clocked stepped final whole : Tcp M B E R O}
  {donor listener : Usize} {previous next closed prepared accepted seated : conn.Conn B E}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {now clock : U64} {syns : Syns}
  {cs after : Nat → List (Inc Msg)} {l beforeEvents : List (CallsEv Msg)} {h : List LayerEv}
  {input : Bl}

/-- Read the host, clock, rows and deadlines after the accepted native
handoff, using the ordinary listener's prepared row and history. -/
theorem handoff_final_witness
    (run : AcceptedHandoff mem stepped final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : TcpTopRel mem laws config key cookieKey deviceMtu stepped l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu stepped cs l)
    (timing : NotBeforeInv deviceMtu mem laws stepped cs l) (due : DueInv deviceMtu mem laws stepped cs l)
    {donorPre listenerPre : List (Inc Msg)} {priorDonor waiting : Inc Msg}
    {rx : Rx} {more : RecvMore} {agreed : Agreed}
    (donorActive : ActiveRowInc deviceMtu mem laws stepped cs l donor previous priorDonor)
    (listenerSlot : SlotSome mem stepped listener next)
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [priorDonor])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (timeWait : previous.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue previous stepped.clock = false)
    (listenerState : next.state = .Listen)
    (atTime : stepped.clock.val = rx.t)
    {initial : conn.Conn B E} {ends : conn.Ends} {offset : U32}
    (donorRoute : ends_of net decoded.fields.source_port decoded.fields.destination_port =
      ok previous.ends)
    {address : Lookup.Awaits AddressesRoutes.Address}
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (selection : firstMatchingListener cs (toHostLog l) priorDonor.pair = some (slotRecordId listener next))
    (donorHeld : priorDonor.pair ∈ (recordAt cs (toHostLog l) (slotRecordId donor previous)).tcbs)
    (listenerHeld : Holds cs (toHostLog l) (slotRecordId listener next) (.listen address))
    (takes : address.takes priorDonor.pair)
    (pair : pairOf priorDonor.pair rx = priorDonor.pair)
    (admitted : Lookup.discardsIngress rx.arrival = false)
    (logged : ListenLogged
      rx (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin)
    (unmapped : mappedSource priorDonor.pair.remoteSocket.address = false)
    (clean : TcpLayerTopHandshakeListenSynTrace.ListenClean l (slotRecordId listener next) next.bound waiting)
    (passive : listens waiting.log = true)
    (fresh : twSynMayReopen rx.d.timestampOffer priorDonor.agreed priorDonor.proto rx.seg = true)
    (verdict : rx.d.verdict = .accept) (values : FirstOf agreed rx.seg)
    (fits : TagOk priorDonor.pair (⟨some priorDonor.pair, none, .entry (.received rx more)⟩ : Tagged Msg))
    (listenerRun : HandoffListenerPrepared mem next prepared initial key decoded seg net ends clock offset deviceMtu)
    (apart : NoneOwed l priorDonor.pair)
    (actualClock : stepped.clock = clock) :
    let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
      (endsToPair accepted.ends) rx more
    let lf := l ++ events
    let opened : Inc Msg := { waiting with
      pair := priorDonor.pair, agreed := agreed, own := waiting.own ++ [.entry (.received rx more)] }
    opened.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId listener next)) deviceMtu) key 0 tcpEndpointConfig →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [.host (.conn (slotRecordId listener next)
        ⟨some priorDonor.pair, none, .entry (.received rx more)⟩)])
      (slotRecordId listener next) initial opened →
    ∃ after, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog lf) after (tcpCookieTags cookieKey) ∧
      ClockInv mem laws config key cookieKey deviceMtu final lf ∧ HostQueueInv mem laws final lf ∧
      RowsInv mem laws config key cookieKey deviceMtu final after lf ∧ NotBeforeInv deviceMtu mem laws final after lf ∧
      DueInv deviceMtu mem laws final after lf ∧ OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events rx.t rx.t ∧
      LastRecords deviceMtu (runsLaw laws) accepted (after (slotRecordId listener accepted)) ∧
      (RecordsInv deviceMtu laws stepped cs → RecordsInv deviceMtu laws final after) := by
  intro events lf opened openedOk ordinaryMatch
  obtain ⟨_, _, _, listenerMatch, _⟩ := (rows.slot_wf listener next listenerSlot).listener listenerState
  have listenPassive := TcpLayerTopRowReads.opened_passive_of_listen listenerMatch listenerState
  have receiptFacts := TcpLayerTopHandshakeArriveListenSyn.accept_syn_row_wf
    rows timing listenerSlot listenerState listenerRun.accept
  have preparedShape := listenerRun.prepared
  let inherited : conn.Conn B E := { prepared with
    reopen := { from_tw := true, prev_max := previous.send.max } }
  obtain ⟨mask, refresh, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst inherited
  have receiverShape : accepted = { inherited with incarnation.cold_mask := mask } :=
    Result.ok_injective (run.listener_refresh.symm.trans refresh)
  have endpoints : accepted.ends = previous.ends :=
    (AcceptedHandoff.listener_ends mem run).trans
      (listenerRun.endpoints.trans (Result.ok_injective (listenerRun.route.symm.trans donorRoute)))
  have receiverAdvice : accepted.retrans.negative_advice_owed = false := by
    simpa only [receiverShape, inherited, preparedShape] using receiptFacts.noAdvice
  have receiverReports : accepted.reports = next.reports := by
    simpa only [receiverShape, inherited, preparedShape] using receiptFacts.reports
  have receiverDeferred : (accepted.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [receiverShape]
    change (mask.val &&& conn.COLD_DEFERRED.val) = 0
    rw [deferred]
    simpa only [inherited, preparedShape] using receiptFacts.notDeferred
  have receiverReset : accepted.reset = .None := by
    simpa only [receiverShape, inherited, preparedShape] using receiptFacts.reset
  have receiverNow : accepted.now.val ≤ stepped.clock.val := by
    simpa only [receiverShape, inherited, preparedShape, actualClock, receiptFacts.now_eq] using
      (le_refl clock.val)
  have receiverHold : EcnHoldClock accepted stepped.clock := by
    refine EcnHoldClock.of_free ?_
    simpa only [receiverShape, inherited, preparedShape] using receiptFacts.ecnHoldOff
  have preparedPassive : prepared.opened = .Passive := by
    rw [preparedShape]
    exact receiptFacts.opened_eq.trans listenPassive
  have issuance : prepared.incarnation.isn = .Due ∧ prepared.send.max = prepared.send.iss := by
    rw [preparedShape]
    exact ⟨receiptFacts.issued, receiptFacts.max_iss⟩
  have preparedTimers : TcpLayerTopHandshakeArriveListenSyn.AcceptedSynTimers prepared := by
    rw [preparedShape]
    exact receiptFacts.timers
  have preparedOwes : prepared.owes = true := by
    rw [preparedShape]
    exact receiptFacts.owes
  have preparedReset : prepared.reset = .None := by
    rw [preparedShape]
    exact receiptFacts.reset
  have preparedFlight : prepared.send.una = prepared.send.max := by
    rw [preparedShape]
    exact receiptFacts.una_max
  have preparedStamped : prepared.send_cold.ts_bytes_at = 0#u64 := by
    rw [preparedShape]
    exact receiptFacts.stamped
  have four : HasFourTuple previous.state := by rw [timeWait]; trivial
  have wirePair : priorDonor.pair = endsToPair accepted.ends := by
    rw [endpoints]
    exact (donorActive.matched.pair_eq four).symm
  have cleanRead := clean
  obtain ⟨quiet, _, entriesOk, _⟩ := cleanRead
  have openedProto : opened.proto = [.received rx] :=
    TcpLayerTopHandshakeListenSynTrace.proto_accept_listen_syn waiting priorDonor.pair agreed rx more quiet
  have openedEntries : entries opened.log = entries waiting.log ++ [.received rx more] := by
    change entries (waiting.carried ++ (waiting.own ++ [.entry (.received rx more)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeListenSynTrace.entries_append_ev]
    rfl
  have distinctIds := TcpLayerTopFrameHost.other_id_ne (row := previous) listener next run.distinct
  have finalMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) lf
      (slotRecordId listener accepted) prepared opened := by
    change RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
        (endsToPair accepted.ends) rx more) (slotRecordId listener accepted) prepared opened
    rw [← wirePair, AcceptedHandoff.listener_record_id mem run, preparedShape]
    exact handoff_listener_match distinctIds { ordinaryMatch with
      window_probe_sync := ordinaryMatch.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl
        (TcpEffect.probing_frame rfl rfl) }
  have localFrame := TcpLayerTopHandshakeArriveListenSyn.accepted_syn_row_frame
    rows timing listenerSlot listenerState listenerRun.accept listenerRun.offset_read
    (last := some opened) (recordId := slotRecordId listener accepted) (finalLog := lf) rfl
  obtain ⟨clauses, rowWf⟩ := localFrame (preparedShape ▸ finalMatch)
  have records := TcpLayerTopRowsInvPlusArrive.lastRecords_accept_syn_of_run (laws := laws) (ts_off := offset)
    (init := listenerPre) listenerState listenerRun.accept listenerRun.hasSendRoom entriesOk quiet
    openedEntries (TcpLayerTopRowReads.created_of_syn logged.1 logged.2.2.2.2.2.1 logged.2.2.2.2.1)
    (actualClock ▸ atTime.ge) openedProto
    ordinaryMatch.ecn_setup_syn_ack listenPassive
  obtain ⟨after, frame, donorAfter, listenerAfter, afterReads, terminal⟩ :=
    handoff_host_reads run before.clock_inv reads rows timing donorActive donorRecord listenerRecord
      timeWait notDue atTime listenerNamed selection donorHeld listenerHeld takes pair admitted logged unmapped
      clean passive fresh fits openedOk
  have calls : lf = l ++ handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
      priorDonor.pair rx more := by rw [wirePair]
  have alignedFrame := calls.symm ▸ frame
  have postReads := calls.symm ▸ afterReads
  have donorBefore := TcpLayerTopTimersTickSlot.slotInv_of_invs before.clock_inv before.host_queue
    rows timing due donorActive.slot
  have closedSlot := AcceptedHandoff.donor_slot_inv mem (after := after) (lf := lf) run
    ((congrArg config.places (TcpLayerTopCloseRowEnd.recordId_same run.donor_generation)).symm ▸ donorBefore) timeWait
    (timeWait_empty reads rows timing donorActive.slot timeWait)
  have clockFinal := handoff_call_clock_inv run before.clock_inv rfl ⟨rfl, fun _ => rfl⟩ (le_refl _)
    rx more atTime before.clock_inv.clock_lt_far closedSlot receiverNow receiverHold (wirePair ▸ apart)
  have queueFinal := handoff_host_queue run rows before.host_queue donorActive.slot listenerSlot donorActive.live
    (by rw [listenerState]; nofun) receiverReset receiverDeferred receiverAdvice receiverReports (rx := rx) (more := more) rfl
  obtain ⟨receipt, boundary, agreedBefore, priorLog⟩ :=
    handoff_reported_receipt run reads rx more donorActive.in_names listenerNamed donorRecord listenerRecord
      selection quiet entriesOk passive logged.1 fresh alignedFrame donorAfter listenerAfter
  obtain ⟨unaMax, _, _, _, _, _, _, issued, _⟩ := timeWait_send_facts reads rows timing donorActive timeWait
  rw [unaMax] at issued
  have floor : LastBefore accepted.reopen.prev_max ((sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) := by
    rw [agreedBefore, priorLog]
    exact TcpLayerTopHandshakeSynRecvToListen.handoff_recipient_floor_of_row
      donorActive.matched four issued run.listener_inherits
  have last : (after (slotRecordId listener next)).getLast? = some opened := by
    rw [listenerAfter, List.getLast?_concat]
  have finalRowWf : RowSlotWf deviceMtu laws (config.places (slotRecordId listener accepted)) (after (slotRecordId listener accepted)).getLast?
      lf (slotRecordId listener accepted) prepared := by
    simpa only [AcceptedHandoff.listener_record_id mem run, last, preparedShape] using rowWf
  have donorFlag : (TcpLayerTopTimersTickReads.extendMany priorDonor
      [(TcpLayerTopRecoverable.closeTag rx.t CloseCause.handOff).ev,
        (TcpLayerTopRecoverable.reportTag rx.t Report.closedNormally).ev]).own.any Ev.isRebuilt =
      priorDonor.own.any Ev.isRebuilt := by
    simp [TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.closeTag,
      TcpLayerTopRecoverable.closeEv, TcpLayerTopRecoverable.reportTag, Ev.isRebuilt, List.any_append]
  rw [donorFlag] at terminal
  obtain ⟨rowsFinal, recipient⟩ :=
    handoff_rows_inv run rows reads postReads clockFinal donorActive.slot listenerSlot listenerState four endpoints closedSlot
      (by rw [AcceptedHandoff.listener_record_id mem run, preparedShape]; exact clauses) finalRowWf preparedPassive issuance donorActive.in_names listenerNamed donorRecord listenerRecord
      rfl listenerAfter quiet entriesOk rfl logged.1 values rfl alignedFrame donorAfter terminal receipt boundary
      (fun kept => by rw [calls]; exact kept.append (by simp [handoffEvents])) floor
  have changed :=
    TcpLayerTopHandshakeArriveListenSyn.changedTiming_finish_listener_handoff
      (deviceMtu := deviceMtu) (laws := laws) (s := final) (cs := after) (l := lf) (slot := listener)
      run.prepared_state preparedTimers preparedOwes preparedReset openedProto
      (TcpLayerTopHandshakeListenSynTrace.needsAck_listen_syn opened.agreed rx logged.1 verdict)
      preparedFlight preparedStamped run.listener_refresh
  obtain ⟨notBeforeFinal, dueFinal⟩ :=
    AcceptedHandoff.timing_after run timing due closedSlot rfl alignedFrame last changed
  have timeBefore : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = rx.t :=
    before.clock_inv.clock_eq.symm.trans atTime
  have timeAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest lf = rx.t := by
    rw [← clockFinal.clock_eq, run.host_frame]
    exact atTime
  obtain ⟨_, _, _, _, unmatched, _⟩ := before.kept.allowed
  have onTime' := handoff_onTime run before.clock_inv reads rows donorActive.slot listenerSlot
    priorDonor.pair rx more donorActive.in_names listenerNamed donorRecord listenerRecord
    donorActive.matched.not_ended openedProto timeBefore.le unmatched frame donorAfter listenerAfter
    (calls ▸ recipient) (calls ▸ clockFinal) (calls ▸ timeAfter.le) (calls ▸ queueFinal)
    afterReads (calls ▸ rowsFinal)
  have onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events rx.t rx.t := by
    simpa only [wirePair] using onTime'
  have received : LastRecords deviceMtu (runsLaw laws) accepted (after (slotRecordId listener next)) :=
    TcpLayerTopRowsInvPlusArrive.lastRecords_finish_listener_handoff (accepted := prepared)
      (preparedShape.symm ▸ (listenerAfter.symm ▸ records)) run.prepared_state issuance.2 run.listener_refresh
  exact ⟨after, postReads, clockFinal, queueFinal, rowsFinal, notBeforeFinal, dueFinal, onTime,
    (AcceptedHandoff.listener_record_id mem run).symm ▸ received,
    fun existing => AcceptedHandoff.records_after mem run existing (fun _ => alignedFrame.other_records) received
      (by
        rw [TcpLayerTopCloseRowEnd.recordId_same run.donor_generation, donorAfter]
        exact rowEnd_of_donor reads rows donorActive.slot donorActive.live donorRecord
          donorActive.matched run.donor_end)⟩

/-- The public arrival commits both slot writes and chooses the number of the
SYN,ACK. Its records witness carries the ordinary LISTEN acceptance across the
native handoff marker. -/
theorem public_handoff_of_accepted {traffic : U8}
    (before : TcpTopRel mem laws config key cookieKey deviceMtu stepped (l ++ beforeEvents) h)
    (publicRun : ∀ result afterHost, TcpEffect.takeGeneral mem start net bytes syns traffic now deviceMtu =
      ok (result, afterHost) → Tcp.arrive_ready mem original now input = ok (.Done, afterHost))
    (clockRead : Tcp.step_clock mem start now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (findDonor : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some donor))
    (tick : Tcp.tick_row_for_take mem clocked donor clock = ok (false, stepped))
    (run : AcceptedHandoff mem stepped final donor listener net bytes decoded seg (TcpEffect.ceOf traffic) clock
      previous next closed prepared accepted)
    (native : TcpLayerTakeGeneral.AtRow mem stepped donor net bytes decoded seg traffic clock stepped.device_mtu
      (.Row listener) whole)
    (numbered : TcpLayerSynNumbered.Numbered mem final whole listener accepted seated)
    (rx : Rx) (more : RecvMore)
    (atTime : rx.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (below : tcpReading.below (downs h) (.record input) =
      .host (.segment (endsToPair accepted.ends).remoteSocket.address
        (endsToPair accepted.ends).localSocket.address (rx.input more)))
    (processed : rx.d.action = .process)
    (retired : ∀ es, TcpLayerTopJoin.RetiresWaits mem original whole es) :
    let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
      (endsToPair accepted.ends) rx more
    let lf := (l ++ beforeEvents) ++ events
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog lf) after (tcpCookieTags cookieKey) →
    ClockInv mem laws config key cookieKey deviceMtu final lf →
    HostQueueInv mem laws final lf →
    RowsInv mem laws config key cookieKey deviceMtu final after lf →
    NotBeforeInv deviceMtu mem laws final after lf →
    DueInv deviceMtu mem laws final after lf →
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At rx.t beforeEvents →
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l beforeEvents rx.t rx.t →
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ beforeEvents) events rx.t rx.t →
    LastRecords deviceMtu (runsLaw laws) accepted (after (slotRecordId listener accepted)) →
    (RecordsInv deviceMtu laws original cs → RecordsInv deviceMtu laws final after) →
    TimeWaitTakenRecords mem laws config key cookieKey deviceMtu original cs l h now input := by
  dsimp only
  intro reads afterClock queue rows notBefore due atBefore onTimeBefore onTime received carryRecords
  have taken := take_general_accepted_handoff mem clockRead decode segment keep findDonor tick run native
  have startMtu : start.device_mtu = deviceMtu := by
    rw [← before.clock_inv.device_mtu_eq, TcpLayerCookie.tick_row_for_take_device_mtu mem tick]
    obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem clockRead
    rfl
  rw [startMtu] at taken
  obtain ⟨related, _, reads', rows', notBefore', due', kept⟩ := (TcpLayerTopRowsInvPlusPrepare.seat_syn_iss_step
    (tcpTopRel_after_handoff before (slotRecordId donor previous)
    (slotRecordId listener next) (endsToPair accepted.ends) rx more input below
    reads afterClock queue rows notBefore due processed) reads rows notBefore due numbered.slot received
    numbered.owes numbered.unsent numbered.atClock numbered.run).2 whole numbered.update numbered.reports numbered.advice
  let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
    (endsToPair accepted.ends) rx more
  have records : RecordsStep mem laws config key cookieKey deviceMtu original cs whole ((l ++ beforeEvents) ++ events) :=
    ⟨_, reads', rows', notBefore', due', fun old => kept (carryRecords old)⟩
  have atEvents : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At rx.t events := handoff_at rx.t rfl
  have atAll := at_append atBefore atEvents
  have onTimeAll : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (beforeEvents ++ events) rx.t rx.t := by
    intro recovery
    rw [← List.append_assoc]
    exact onTime (onTimeBefore recovery)
  exact ⟨whole, beforeEvents ++ events, publicRun _ _ taken,
    by simpa only [List.append_assoc] using related,
    by simpa only [List.append_assoc] using records, atTime ▸ atAll, atTime ▸ onTimeAll, retired _⟩

#print axioms handoff_final_witness
#print axioms public_handoff_of_accepted

end TcpLayerTopCloseArriveHandoff
