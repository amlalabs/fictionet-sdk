import TcpLayer.Lemmas.Handshake.Cookie.Seated.ReplyPaced
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Fields
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Front
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Take
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Parts
import TcpLayer.Lemmas.Handshake.Cookie.Final.GoReact
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Groups
import TcpLayer.Lemmas.Handshake.Cookie.Host2.Step
import TcpLayer.Lemmas.Handshake.Cookie.Rows.Seated
import TcpLayer.Lemmas.Handshake.Cookie.Confirms
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.OfListen
import TcpLayer.Lemmas.Handshake.Cookie.Host.ValidNil
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ProcAdvRestAwaits
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Admitted
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Step
import TcpLayer.Lemmas.Handshake.Cookie.Final.WindowWaits
import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Effect.Arrive.OpenTimerStep

/-!
# The seated cookie step, composed

RFC 4987 §3.6: one general-path call at the device MTU on a LISTEN row the lookup named seats the
connection a valid cookie <ACK> confirms (`open_cookie_listener`: the rebuilt
<SYN> accepted, ISS at SEG.ACK-1, the <SYN,ACK> marked sent) and gives the
seated SYN-RECEIVED row the <ACK> in the same call, which leaves it
ESTABLISHED (RFC 9293 §3.10.7.4). The record of the LISTEN row logs the
rebuilt <SYN> (`synRx`), the rebuilt <SYN,ACK> (`synAckTx`), the <ACK>
(`ackRx`) and the <ACK>'s reactions (`cookieRest`).

`cookieSeatStep_of_records` composes `CookieSeatStep` from the proved parts:

* the take (`seat_take`: `Row at_`, the final row ESTABLISHED);
* the record's side (`Opening`) and the seat (`Run`), from `SeatFront` and
  `SeatedRun`;
* the final row's `ProcRowOk` (`seated_final_procRowOk`), with the seated
  log's endpoint trace (`cookie_seat_trace_of_listen`), the final row's open
  fields (`seatFieldsHyp`), the <ACK>'s urgent report and congestion record
  (`seated_urgent`, `seated_record`);
* the host groups (`seated_groups`), the host half (`cookie_seat_host_and_ontime`),
  `RowsInv` (`seated_rowsInv`) and the records step (`seated_recordsStep`);

and from the named statements of `Compose/Hyps.lean`: the final record's
pending obligations (`SeatPendingHyp`, the history lane's restatement), the
final row's records (`SeatRecordsHyp`, `SeatRetryHyp`, lane e3's lemmas) and
the event rules of the open's protocol log (`SeatValidHyp`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopHandshakeArriveBase TcpLayerTopDataHostBurst TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- **The seated cookie step**, from the named statements. See the module
comment. -/
theorem cookieSeatStep_of_records {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    (records : SeatRecordsHyp) (retry : SeatRetryHyp) (npo : SeatPendingHyp)
    (valid : SeatValidHyp) :
    TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu := by
  intro M Bf Rn Rw Ow mem laws config key after l events h start clocked startNow clock proto dg
    srcA dstA net0 bytes syns ce segIn decoded seg sg at_ row cs F hR hRows hNB hDue S v6ev
  obtain @⟨codec, row2, listener, accepted, seatedRow, ends, peerMss, peerIsn, back, free, sent,
    keyc, bits, slot2, state2, readEnds, cookieOk, route, admitted, slotMut, acceptSyn, room, seatIss,
    synAckEnd⟩ := S
  rcases TcpLayerCookieConfirms.isn_cases mem cookieOk with acked | probe
  swap
  · exact TcpLayerCookieProbe.probe_seatOut F hR hRows hNB hDue v6ev keyc bits slot2 state2
      readEnds cookieOk route admitted slotMut acceptSyn room seatIss synAckEnd probe
  -- The hook's run.
  have confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net0 decoded sg syns clock deviceMtu =
      ok { after with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent clock)) } :=
    TcpEffect.open_cookie_listener_of_run mem
      (.seated keyc bits slot2 state2 readEnds cookieOk route admitted slotMut acceptSyn room seatIss
        synAckEnd)
  -- Between calls the stash is 0, so the hook seated at the device MTU.
  have mtuEq : TcpEffect.confirmMtu after deviceMtu = deviceMtu := by
    unfold TcpEffect.confirmMtu
    split
    · next zero => rw [zero]; exact F.rel.clock_inv.cookie_ack_mtu_zero
    · rfl
  rw [mtuEq] at route acceptSyn
  -- The listener the hook seated on is the LISTEN row.
  have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ =
      ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := F.slot; exact hr
  have hlistener : listener = row := by
    obtain ⟨o, b', read, write⟩ := laws.rows.1 after.rows at_
    rw [slotMut] at write
    have same := (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1
    rw [← same, hrow] at read
    exact (Option.some.inj (TcpLayerScoreboard.ok_inj read)).symm
  rw [hlistener] at slotMut acceptSyn
  set L := l ++ events with hL
  set c := TcpEffect.cookieSynAckSent seatedRow sent clock with hc
  -- The seat.
  have run : Run mem laws config key cookieKey deviceMtu after cs L at_ row clock sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent :=
    ⟨hRows, hNB, F.slot, F.lis, by rw [accept_now]; exact acceptSyn, seatIss, synAckEnd,
      F.rel.clock_inv.device_mtu_range⟩
  -- The segment, the ends, the pair and the network.
  obtain ⟨x, hrecv, hxhdr, hrel, hfit, hdata⟩ := ack_segment F.dec F.seg_eq
  obtain ⟨hpair, hnetE, hlp, hrp⟩ := seat_ends F.net_of readEnds
  set net := netSwap (netOf net0) with hnet
  set p : Pair Address := ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
    ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ with hp
  have pairNet : network p = some net := F.net_pair _ _
  have localNet : net.localAddress = tcpToAddr dstA := TcpLayerTopRecoverable.network_localAddress pairNet
  obtain ⟨noOptions, noRoute, unspec⟩ := segIn_meta F.below_eq
  have localGroup : net.localGroup = false := by
    have hb := F.bcast_eq
    rw [F.not_broadcast] at hb
    simp only [Bool.false_eq, Bool.or_eq_false_iff] at hb
    exact hb.2
  -- The take.
  obtain ⟨sack, sackLen, ce', c', back3, hrun, hest, write3, htake⟩ :=
    seat_take F.advance F.lookup F.dec F.seg_eq F.ign run acked confirm slotMut readEnds bits hrel hfit
  -- The record in LISTEN.
  obtain ⟨-, inc, hlast, hrm_old, -⟩ := (hRows.slot_wf at_ row F.slot).listener F.lis
  obtain ⟨init, hcs⟩ := List.getLast?_eq_some_iff.mp hlast
  set nm := slotRecordId at_ row with hnm
  have hrec_nm := hR.1 nm hrm_old.in_names
  rw [hcs] at hrec_nm
  have hmem : inc ∈ init ++ [inc] := List.mem_append_right _ (List.mem_singleton_self _)
  have hclean := TcpLayerTopHandshakeArriveListenSyn.listen_clean_of_history hrm_old F.lis hrec_nm
  have hstart := TcpLayerTopHandshakeListenSynTrace.inc_start_fresh_or_listen hrec_nm hclean.1
  have notReopened : inc.start.isReopened = false := by
    rcases hstart with h0 | h0 <;> rw [h0] <;> rfl
  have awaiting := (hrm_old.listen_sync F.lis).2.1
  -- Times: every event of the log is at or before the call's clock.
  have hhost : ∀ e ∈ toHostLog L, ∀ ta, e.time = some ta → ta ≤ clock.val := by
    intro e he ta hta
    rw [← F.clock_after]
    exact F.rel.clock_inv.host_time_le e he ta hta
  have before : ∀ e ∈ entries inc.log, e.time ≤ clock.val :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hhost hrm_old.in_names inc
      (by rw [hcs]; exact hmem)
  have hRclock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L clock =
      clock.val := by
    unfold Rfc.clock
    rw [← F.rel.clock_inv.clock_eq, F.clock_after]
    exact Nat.max_eq_right (callTime_le clock)
  -- The cookie's tag and the confirmation.
  have htag := seat_tag (keyc.symm.trans F.rel.clock_inv.cookie_key_sync)
  have hconf : Cookie.confirms (TcpLayerCookieTag.tcpCookieTag codec.key) net clock.val x =
      some (peerMss.val, UInt32.ofBitVec peerIsn.bv) := by
    have h0 := TcpLayerCookieConfirms.confirms_of_cookie_of mem x keyc cookieOk
      (by simp only [hxhdr, hrp]) (by simp only [hxhdr, hlp]) hrel.seq hrel.ack hrel.flags
    rwa [hnetE] at h0
  have localPort : ends.local_port = row.ends.local_port :=
    TcpLayerCookieFinal.seated_localPort readEnds F.takes.1.2.1
  -- The record's entries.
  set localMss := c.incarnation.agreed.receive_mss.val with hlocalMss
  set q : List UInt32 := TcpLayerTopDataRunsMem.boardSeqs
    (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList with hq
  set a := seatAgreed peerMss.val with ha
  set r := synRx clock.val net segIn x (UInt32.ofBitVec peerIsn.bv) peerMss.val with hr
  set rm := segIn.ip with hrm
  set s := synAckTx clock.val net x (UInt32.ofBitVec peerIsn.bv) localMss with hs
  set sm := seatSm net (entries inc.log) with hsm
  set y := ackRx c clock.val segIn x q with hy
  set ym := segIn.ip with hym
  set optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg with hoptUrg
  set cv := cvOf c' with hcv
  set es := TcpLayerCookieHost2.cookieEs y.t optUrg cv with hes
  set rest := cookieRest nm y.t optUrg cv with hrest
  set evs := openEvs nm p r rm s sm y ym ++ rest with hevs
  have op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key L nm row inc clock sg ends peerMss peerIsn net
      (TcpLayerCookieTag.tcpCookieTag codec.key) localMss p a r rm s sm y :=
    { matched := hrm_old
      clean := hclean
      checked := ⟨_, _, hrec_nm.incOk inc hmem⟩
      start := hstart
      before := before
      localBound := localBound_of_takes F.takes
      confirms := hconf
      ackSeg := hrel
      synSeg := rfl
      synAckSeg := rfl
      ackAt := rfl
      synAt := rfl
      synAckAt := rfl
      ackTaken := rfl
      synTaken := rfl
      synAccepted := rfl
      synQueued := rfl
      synPassive := rfl
      synFresh := rfl
      synCe := rfl
      synAckEct := rfl
      pair := hpair
      network := pairNet
      device := TcpEffect.v6Device_ends_of readEnds v6ev
      agreedMss := rfl
      agreedRcv := rfl
      agreedSnd := rfl
      agreedTs := rfl
      agreedPaws := rfl
      acked := acked }
  have clockFar : clock.val < seq.FAR.val := by
    rw [← F.clock_after]; exact F.rel.clock_inv.clock_lt_far
  have notPaced : y.d.throttled = false :=
    TcpLayerCookieReplyPaced.rxReplyPaced_never
      (by
        have sync := (TcpLayerCookieSeatedPremises.seated_synRecvEnv run op.toSeating).invalid_ack_sync
          (config.receive_bytes (slotRecordId at_ row)) key
        rw [TcpLayerCookieSeatedPremises.invalidAckAt_rs] at sync
        exact sync)
      (by rw [(TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
        run.synAckEnd).2.2.2.2.2.1]; exact clockFar) _ _
  have ack : SeatAck mem laws c c' sg bytes sack sackLen ce' .None y :=
    ⟨bits, hfit, hrun, hdata, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ctx : SeatCtx mem laws config key cookieKey deviceMtu after cs L at_ row clock sg ends peerMss peerIsn accepted
      free seatedRow sent nm inc net (TcpLayerCookieTag.tcpCookieTag codec.key) localMss p a r rm s
      sm y bytes sack sackLen ce' .None c' :=
    ⟨run, op, rfl, localPort, ack, clockFar⟩
  have sh := op.shape
  -- The rebuilt <SYN> arrives as the <ACK> did, from a source the seat admitted.
  obtain ⟨srcValid, srcSpec⟩ := admitted_source r.seg (by rw [sh.r_flags]; rfl) F.net_of F.syns_eq
    admitted.1 F.srcv_eq unspec
  -- The open's protocol log meets the event rules.
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 a
      [.received r, .sent s, .received y] :=
    valid ctx (by
        rw [F.bytes_eq]
        exact received_swap _ _ _ hrecv)
      (F.loc_eq.trans localNet.symm) noOptions noRoute F.not_broadcast srcValid srcSpec localGroup
  -- The seated log's endpoint trace.
  obtain ⟨oldNet, -, -, checked⟩ := hrec_nm.incOk inc hmem
  rw [notReopened] at checked
  have htr0 := TcpLayerCookieTrace.cookie_seat_trace_of_listen (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu)
    key (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key oldNet net inc.agreed a tcpEndpointConfig row.bound
    (entries inc.log) (TcpLayerCookieTag.tcpCookieTag codec.key) peerMss.val localMss r rm s sm y
    checked hclean.2.2.1 awaiting before (TcpLayerCookieHost.validNil_of_valid hvalid) rfl
    (localBound_of_takes F.takes) hconf rfl rfl rfl rfl hvalid rfl rfl rfl noRoute
    (F.loc_eq.trans localNet.symm) rfl rfl ⟨rfl, rfl⟩
  have htr : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig
      (seatInc inc p a r rm s sm).agreed (entries (seatInc inc p a r rm s sm).log)
      (seatInc inc p a r rm s sm).start.isReopened (fun _ => []) false true := by
    rw [seatInc_entries]
    exact (show (seatInc inc p a r rm s sm).start.isReopened = false from notReopened) ▸ htr0
  -- The host the take leaves.
  set s3 : Tcp M Bf Rn Rw Ow := { after with rows := back (some c) } with hs3
  set final : Tcp M Bf Rn Rw Ow := { s3 with
    rows := back3 (some c')
    reports_owed := c'.reports.pending || after.reports_owed } with hfinal
  obtain ⟨cnt1, rows1⟩ := laws.rows.2.1 after.rows at_ row back slotMut c
  obtain ⟨cnt3, rows3⟩ := laws.rows.2.1 (back (some c)) at_ c back3 write3 c'
  have hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows :=
    cnt3.trans cnt1
  have hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows at_ =
      ok (some c') := by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back3 (some c')) at_ = _
    rw [rows3 at_]; simp
  have hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j := by
    intro j hj
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back3 (some c')) j = _
    rw [rows3 j, rows1 j]
    simp [hj]
  -- The go step on the seated row: the host frame and the reports.
  obtain ⟨st0, -, -, gen0, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  have recv := seated_receive run
  obtain ⟨-, hverd, ⟨hrst, hsyn, hackf⟩, ackv, -, -, -, -, -, hlift, hadv, hmax, hlow, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd acked rfl wf
      bits op.ackSeg sack sackLen
  obtain ⟨hostF, -, -, hrepNone, hrepSome, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_host st0 wf recv.hrfin recv.hnoKept op.ackSeg hrst
      (TcpLayerOldSyn.past_of_no_syn hsyn) hackf hverd hfit hlift hadv hmax hlow hrun
  obtain ⟨start0, -, -, hseat⟩ := run.closed
  have rowFacts := run.rowFacts
  have hgen : c'.generation = row.generation := hostF.generation.trans gen0
  have hreports : c.reports = row.reports := by
    rw [hc, hseat]; exact rowFacts.reports
  -- The final row's `ProcRowOk`.
  have hawaits : awaitsAt nm (toHostLog (seatCalls L nm p r rm s sm ++
      TcpLayerTopDataGeneralProcEvs.procEv nm p y ym :: rest)) =
      awaitsAt nm (toHostLog (seatCalls L nm p r rm s sm)) :=
    TcpLayerTopCloseArriveClosingGoClasses.awaitsAt_proc_advRest_any nm nm _ p y ym y.t none optUrg
      (some cv) false [] (fun _ h0 => nomatch h0)
  have hok : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu final
      (L ++ evs) at_ c' (openInc inc p a r rm s sm y ym es) :=
    TcpLayerCookieFinal.seated_final_procRowOk run op rfl localPort htr bits hfit hrun hdata rfl rfl rfl
      rfl rfl rfl rfl (cookieEs_ackObs y.t optUrg cv)
      (cookieEs_one y.t optUrg cv) (npo ym ctx) hawaits (seatFieldsHyp ym ctx htr)
      (by show clock.val ≤ after.clock.val; rw [F.clock_after]) clockFar
  have timed := TcpEffect.arrive_open_general_with_timer hrun (fun _ => by rw [hseat]; rfl) wf.sack_board
  have wake := TcpEffect.settled_iff.mp (timed.settled fun finite => absurd run.seatedFacts.timerPersist finite)
  have rowNow : c'.now = after.clock := hostF.clock.trans (Eq.trans (show c.now = clock from now0) F.clock_after.symm)
  -- The host groups.
  obtain ⟨hclk', hq', hNB', hDue', logged, openFirst⟩ :=
    TcpLayerCookieInv.seated_groups (s' := final) (now := clock) (init := init) (urg := optUrg)
      (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym) (es := es) (rest := rest)
      F.rel hRows hNB hDue F.slot F.lis rfl hRclock.symm rfl rfl (cookieRest_internal nm y.t optUrg cv)
      (fun hn => by rw [hrest, hn]; exact cookieRest_no_report nm y.t cv)
      (fun n hn => by rw [hrest, hn]; exact cookieRest_urgent nm y.t cv n)
      (by show after.clock.val = max (callTime clock) after.clock.val
          rw [F.clock_after]; exact (Nat.max_eq_right (callTime_le clock)).symm)
      rfl rfl rfl rfl rfl
      (by
        show (c'.reports.pending || after.reports_owed) =
          (after.reports_owed || row.reports.pending || c'.reports.pending)
        cases hro : after.reports_owed with
        | false =>
          rw [F.rel.host_queue.reports_owed_sound hro at_ row F.slot]
          simp
        | true => simp)
      rfl rfl rfl rfl rfl rfl hs2_cnt hs2_ne hs2_at hgen
      (congrArg UScalar.val rowNow).le
      (by rw [show c'.state = .Established from hest]; intro h0; cases h0)
      (by rw [hostF.deferred, hseat]; exact rowFacts.notDeferred)
      (fun _ => by rw [hostF.advice, hseat]; exact rowFacts.noAdvice)
      (fun hn => by
        have h' : c'.reports = row.reports := (hrepNone hn).trans hreports
        refine ⟨by rw [h'], ?_⟩
        unfold rowPendingReports
        rw [h'])
      (fun n hn => hreports ▸ hrepSome n hn)
      hok
      (rowNow ▸ wake)
      (by
        rw [TcpLayerCookieHost.openInc_entries, List.append_assoc]
        refine TcpLayerLetGo.answered_of_start hclean.1 fun t member => ?_
        obtain ⟨⟩ | ⟨_, ⟨⟩ | ⟨_, ⟨⟩ | ⟨_, again⟩⟩⟩ := member
        rcases cookieEs_ackObs y.t optUrg cv _ again with h | h | h | h | h <;> simp at h)
      (timed.stamps.trans (by
        rw [hseat]; exact rowFacts.stamped))
      (TcpLayerCookieFinal.seated_window_waits run op localPort hrun hok hest
        wake (cookieEs_ackObs y.t optUrg cv) fun e member => by
          rcases List.mem_append.mp member with urgent | same
          · obtain ⟨_, rfl⟩ := TcpLayerTopCloseArrivePeerFinResidual.mem_optEntry_urgent urgent; rfl
          · cases List.mem_singleton.mp same; rfl)
  -- The host half.
  obtain ⟨hkept, hR', hAt, hOnTime⟩ :=
    TcpLayerCookieHost2.cookie_seat_host_and_ontime (s2 := final) (row' := c') (now := clock)
      (b := .Upward (.Transport proto dg)) (init := init) (optUrg := optUrg) (cv := cv) (rest := rest)
      (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym) (net := net) (peerMss := peerMss.val) (localMss := localMss)
      F.rel hR hRows htag F.slot F.lis hcs hclean F.takes F.net_of rfl awaiting pairNet
      ⟨by rw [ackRx_seg, hxhdr], by rw [ackRx_seg, hxhdr]⟩ before hRclock.symm hconf rfl rfl rfl rfl
      hvalid (localBound_of_takes F.takes) rfl rfl
      ⟨by
          show discardsSyn r.arrival = false
          simp [discardsSyn, hr, synRx, ackArrival, F.not_broadcast, srcValid, srcSpec],
        by show discardsBroadcast r.arrival = false; exact F.not_broadcast,
        by rw [show r.arrival.segment = r.seg from rfl, sh.r_flags]; rfl,
        by rw [show r.arrival.segment = r.seg from rfl, sh.r_flags]; rfl,
        by rw [show r.arrival.segment = r.seg from rfl, sh.r_flags]; rfl, Or.inl rfl⟩
      admitted.2 rfl rfl
      (by
        show (discardsBroadcast y.arrival || discardsSyn y.arrival) = false
        have hnosyn : x.header.flags.syn = false := sh.y_syn
        simp [discardsBroadcast, discardsSyn, hy, ackRx, openRx, ackArrival, F.not_broadcast, hnosyn])
      rfl rfl noRoute
      (fun h0 => by simp [hy, ackRx, openRx, ackArrival, noRoute] at h0)
      (F.loc_eq.trans localNet.symm) rfl (F.loc_eq.trans localNet.symm) rfl ⟨rfl, rfl⟩ ⟨rfl, notPaced⟩
      (TcpLayerCookieFinal.seated_urgent run op localPort bits hfit hrun rfl)
      (TcpLayerCookieFinal.seated_record run op bits hfit hrun noRoute
        (by simp [hy, ackRx, openRx, ackArrival, noRoute]) (config.receive_bytes (slotRecordId at_ row)) ym optUrg)
      (toHostLog_cookieRest nm y.t optUrg cv) (cookieRest_internal nm y.t optUrg cv)
      F.below_eq hclk' hq' hs2_cnt hs2_at hs2_ne hgen (by rw [show c'.state = .Established from hest]; trivial)
  -- `RowsInv` after.
  have hrows' := TcpLayerCookieRows.seated_rowsInv (values := op.toSeating.firstOf) (s2 := final) (init := init) (optUrg := optUrg)
    (cv := cv) (rest := rest) (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym) (net := net) (peerMss := peerMss.val) (localMss := localMss) hR hRows F.slot F.lis hcs hclean F.takes F.net_of rfl hconf rfl rfl rfl
    rfl rfl rfl (cookieRest_internal nm y.t optUrg cv) hR' hclk' hs2_cnt hs2_at hs2_ne rfl hgen hest hok
  -- The records step.
  have hstep := TcpLayerCookieRows.seated_recordsStep (s2 := final) (init := init) (es := es) (rest := rest)
    (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym)
    hRows F.slot F.lis rfl rfl (cookieRest_internal nm y.t optUrg cv) hs2_cnt hs2_at hs2_ne hgen (by rw [show c'.state = .Established from hest]; trivial) (by rw [show c'.state = .Established from hest]; nofun)
    hR' hrows' hNB' hDue' (records ym ctx hok (seatFieldsHyp ym ctx htr))
    (retry ym init ctx hcs hok (seatFieldsHyp ym ctx htr))
  obtain ⟨cs', reads', rows', nb', due', -⟩ := id hstep
  refine ⟨.Row at_, final, evs, htake, ?_, ?_, ?_, hstep, ?_⟩
  · exact ⟨hkept, hclk', hq', ⟨cs', reads', rows', nb', due'⟩, logged, openFirst⟩
  · rw [← hRclock]; exact hAt
  · have h0 := hOnTime hrows'
    rw [hRclock] at h0
    exact h0
  · refine TcpLayerTopJoin.RetiresWaits.of_listener_action F.slot hs2_ne (.inr ?_)
    refine ⟨⟨some p, none, .rebuilt (.received r rm)⟩, r, rm, ?_, rfl⟩
    change rebuiltRxEv nm p r rm ∈ evs
    exact List.mem_cons_self

#print axioms cookieSeatStep_of_records

end TcpLayerCookieCompose
