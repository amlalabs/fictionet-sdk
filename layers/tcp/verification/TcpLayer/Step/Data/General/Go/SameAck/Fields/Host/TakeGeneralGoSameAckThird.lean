import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceTailOwes
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckKarnThird
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Owed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.TakeGeneralGoSliceReact
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields

variable {cookieKey : Option TcpCookieKey}
open TcpLayerArrive (ok_inj bind_ok_inv)

section Host

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopFrame

open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)

open TcpLayerTopDataGeneralGo

open TcpLayerTopDataGeneralGoTextRecv

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

open TcpLayerTopDataGeneralGoHost

open TcpLayerTopDataGeneralGoSameAckReact

open TcpLayerTopDataGeneralGoSameAck

variable {M Bf Rn Rw Ow : Type}

/-- The same-ACK host step (`take_general_go_slice_react`) on the duplicate ACK
that starts fast retransmit (`hthird`), against the record's log with `lossSuffix` after the
receive (the loss of SND.UNA, the congestion record, `cwndReduced` when ECN
is on). Proved here: the reaction's endpoint rules
(`TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step`), `cong_sync`
(`same_ack_cong_sync_slice_third`, with its premise `hbudget`), `karn_sync` (`same_ack_karn_third`), `retrans_timer_ge_lastSend`,
`ack_allowance_sync`, `ecn_sync` (`same_ack_ecn_sync_loss`, with `hoff`),
and `owed_sync` (`same_ack_owed_sync_slice`; no text, so RCV.NXT
stays). Named: `halive`, `hretrans`, `hrtimer_armed`, and the fresh loss's
`hnewreno` (NewReno's recovery end against the row's `recover`), `hlimited`
(Limited Transmit octets against `limited_sent`) and `hsmssCap`
(the row's SMSS within the endpoint's segment size cap after the receive). -/
theorem take_general_go_same_ack_third
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ offers, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ce offers =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hingress : Lookup.discardsIngress arv = false)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the arrival is the duplicate ACK that starts fast retransmit; its reaction is `lossSuffix`
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    -- the fields of the processed row not proved here, one by one
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (_hclock : eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val)
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val : Rat))
    -- the fresh loss's NewReno recovery end and Limited Transmit octets
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1)
    (hlimited : limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val)
    (hsmssCap : ∀ q, c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) (TcpSegmentRfc.netOf netR) inc.agreed
        (entries inc.log ++
          [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m]))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc)
    [noCookie : NoCookieKey cookieKey] :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key cookieKey s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est'⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) hfin (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
      (fun h _ => hce_back h) hbytes hdata samp hsamp
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes sameUna
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  -- `retrans_timer_ge_lastSend` and `ack_allowance_sync` against the arrival alone, carried
  -- over the reaction (`react_frame`, `react_kept`)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer (fun _ => hrtimer_armed)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_ack_allowance_sync (x := x) hmatch0 hft (by rw [hest]; intro h; cases h)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl (by rw [hx]; rfl)
      hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    rw [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hx]
    exact t_est
  -- the row after the ACK check carries the congestion values the run leaves
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  have hc2 : TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val (ecnOn c) =
      TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) := by
    unfold TcpLayerTopDataGeneralGoReact.lossSuffix
    rw [view.2.2.2.2.1]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h3 := hnow
      omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)) := by
    intro q optUrg
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step config.receive_bytes key
      (TcpSegmentRfc.netOf netR) (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) oldSynAcked hrfin
      timerWf.early_runs hgo
      hseg rfl (Or.inl hverd) hack hsyn hfin0 hak hthird.1 hthird.2.1 hthird.2.2 htime (ecnOn c) optUrg
      hnewreno hlimited (hsmssCap q)
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    ((TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c))
    (fun e he => Or.inl (lossSuffix_quiet c c' c.now.val (ecnOn c) e he))
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m])
      ((TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (u := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin0 (Or.inl hverd) hbytes
      oldSynAcked rfl hak hthird (ecnOn c) hbudget
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    have fast := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
        recvRoom recvLe (by omega) (by rw [hx]; exact hseg) (by rw [hx]; exact hrst)
        (by rw [hx]; exact hsyn) (by rw [hx]; exact hack) hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
        (by rw [hx]; exact hfin0) (by rw [hx]; exact (Or.inl hverd)) hbytes (by rw [hx]; exact hak)
        oldSynAcked hthird).1
    exact same_ack_cubic_sync_loss (x := x) env hmatch0 (Or.inl hest) oldSynAcked
      (by rw [hx]; exact hseg) (by rw [hx]; exact TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
      hgo view.2.2.2.2.2.1 fast
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc', ← hc2]
    subst hx
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := none) (reduced := ecnOn c) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin0 (Or.inl hverd) hbytes hak oldSynAcked
      hthird.1 hthird.2.1 hthird.2.2
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have h1 := hest1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at h1
    simpa [proj, procInc] using h1
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_ecn_sync_loss (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hak oldSynAcked rfl rfl rfl hestL1 hoff (Or.inl ⟨hthird.1, hthird.2.1, hthird.2.2, oldSynAcked,
        (by rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hseg.flags]; exact hfin0)]; rfl)⟩)
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl (fun e he => quietReact_react (lossSuffix_quiet c c' _ _ e he))
  have keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := by
    subst hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, retained, -⟩ :=
      same_ack_ecn_row
        (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
        (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
        timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
        (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
    exact retained
  exact take_general_go_slice_react
    (hloss := fun _ _ h => by
      rw [sameUna]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c' _ _ h)
    hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hingress hdisc hce hrst hsyn hack hrfin hnoKept hfin0 hverd hurg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hce_back hnet m hlocal hret samp hsamp hfits hfresh _ (lossSuffix_quiet c c' c.now.val (ecnOn c)) (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2) hstep hx hinc' hl' hb
    keepHold (open_fields (hsc := by
      rw [hinc']
      show StreamClosed (network inc.pair) inc.agreed (entries (procInc inc (Entry.received x m ::
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c))).log)
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
      have hne : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
      have hestL : established inc.agreed inc.proto = true := by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl
      by_cases hcut : eceCut c sg
      · -- the cut: the loss reaction's record within the cut, then `.cwndReduced`
        -- (`sc_same_ack_cut`)
        obtain ⟨cutView, _, _, _, _, _, _⟩ :=
          go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
        simp only [ackView, Prod.mk.injEq] at cutView
        exact TcpLayerTopStreamClosedRxCut.sc_same_ack_cut env hmatch0 hft hne hestL hseg
          (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo cutView.2.2.2.2.1 hcut none
      · exact TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hmatch0 hft hne rfl none
          (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg oldSynAcked
            hcut (by rw [hx]; rfl) _)) (by
      rw [hinc']
      exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc _ _ _ _
        (fun e he => quietReact_react (lossSuffix_quiet c c' _ _ e he))) hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
      intro _ hu _ _ _ _
      exfalso
      have h1 := congrArg UScalar.val hu
      have h2 := congrArg UScalar.val sameUna
      have h3 := congrArg UScalar.val sameIss
      omega)) contained
    (fun _ _ _ => ⟨Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
      by simp [TcpLayerTopDataGeneralGoReact.lossSuffix], Or.inr ⟨_, _, rfl⟩⟩)

#print axioms take_general_go_same_ack_third

end Host
end TcpLayerTopDataGeneralGoSameAckFields
