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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinAdvOfSynUnacked
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift open_go_advances)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section LeafResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopCloseArrivePeerFinResidual: the drop-in assembly of PeerFinGoInputsResidual from the leaf residual -/

/-- **The reaction step of a non-advancing bare in-order peer `<FIN>` on ESTABLISHED** (the field
`est_bare_nonAdv_leaf` had): `peerFin_nonAdv_reaction_step`, the tail keeping the ACK check's
state (`TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step`), our FIN unsent (`est_fin_none`). -/
theorem peerFin_est_bare_nonAdv_reaction :
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {ack : U64},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c → c.state = .Established → c.recv.fin = false →
    TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment = .accept →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    c'.recv.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack → ¬ c.send.una.val < ack.val →
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
    let rs := pinReaction c c2 c' ack sg c.now.val
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false) rs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded ack hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm hmatch0 hrec
    env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
    hack hfin htaken hchecks hingress hact hgo hrun hlift hnadv hready
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
    (by rw [hest]; intro h; cases h)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd
      (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).2.1
      hchecks hgo hrun htaken
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
        (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
          [] none) m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL hrr (arv.ce && ecnOn c) none none none []
  intro offer handed
  exact peerFin_nonAdv_reaction_step (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) hR hcs_nm hmatch0 hrec env hopen hiu
    (fun h0 => by rw [hest] at h0; cases h0) hseg hsyn hack hfin hgo hlift hnadv htk.send htk.congestion hrep
    (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
      have h1 := TcpLayerArrive.has_ack sg.flags
      rw [TcpLayerHas.has_eq] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
    htime hsmssCap (fun _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft (Or.inl hfin_none)).1)

#print axioms peerFin_est_bare_nonAdv_reaction

/-- **The reaction step of a bare in-order peer `<FIN>` on FIN-WAIT-2** (the field
`finWait2_bare_leaf` had): SND.UNA = SND.MAX (`finWait2_una_eq_max`), so the ACK does not advance
and the ACK check keeps the recovery state (no SACK entry), and the pinned reaction is the quiet
one (`peerFin_nonAdv_reaction_step`; a cut on the way into TIME-WAIT is the receive's,
`eventOk_cwndReduced_of_rx`). We closed first, so the receive leaves the log outside LAST-ACK. -/
theorem peerFin_finWait2_reaction :
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {ack : U64} {tv : U32},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c → c.state = .FinWait2 → c.recv.fin = false →
    TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment = .accept →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    c'.recv.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack → ack.val ≤ c.send.max.val →
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
    let rs : List (Entry Msg) :=
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false) rs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hfw2 hfresh hnoKept hcs_nm hmatch0 hrec
    env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
    hack hfin htaken hchecks hingress hact hgo hrun hlift hack_le hready
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := by rw [hfw2]; trivial
  have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
    (by rw [hfw2]; intro h; cases h)
  obtain ⟨hum, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm
    hmatch0 hfw2
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd
      (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).2.1
      hchecks hgo hrun htaken
  -- SND.UNA = SND.MAX: the ACK check takes no SACK entry, so the pinned reaction is the quiet one.
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
  obtain ⟨cg, c3, hframe, -, -, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery := by
    have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hnodup_cond)).1
    exact e.trans hframe.recovery_kept
  have hkept : c2.congestion.recovery = c.congestion.recovery := by
    rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
    · rw [same]; exact hc3
    · exfalso
      have hlt := entered.2.2.1
      rw [pre.1, pre.2.1, hum] at hlt
      exact Nat.lt_irrefl _ hlt
  have hnE : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE =>
    ((peerFin_nonAdv_entered env hrec.records.2.1.fast_una_le hfin_u8 hgo hlift hle).1 hE).1 hkept
  have hq : pinReaction c c2 c' ack sg c.now.val =
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
    unfold pinReaction
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnE), ite_eq_right_of_eq_false _ _ (eq_false hnadv)]
  -- We closed first (our FIN called), so the receive leaves the log outside LAST-ACK.
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None := hmatch0.fin_in_closing (Or.inr (Or.inl hfw2))
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
      (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hfw2]; intro h; cases h)
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  have hla : lastAck inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
      (arv.ce && ecnOn c) [] none)]) = false := by
    simp [lastAck, TcpLayerTopCloseArriveOpenFinRfc.activeClose_snoc_received_open, hac]
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
        (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
          [] none) m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL hrr (arv.ce && ecnOn c) none none none []
  have hstep : ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
    peerFin_nonAdv_reaction_step (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) hR hcs_nm hmatch0 hrec env hopen hiu
    (fun _ => hum) hseg hsyn hack hfin hgo hlift hnadv htk.send htk.congestion hrep
    (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
      have h1 := TcpLayerArrive.has_ack sg.flags
      rw [TcpLayerHas.has_eq] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
    htime hsmssCap (fun _ => hla)
  rw [hq] at hstep
  exact @hstep

#print axioms peerFin_finWait2_reaction

variable {M Bf Rn Rw Ow : Type}

/-- **We closed first**: a FIN-WAIT-1 or FIN-WAIT-2 row that has not taken the peer's FIN has
our CLOSE in its log before any peer FIN (`activeClose`), so a receive leaves the log outside
LAST-ACK (RFC 9293 section 3.10.4: LAST-ACK follows a CLOSE in CLOSE-WAIT). -/
theorem peerFin_lastAck_of_closed_first {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .FinWait1 ∨ c.state = .FinWait2) (hfresh : c.recv.fin = false) :
    lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None :=
      hmatch0.fin_in_closing (hst.elim Or.inl (fun h => Or.inr (Or.inl h)))
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
      (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft
            (by rcases hst with h | h <;> rw [h] <;> intro h' <;> cases h')
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  simp [lastAck, TcpLayerTopCloseArriveOpenFinRfc.activeClose_snoc_received_open, hac]

#print axioms peerFin_lastAck_of_closed_first

/-- **`AdvReactionOk` of an ACK of our SYN on FIN-WAIT-1** (SND.UNA = ISS, a CLOSE in
SYN-RECEIVED left the row), for any CE mark, queue and urgent report, the receive tail keeping
the ACK check's congestion state. The ACK takes no SACK entry (`peerFin_fw1_iss_ack`), so the
burst carries the processed row's congestion record and `cwndReduced` exactly on a `handle_ece`
cut (`pin_facts`). The old log is not established, so the record is the first one
(`first_adv_reaction`, RFC 5681 section 3.1): SMSS is the send MSS (`Fw1SynCong`) within the cap
(`smss_le_smssCap_of_cap`); the ACK covers no text (the octets acknowledged end at our FIN at
ISS + 1, or SND.MAX is ISS + 1), so cwnd does not grow and stays within the initial window, one
SMSS after a lost SYN or SYN,ACK. A cut needs the window not yet reduced
(`cut_not_reduced_of_una_iss`); we closed first, so the log after the arrival is not LAST-ACK. -/
theorem peerFin_fw1_iss_adv_reaction {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false) (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss) (hfresh : c.recv.fin = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hack_le : ack.val ≤ c.send.max.val) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (htailCong : c'.congestion = c2.congestion)
    (hest' : established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
      ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)) m
      (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val hui
    omega
  have hnl : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]; exact env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnl)
  obtain ⟨hmax2, hmss2, -, hnf2, -, -, -, hcwnd⟩ :=
    peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hack_le hadv
  obtain ⟨hpc, hpr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)
  rw [hpc, hpr]
  -- the ACK covers no text: SND.MAX is ISS + 1, or our FIN sits at ISS + 1
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have hnotext : ack.val ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1 := by
    have hlen := hmatch0.syn_unacked_no_text hft hui hfw1
    have hlenv : c.send_buffer.len.val = 0 := by rw [hlen]; rfl
    have hmb := hRows.send_max_le_buf at_ c hslot hft
    unfold textStart at hmb
    cases hf : c.send.fin with
    | Sent at' =>
      have h1 := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
        (Or.inr (Or.inr hfw1)) at' hf).2
      exact Or.inr ⟨at', rfl, by omega⟩
    | None => rw [hf] at hmb; left; simp only at hmb; omega
    | Queued => rw [hf] at hmb; left; simp only at hmb; omega
  have hcong := hrec.records.2.1.fw1_syn_cong (Or.inl hfw1) hui
  have hmssv : c'.congestion.mss.val = c.congestion.mss.val := by
    rw [htailCong]; exact congrArg UScalar.val hmss2
  have hcw : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val := by
    rw [htailCong]; exact hcwnd hnotext
  have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hmatch0.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  have hss : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
  have hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net
      inc.agreed (entries inc.log) :=
    TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap hmatch0 hrec.records.2.2.1 hrb.routes_empty hft
      (by rw [hfw1]; intro h0; cases h0) hss env.peer_syn
      (by rw [hcong.1.mss_eq]; exact (hmatch0.agreed_sync hft hss).1) (config.receive_bytes (slotRecordId at_ c)) key net hnet
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  let x := openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)
  have hsynx : x.seg.header.flags.syn = false := hsyn
  have hsyn' : x.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := x) hR hmatch0.in_names hmem
    ⟨hdst, hsrc⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have hpost := (TcpLayerTopDataGeneralGoRttInputs.advancing_post_una (x := x) hmatch0 hft
    env.iss_lo env.iss_le_una env.una_le_max env.max_lim env.flight_le hseg.ack rfl hack hlift hadv
    hack_le).1
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := x) (m := m) hmatch0 hrec.records.1 hft htr
    env.ts_now tsAfter env.snd_una env.snd_nxt env.una_le_max (by have := env.flight_le; omega)
    hadv hack_le hpost htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows hslot hft (hmatch0.pair_eq hft)
      hnet hdst hsrc)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received x, List.mem_singleton_self _, rfl⟩)))
    htv
  have hwit := TcpLayerTopDataGeneralGoRttInputs.open_rtt_witness (tv := tv) hmatch0 hrec.retry
    env hseg hack hgo hlift bts ceHon q
  exact TcpLayerTopHandshakeSynRecvGoReact.first_adv_reaction (config.receive_bytes (slotRecordId at_ c)) key net htr hmatch0
    hnest hest' hseg rfl (.of_no_syn hsyn) rfl hrr (by rw [hmssv]; exact hcap)
    (by rw [hmssv]; exact Nat.le_trans hcw hcong.1.iw_cap)
    (fun hl => by rw [hmssv]; exact Nat.le_trans hcw (hcong.2 hl))
    (peerFin_lastAck_of_closed_first hmatch0 (Or.inl hfw1) hfresh) hrb.ecn_may_mark
    hwit honce
    (fun hc => TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss hmatch0 hft rfl rfl rfl hui hc)

#print axioms peerFin_fw1_iss_adv_reaction

/-- **`AdvReactionOk` of the bare in-order peer `<FIN>` on FIN-WAIT-1 with our SYN unacknowledged**
(the field `finWait1_bare` had): the arrival acknowledges our SYN (`open_go_advances`),
the bare FIN's tail keeps the ACK check's congestion state (`FinTailKeep`), and the log after it
is established: `peerFin_fw1_iss_adv_reaction`. -/
theorem peerFin_finWait1_bare_adv_reaction :
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {ack : U64} {tv : U32},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c → c.state = .FinWait1 → c.send.una = c.send.iss →
    c.recv.fin = false →
    TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment = .accept →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    c'.recv.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack →
    c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    let samp := sampOf (runsLaw laws) c sg.stamps ack tv
    let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
    let optCong := pinCong c c2 c' ack
    let emitCwndRed := pinCwndRed c c2 ack sg
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hfw1 hui hfresh hnoKept hcs_nm hmatch0
    hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
    hack hfin htaken hchecks hingress hact hgo hrun hlift hlo hack_le htv hready
    _ _ _ _ _ _ _ _ _ _ _ _ _
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have hiss_max := peerFin_iss_lt_max_of_ready hmatch0 env hft hready
  have hadv := open_go_advances env hgo hlift hui
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd
      (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).2.1
      hchecks hgo hrun htaken
  exact peerFin_fw1_iss_adv_reaction hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn
    hack hnet hdst hsrc hrr hfw1 hui hfresh hgo hlift hack_le hadv htv htk.congestion hready

#print axioms peerFin_finWait1_bare_adv_reaction

end LeafResidual
end TcpLayerTopCloseArrivePeerFinResidual
