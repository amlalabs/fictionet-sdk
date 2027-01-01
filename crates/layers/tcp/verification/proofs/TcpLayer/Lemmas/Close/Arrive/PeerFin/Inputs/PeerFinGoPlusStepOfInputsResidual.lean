import TcpLayer.Effect.Arrive.OpenTimerStep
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.OtherUnkept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_sync_state open_data_open_with_state open_data_ack_go_fields
  open_data_ack_always_go take_general_open_ticked arrivalClock_val
  fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new)
open TcpLayerTopCloseArrivePeerFinGoRow (peerFin_go_row_fields)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinTake (finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords LiveRecords RecordsInv TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Universal

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Whenever `URG = false` or `(peerFinSeq inc.agreed inc.proto).isSome = true`, `optUrg = none`
discharges all three urgent-offset/urgent-set conjuncts of `PeerFinGoInputs`. -/
theorem peerFin_no_urg_clauses {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (hno : x.seg.header.flags.urg = false ∨ (peerFinSeq inc.agreed inc.proto).isSome = true) :
    (∀ n, (none : Option Nat) = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, (none : Option Nat) = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
    (∀ n, (none : Option Nat) = some n → UrgentSet c.reports c'.reports n) := by
  refine ⟨fun _ h => (by cases h), fun _ hnone uOff hu _ _ => ?_, fun _ h => (by cases h)⟩
  exfalso
  rcases hno with hnurg | hsome
  · rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto x hnurg] at hu
    cases hu
  · cases hp : peerFinSeq inc.agreed inc.proto with
    | none => rw [hp] at hsome; cases hsome
    | some _ => rw [hp] at hnone; cases hnone

end Universal

/-- **Factored residual for `PeerFinGoInputs` over `TcpTopRel`**:
universally discharges across all four open-data states:
- `open_go_ack_lift` (lifted `ack` and window bounds);
- `open_ts_sample` (`sampOf`, `rttOf`, and the RTTM timestamp witness);
- `peerFin_crossingAckCompatible` (unconditional outside `FinWait1`, and on `FinWait1`
  with `ISS < UNA`; on `FinWait1 ∧ SND.UNA = ISS` the send shift is read from the row
  reads, `RowReads.shift_off`);
- `peerFin_go_host_fields_of_procRowOk` (all 7 host fields of `c'`);
- `peerFin_closeWait_dup_step`, `peerFin_closeWait_dup_snd_sync`,
  `peerFin_closeWait_dup_row_clauses` (`CloseWait` duplicate `<FIN>` with `c.recv.fin = true`);
- `peerFin_bare_snd_sync`, `peerFin_est_bare_adv_cong_sync_any`, and
  `peerFin_est_bare_same_ack_cong_sync`
  (bare in-order `<FIN>` on `Established` advancing-ACK, `Established` same-ACK,
  and `FinWait1`/`FinWait2`). -/
structure PeerFinGoInputsResidual (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  /-- Duplicate `<FIN>` on `CloseWait` with `c.recv.fin = true`: `q = []`, `optUrg = none`,
  `ReceiveQueueOk`, `CrossingAckCompatible`, all 4 urgent/report conjuncts, all 7 host fields,
  `c'.state = .CloseWait`, `FinTailKeep c2 c'`, `Fld.snd_sync`, and (when `rxVerd = .accept`)
  `c'.owes = true` + all `peerFin_closeWait_dup_row_clauses` are already discharged. The CE mark
  is honored only on an in-window segment (`rxInWin`, RFC 3168 section 6.1.5). -/
  closeWait_dup :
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
      SlotSome mem s at_ c →
      c.state = .CloseWait → c.recv.fin = true →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      LiveRecords deviceMtu (runsLaw laws) c inc →
      OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      arv.returnRoute = none →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          samp
        let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
        (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
  /-- In-order `<FIN>` taken (`c'.recv.fin = true`: text, if any, taken whole, then the FIN at
  the new RCV.NXT; any URG) on `Established` with advancing ACK (`c.send.una.val < ack.val`):
  `q = []`, `optUrg = none`, `ReceiveQueueOk`, `CrossingAckCompatible`, all 4 urgent/report
  conjuncts, all 7 host fields, `c'.state = .CloseWait`, `c'.ack_owed = true`, `c'.owes = true`,
  `FinTailKeep c2 c'`, `StateSyncAt`, `RcvFinAt`, `needsAck = true`, `Fld.snd_sync`, and full
  `Fld.cong_sync` (`peerFin_est_bare_adv_cong_sync_any`
  covering both `¬ advEntered` and `advEntered`) are already discharged. -/
  est_bare_adv :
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
      SlotSome mem s at_ c →
      c.state = .Established → c.recv.fin = false → TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      LiveRecords deviceMtu (runsLaw laws) c inc →
      OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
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
      c.send.una.val < ack.val → ack.val ≤ c.send.max.val →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
        let es : List (Entry Msg) := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
          x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
        (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) ∧
        ReceiveQueueOk inc.agreed inc.proto x ∧
        ((∀ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n →
            phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
            (peerFinSeq inc.agreed inc.proto).isNone = true ∧
            ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
              (receivedStream (entries inc.log)).length < uOff ∧
              (match rcvUpOffset inc.agreed inc.proto with
               | none => true
               | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
                   decide (v < uOff)) = true ∧
              n = uOff - (receivedStream (entries inc.log)).length) ∧
          (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
            (peerFinSeq inc.agreed inc.proto).isNone = true →
            ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
              (receivedStream (entries inc.log)).length < uOff →
              (match rcvUpOffset inc.agreed inc.proto with
               | none => true
               | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
                   decide (v < uOff)) = true →
              ∃ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
          ((TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = none → c'.reports.pending = c.reports.pending ∧
            rowPendingReports c' = rowPendingReports c) ∧
          (∀ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n → UrgentSet c.reports c'.reports n)) ∧ HasFourTuple c'.state
  /-- In-order `<FIN>` taken (`c'.recv.fin = true`, any URG) on `Established` with same-ACK (`ack = c.send.una`):
  `q = []`, `optUrg = urgentReport c c' sg` (any URG), `samp = none`, `optRtt = none`, `ReceiveQueueOk`,
  `CrossingAckCompatible`, all 4 urgent/report conjuncts, all 7 host fields,
  `c'.state = .CloseWait`, `c'.ack_owed = true`, `c'.owes = true`, `FinTailKeep c2 c'`,
  `StateSyncAt`, `RcvFinAt`, `needsAck = true`, `Fld.snd_sync`,
  and `Fld.cong_sync` (`peerFin_est_bare_same_ack_cong_sync`) are already discharged. -/
  est_bare_same_ack :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : TcpHostConfig} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
      TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      SlotSome mem s at_ c →
      c.state = .Established → c.recv.fin = false → TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      LiveRecords deviceMtu (runsLaw laws) c inc →
      OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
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
      seq.lift_seq c.send.una sg.ack = ok c.send.una →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
        let es : List (Entry Msg) := burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
          x m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
        (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) ∧
        ReceiveQueueOk inc.agreed inc.proto x ∧
        ((∀ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n →
            phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
            (peerFinSeq inc.agreed inc.proto).isNone = true ∧
            ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
              (receivedStream (entries inc.log)).length < uOff ∧
              (match rcvUpOffset inc.agreed inc.proto with
               | none => true
               | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
                   decide (v < uOff)) = true ∧
              n = uOff - (receivedStream (entries inc.log)).length) ∧
          (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
            (peerFinSeq inc.agreed inc.proto).isNone = true →
            ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
              (receivedStream (entries inc.log)).length < uOff →
              (match rcvUpOffset inc.agreed inc.proto with
               | none => true
               | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
                   decide (v < uOff)) = true →
              ∃ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
          ((TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = none → c'.reports.pending = c.reports.pending ∧
            rowPendingReports c' = rowPendingReports c) ∧
          (∀ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n → UrgentSet c.reports c'.reports n)) ∧ HasFourTuple c'.state
  /-- In-order `<FIN>` taken (`c'.recv.fin = true`, any URG) on `FinWait1` or `FinWait2` (or `Established` with old ACK
  `ack < c.send.una`): `q = []`, `optUrg = urgentReport c c' sg` (any URG), `ReceiveQueueOk`, `CrossingAckCompatible`,
  all 4 urgent/report conjuncts, all 7 host fields, `FinTaken`, `FinTailKeep c2 c'`, `c'.owes = true`,
  `FinInOrder`, `RcvFinAt`, `needsAck = true`, and `FinWait2 → TimeWait` (`TwEntered`, `TwExactAt`,
  `StateSyncAt`) are already discharged. -/
  bare_in_order_fw :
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
      SlotSome mem s at_ c →
      (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
      (c.state = .Established → ack.val < c.send.una.val) →
      c.recv.fin = false → TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      LiveRecords deviceMtu (runsLaw laws) c inc →
      OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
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
      (established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf (runsLaw laws) c sg.stamps ack tv))]) ||
        ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
        let es : List (Entry Msg) := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
          x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
        (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) ∧
        ReceiveQueueOk inc.agreed inc.proto x ∧
        ((∀ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n →
            phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
            (peerFinSeq inc.agreed inc.proto).isNone = true ∧
            ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
              (receivedStream (entries inc.log)).length < uOff ∧
              (match rcvUpOffset inc.agreed inc.proto with
               | none => true
               | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
                   decide (v < uOff)) = true ∧
              n = uOff - (receivedStream (entries inc.log)).length) ∧
          (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
            (peerFinSeq inc.agreed inc.proto).isNone = true →
            ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
              (receivedStream (entries inc.log)).length < uOff →
              (match rcvUpOffset inc.agreed inc.proto with
               | none => true
               | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
                   decide (v < uOff)) = true →
              ∃ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
          ((TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = none → c'.reports.pending = c.reports.pending ∧
            rowPendingReports c' = rowPendingReports c) ∧
          (∀ n, (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) = some n → UrgentSet c.reports c'.reports n)) ∧ HasFourTuple c'.state
/-- **`PeerFinGoPlusStep` from `PeerFinGoInputsResidual`**: the FIN-WAIT-1 row of a
simultaneous open whose SYN is not yet acknowledged reads its send shift from the row
reads (`RowReads.shift_off`). -/
theorem peerFinGoPlusStep_of_inputsResidual (res : PeerFinGoInputsResidual cookieKey deviceMtu)
    (untaken : (PeerFinUntakenStep cookieKey deviceMtu)) (keptJoin : (PeerFinKeptJoinStep cookieKey deviceMtu)) : (PeerFinGoPlusStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts harv hrep hdisc
    hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk
    howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes0, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hsamp := open_ts_sample (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have finish (ce : Bool) (hce : ce = true → arv.ce = true)
      (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
      (q : List UInt32) (samp : Option UInt32) (optRtt optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg))
      (hrtt : optRtt = rttOf (runsLaw laws) c sg.stamps ack tv) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
    let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest : List (CallsEv Msg) :=
      advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    ReceiveQueueOk inc.agreed inc.proto x →
    (∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) →
    CrossingAckCompatible inc.agreed inc.proto x →
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length) →
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) →
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      x m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt) →
    (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) →
    (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) →
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
      rs →
    c'.generation = c.generation → c'.ends = c.ends →
    c'.state ≠ .Closed → c'.state ≠ .Listen → c'.now = c.now →
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed →
    (optUrg = none → c'.reports.pending = c.reports.pending ∧
      rowPendingReports c' = rowPendingReports c) →
    (∀ n, optUrg = some n → UrgentSet c.reports c'.reports n) →
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
    intro x es rest inc' l' hrq hsamp hcompat hurg_ok hurg_new hreact hrs hloss hstep
      gen ends hnc' hnl' clk defbit adv hnone hsome hok hest
    have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now)
      hrel hR hRows hslot (open_data_state_ne hst).1 hcs_nm hmatch0
    have hft : HasFourTuple c.state := open_data_has_four_tuple hst
    have hmem : inc ∈ cs (slotRecordId at_ c) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hrecvx : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x :=
      TcpLayerTopDataGeneralGoTextRecv.recvOk_go (config.receive_bytes (slotRecordId at_ c)) key net env c.now.val bts arv
        hrecv rfl hdisc hv2 hrst hsyn hack ce hce hce_back
        (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) q samp (hact _ _ _) hrq hsamp
    have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      intro hla_true
      have h0 := (hmatch0.state_sync hft).2.2.1
      cases hstEq : c.state with
      | Established | FinWait1 | FinWait2 | CloseWait =>
        rw [hstEq] at h0; rw [hla_true] at h0; cases h0
      | _ => simp [IsOpenDataState, hstEq] at hst
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      show te ≤ c.now.val
      rw [hnow]; omega
    have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) tcpEndpointConfig
        inc.agreed (entries inc.log) x :=
      TcpLayerPacedLog.challenge_process env.invalid_ack_sync env.clock_far rfl _ _
    have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
      ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
    obtain ⟨hreads, -⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible config.receive_bytes key net
      (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hRows.handOffs_complete hcs_nm env hmatch0 hcompat hla
      hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
      (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
      (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
      hdispatch hreact hrs hstep
    obtain ⟨-, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
      env hst hr' hchecks hsyn' hack' hgo hrun hnc'
    have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
      (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
      (s_una ack hlift) hrtt
    exact ⟨ce && ecnOn c, q, samp, _, _, optUrg,
      TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv (taken := by rfl) (step := TcpEffect.arrive_open_general_with_timer hrun env.syn_una (hRows.slot_wf at_ c hslot).sack_board)
        (hloss := hloss) (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov)) (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
        (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl (.of_no_syn hsyn) hfresh hrs
        hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok hest⟩
  by_cases hcw : c.state = .CloseWait ∧ c.recv.fin = true
  · obtain ⟨hcw_st, hrfin⟩ := hcw
    obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest, hloss⟩ :=
      res.closeWait_dup hrel hR hRows hNB hDue hslot hcw_st hrfin hcs_nm hmatch0 hrec env offers hnow
        hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack
        hfin hchecks hingress hact hgo hrun hlift hlo hhi htv hclk howed hstart hlen hkey hturn
        hrepo hadvo hdm hda hcnt hother hat
    obtain ⟨_, _, _, _, _, _, hgen, hends, hncl', hnl', hnow', hdef', hadv', hrq, hcompat, -,
        hrep_none, -⟩ :=
      peerFin_closeWait_dup_step hRows hslot hmatch0 env offers hcw_st hrfin hseg hrst hsyn hack
        hfin hchecks hgo hrun (sampOf (runsLaw laws) c sg.stamps ack tv)
    have hft := open_data_has_four_tuple hst
    have hnss := (open_data_state_ne hst).2.2.2.2
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft hnss
    obtain ⟨hurg_ok, hurg_new, hurg_set⟩ :=
      peerFin_no_urg_clauses (c := c) (c' := c')
        (x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          (sampOf (runsLaw laws) c sg.stamps ack tv))
        (Or.inr (hpf.trans hrfin))
    exact finish (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      [] (sampOf (runsLaw laws) c sg.stamps ack tv) (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emitCwndRed rs rfl
      hrq (fun sample hs => hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] sample hs)
      hcompat
      hurg_ok hurg_new hreact hrs hloss hstep hgen hends hncl' hnl' hnow' hdef' hadv'
      hrep_none hurg_set hok hest
  · by_cases hbare : (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
        c.recv.fin = false ∧ TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg ∧
        rxVerd c arv.segment = .accept ∧ c'.recv.fin = true ∧
        (established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
            (sampOf (runsLaw laws) c sg.stamps ack tv))]) ||
          ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true
    · obtain ⟨hst3, hfresh, hnoKept, hverd, htaken, hready⟩ := hbare
      -- ESTABLISHED is past our SYN (`syn_una_iss_sync`), so its log is established after the receive
      have hreadyE : c.state = .Established → established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
            (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true := fun hest_st =>
        peerFin_est_after_of_una_ne hmatch0 env (by rw [hest_st]; trivial) hsyn
          (peerFin_una_ne_iss_of_not_finWait1 hRows hslot hst (by rw [hest_st]; intro h0; cases h0))
      have hcompat := peerFin_crossingAckCompatible
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))
        hRows hslot hst hmatch0 env offers
        (fun hfw1 hu =>
          TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.records.2.1 hfw1 hu)
      by_cases hest_adv : c.state = .Established ∧ c.send.una.val < ack.val
      · obtain ⟨hest_st, hadv_ack⟩ := hest_adv
        obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest, hloss, hrq,
            ⟨hurg_ok, hurg_new, hrep_none, hurg_set⟩, hfour'⟩ :=
          res.est_bare_adv hrel hR hRows hNB hDue hslot hest_st hfresh hnoKept hcs_nm hmatch0 hrec
            env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd
            hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun hlift hadv_ack hhi
            htv (hreadyE hest_st) hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
        obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
          peerFin_go_host_fields_of_procRowOk env hst hr' hchecks hsyn' hack' hgo hrun
            hok hfour'
        exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) [] (sampOf (runsLaw laws) c sg.stamps ack tv)
          (rttOf (runsLaw laws) c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs rfl
          hrq (fun sample hs => hsamp bts (arv.ce && ecnOn c) [] sample hs) hcompat
          hurg_ok hurg_new hreact hrs hloss hstep hgen hends hncl' hnl' hnow' hdef' hadv'
          hrep_none hurg_set hok hest
      · by_cases hest_same : c.state = .Established ∧ ack = c.send.una
        · obtain ⟨hest_st, hsame_ack⟩ := hest_same
          have hreadyE0 := hreadyE hest_st
          subst hsame_ack
          have hsamp_none : sampOf (runsLaw laws) c sg.stamps c.send.una tv = none := by simp [sampOf]
          have hrtt_none : rttOf (runsLaw laws) c sg.stamps c.send.una tv = none := by simp [rttOf]
          rw [hsamp_none] at hreadyE0 hcompat
          obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest, hloss, hrq,
            ⟨hurg_ok, hurg_new, hrep_none, hurg_set⟩, hfour'⟩ :=
            res.est_bare_same_ack hrel hR hRows hNB hDue hslot hest_st hfresh hnoKept hcs_nm
              hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc
              hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun hlift
              hreadyE0 hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
          obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
            peerFin_go_host_fields_of_procRowOk env hst hr' hchecks hsyn' hack' hgo hrun
              hok hfour'
          exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) [] none none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong
            emitCwndRed rs hrtt_none.symm hrq
            (fun sample hs => by cases hs) hcompat hurg_ok hurg_new hreact hrs hloss hstep
            hgen hends hncl' hnl' hnow' hdef' hadv' hrep_none hurg_set hok hest
        · have hold_est : c.state = .Established → ack.val < c.send.una.val := by
            intro hest_st
            have hna : ¬ c.send.una.val < ack.val := fun hlt => hest_adv ⟨hest_st, hlt⟩
            have hne : ack.val ≠ c.send.una.val :=
              fun heq => hest_same ⟨hest_st, UScalar.eq_of_val_eq heq⟩
            omega
          obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest, hloss, hrq,
            ⟨hurg_ok, hurg_new, hrep_none, hurg_set⟩, hfour'⟩ :=
            res.bare_in_order_fw hrel hR hRows hNB hDue hslot hst3 hold_est hfresh hnoKept
              hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
              hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun
              hlift hlo hhi htv hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt
              hother hat
          obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
            peerFin_go_host_fields_of_procRowOk env hst hr' hchecks hsyn' hack' hgo hrun
              hok hfour'
          exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) [] (sampOf (runsLaw laws) c sg.stamps ack tv)
            (rttOf (runsLaw laws) c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs rfl
            hrq (fun sample hs => hsamp bts (arv.ce && ecnOn c) [] sample hs) hcompat
            hurg_ok hurg_new hreact hrs hloss hstep hgen hends hncl' hnl' hnow' hdef' hadv'
            hrep_none hurg_set hok hest
    · -- A FIN the run leaves untaken (cases (B), (C), the zero-window FIN): the `other_go` slices.
      by_cases hunt : PeerFinUntakenCase c c' sg arv
      · exact untaken hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec
          hsg hbts harv hrep hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hchecks
          hingress hact hgo hrun hcw hunt hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt
          hother hat
      by_cases hkj : PeerFinKeptJoinCase laws c c2 sg arv
      · exact keptJoin hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec
          hsg hbts harv hrep hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hchecks
          hingress hact hgo hrun hcw hkj hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt
          hother hat
      -- No other case (`other_fin_empty`): the row keeps a FIN, the run takes one, and outside
      -- the direct take and the kept join no geometry is left.
      exact (TcpLayerTopCloseArrivePeerFinOtherUnkept.other_fin_empty hRows hslot hst hmatch0 hrec
        env hseg hv1 hv2 hrst hsyn hack hfin hact hbytes0 hgo hrun hcw hbare hunt hkj).elim

#print axioms peerFin_no_urg_clauses
#print axioms peerFinGoPlusStep_of_inputsResidual
end TcpLayerTopCloseArrivePeerFinInputs
