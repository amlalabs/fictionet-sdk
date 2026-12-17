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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.GoStepAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Fields
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.PacedSlice

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction adv_ece_no_eceCut_congestion)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row
  ece_bit)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataArriveQuiet (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow
  effNow_route_eq una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section DischargedSubObligations

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`ProcOut` of an ESTABLISHED advancing ACK**, for any reactions of the receive: the burst
after the arrival carries `optCong` and `cwndReduced` when `emit`, then the further reactions
`rs` (`goStep_adv`). The fields that read those reactions (`cong_sync`, `ecn_sync`,
`cubic_sync`) are premises (`hfields`), given SND.UNA and the established log after the receive
and the processed `rto_sync`; `est_adv_procOut_no_cut` (no SACK entry, no ECN-Echo cut), the cut
(`TcpLayerTopDataArriveOtherGoEceCut`) and the SACK entry (`TcpLayerTopDataArriveOtherGoEntry`)
supply them. -/
theorem est_adv_procOut_gen {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (optCong : Option CongestionVars) (emit : Bool) (rs : List (Entry Msg))
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg optCong emit (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) (hrs_rtt : ∀ e ∈ rs, e.isRtt = false)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
            (sampOf c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit)
        rs)
    -- the fields whose proof depends on the reactions: `cong_sync`, `ecn_sync` and `cubic_sync`,
    -- given SND.UNA and the established log after the receive and the processed `rto_sync`
    (hfields : ∀ q (optUrg : Option Nat),
      (sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv))])).una = UInt32.ofNat ack.val →
      established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv))]) = true →
      Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))) →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))) ∧
      Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))) ∧
      Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))))
    -- `StreamClosed` after the receive and its reactions (the arrival's own closures and the
    -- records' `cwndCong`), which reads the reactions
    (hsc_of : ∀ q (optUrg : Option Nat),
      StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
        (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs)))
    -- at SND.UNA = ISS (`IssAdv`), what the ACK of our SYN reads off the log it establishes:
    -- the RFC 3168 hold and the Karn coverage of the run, and per receive the processed row's
    -- `IssAdvRow`, SND.UNA after the receive and `alive_sync`
    (hissGen : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
      (ack = c.send.max → c.ecn.timer_hold = true →
        c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c.now.val ∧
          min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val) ∧
      (c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
        c.karn.seq.val ≤ ack.val) ∧
      ∀ q (optUrg : Option Nat),
        TcpLayerTopDataGeneralGoAdvRow.IssAdvRow deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
          (slotRecordId at_ c') c c' inc
          (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs)))
          (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) ∧
        (sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))])).una = UInt32.ofNat ack.val ∧
        Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
          (slotRecordId at_ c') c'
          (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs)))) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg optCong emit ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emit rs
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu_of : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg → c.send.iss.val < c.send.una.val := by
    intro hia
    have hkiss := hest.textIss_of hia
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    exact (hkiss.not_una_iss (fun he => by rcases hne heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0) heq).elim
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by rcases hest.1 with he | he <;> simp [IsOpenDataState, he])) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  have hhold : ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissGen hia).1
    exact est_adv_rto_hold hRows hNB hslot hmatch0 env hseg hrst hsyn hack hgo hrun
      hest hrfin hgeometry hfin hverd hbytes (hiu_of hia) hlift hadv ⟨hlo, hhi⟩
  have hkarn : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissGen hia).2.1
    exact est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes (hiu_of hia) hlift hadv hhi
  obtain ⟨c5, c6, _, _, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt optCong emit hreact rs hrs hstep hhold
      hkarn (w_rtt_native_of hadv htv) hrs_rtt hrb.w_rtt_contained hclk hnow' hrec.2.1.shift_off hloss
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg optCong emit ++ rs
  have hfinish := fun hf => hfinish0 hf (fun hia => ((hissGen hia).2.2 q optUrg).1)
  have hreact_es : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt optUrg optCong emit
      (fun e he => (hrs e he).1)
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv view
  have observed_of := fun (hia : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg) => show TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid by
    rw [t_rtt]; exact (observation (hiu_of hia)).2
  have ackTail := view
  simp only [ackView, Prod.mk.injEq] at view
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have hi := hi0 (TcpEffect.AckInside.of_una_le hadv.le hhi)
  have iss2 : c2.send.iss = c.send.iss := hi.iss_kept
  have una2 : c2.send.una = ack := by
    rw [hi.una_after]; simp [hadv]
  have max2 : c2.send.max = c.send.max := hi.max_kept
  have hc'una : c'.send.una = ack := by rw [view.2.1]; exact una2
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; have := env.iss_le_una; omega
  obtain ⟨huna', hestAfter⟩ :
      (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
      established inc.agreed (inc.proto ++ [.received x]) = true := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact ⟨((hissGen hia).2.2 q optUrg).2.1, ((hissGen hia).2.2 q optUrg).1.est_after⟩
    have hiu := hiu_of hia
    have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest.takesText)
      (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
    have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
      (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hiu hshift hseg hsyn hack
      rfl rfl hgo view.2.1 hft' hc'im
    refine ⟨?_, ?_⟩
    · have h1 := hsnd1.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
      exact h1
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una,
        view.2.1, iss2] at h1
      exact h1.trans (decide_eq_true (hiu.trans hadv))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
      hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let suffix : List (Entry Msg) := optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
    (optEntry optCong (Entry.congestion x.t) ++ (optCwnd emit x.t ++ rs))
  have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix = es := by
    simp [es, suffix, burstEs, List.append_assoc]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    rw [← hsp]
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append] at he
    rcases he with he | he | he | he
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · cases hu : optCong with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · cases emit with
      | false => simp [optCwnd] at he
      | true =>
        simp only [optCwnd, ↓reduceIte, List.mem_singleton] at he
        rw [he]; rfl
    · exact hrs_rtt e he
  let L' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emit rs
  have hrto_est : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact ((hissGen hia).2.2 q optUrg).1.rto
    have hiu := hiu_of hia
    have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hestL : established inc.agreed inc.proto = true := by
      unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have h := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
      (l' := L') (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
      hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt (observed_of hia) htv
      (w_rtt_native_of hadv htv tv htv) (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
    rw [hsp] at h
    exact h.1
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := L')
      (nm' := slotRecordId at_ c') (x := x) (m := m) (es := es)
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hreact_es
  obtain ⟨hcong, hecn, hcubic⟩ := hfields q optUrg huna' hestAfter hrto_est
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := L') (nm' := slotRecordId at_ c') (x := x) (m := m) (es := es)
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hun_nx
      (hrec.2.1.synack_head hft (by intro h0; rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := L') (x := x) (m := m) (es := es)
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds deviceMtu (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _ he
    have hestP : established inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) :=
    hkept _ _ _
  have hefin' : Fld.early_fin_below_edge.holds deviceMtu (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) :=
    hefin _ _ _
  have hres := hfinish (fun f =>
    adv_open_fields (hsc := by
        show StreamClosed deviceMtu (network inc.pair) inc.agreed (entries (procInc inc _).log)
        rw [procInc_entries]
        exact hsc_of q optUrg)
      (haor := (TcpLayerGoPaced.paced_slice (bufLaw laws) (runsLaw laws) env hmatch0
        hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText
        hest.kept hrfin hgeometry hfin hverd hbytes (x := x) rfl rfl rfl rfl rfl m
        hreact_es).ack_owed_read _ _ hmatch0.ack_owed_read) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        have h5 := env.iss_le_una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept'
      (by
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest.takesText hgo).takesText hest.takesText with e | e | e <;>
          simp [Fld.holds, hst', e]) hcubic hefin'
      (TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack env hmatch0 hft hgo ackTail
        (by rw [procInc_entries])).2 f)
  exact hres

#print axioms est_adv_procOut_gen

end DischargedSubObligations
end TcpLayerTopDataArriveQuietResidual
