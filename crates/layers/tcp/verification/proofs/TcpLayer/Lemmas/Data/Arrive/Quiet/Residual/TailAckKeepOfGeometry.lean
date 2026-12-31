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
import TcpLayer.Inv.TopInv.RowCongestionHistory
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
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvCubicCwBound
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.RecordBounds
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample w_rtt_native_of)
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
  (RowRecords LiveRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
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
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The receive tail of either `TailGeometry` keeps the congestion state and
the send side the ACK check left, and the row ESTABLISHED
(`go_slice_ack_view_with_retransmit`, `est_tail_alive_fields`): the tail
facts the advancing-ACK reaction lemmas below read. -/
theorem tail_ack_keep_of_geometry
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.congestion = c2.congestion ∧ c'.send = c2.send ∧ HasFourTuple c'.state := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  exact ⟨view.2.2.2.2.1, view.2.1, by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple⟩

/-- **SND.UNA after an advancing ACK's receive is the lifted ACK**, on any open-data, CLOSING or
LAST-ACK row past our SYN, for the decision `x` of any CE mark and queue: the spec's send state
after `.received x` has SND.UNA at `ack` (`TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync_open` on
the processed row, whose SND.UNA is the ACK check's). -/
theorem adv_post_una_any
    {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val) :
    ∀ ceHon q, (sndState inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))])).una =
        UInt32.ofNat ack.val := by
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR env.state
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrngInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out ho0 (by intro h; cases h)
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrngInside).una_after
  have hc'una : c'.send.una = ack := by rw [htailSend, una2]; simp [hadv]
  intro ceHon q
  let xq := openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)
  have hsndq := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync_open (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := xq) (bufLaw laws) (runsLaw laws) env hmatch0 hiu hshift hseg hsyn hack
    rfl rfl hgo htailSend
  have h1 := hsndq.2.1
  rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc xq m [],
    show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
  exact h1

#print axioms adv_post_una_any

/-- **The facts every advancing ACK's `AdvReactionOk` reads**, on any open-data, CLOSING or
LAST-ACK row past our SYN (`OpenEnv`), for the decision `x` of any CE mark and queue: the log is
past establishment, the ACK at most SND.MAX (`open_go_ack_lift`), SND.UNA after the receive at
the ACK (`adv_post_una_any`), so the receive acknowledges new data; the RTT witness
(`open_rtt_witness`), the SMSS cap for every urgent report (`open_go_records_bundle`) and `honce`
(`adv_honce_any`). -/
theorem adv_base_any {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} (ceHon : Bool) (q : List UInt32)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv) :
    let x := openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)
    established inc.agreed inc.proto = true ∧ ack.val ≤ c.send.max.val ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
    acksNew inc.agreed inc.proto x = true ∧
    (∀ r, rttOf (runsLaw laws) c sg.stamps ack tv = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r) ∧
    (∀ optUrg, c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net
      inc.agreed (entries inc.log ++ Entry.received x m ::
        headEs x.t (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg)) ∧
    (∀ i s0 n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      (inc.own.any Ev.isRebuilt = false ∨ s0.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf (runsLaw laws) c sg.stamps ack tv = some r) := by
  intro x
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hunaq := adv_post_una_any (bts := bts) (m := m) (tv := tv) hR hcs_nm hmatch0 env hseg hsyn
    hack hgo htailSend hiu hlift hadv ceHon q
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hrtt := TcpLayerTopDataGeneralGoRttInputs.open_rtt_witness (tv := tv) hmatch0
    hrec.retry env hseg hack hgo hlift
  have hst3 : IsOpenDataState c.state ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h0)
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot hst3 hcs_nm hmatch0 hrec hnet hsyn
  exact ⟨hestL, hack_le, hunaq, hnew, fun r hr => hrtt bts ceHon q r hr,
    fun optUrg => hrb.smss_cap hestL hrr ceHon (sampOf (runsLaw laws) c sg.stamps ack tv)
      (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg q,
    adv_honce_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hdst hsrc hgo hlift
      hadv htv hunaq⟩

#print axioms adv_base_any

/-- **The CUBIC window bound of an advancing ACK outside fast recovery, with no SACK entry and no
ECN-Echo cut, on any open-data, CLOSING or LAST-ACK row past our SYN** (`hcw_bound` of
`adv_cubic_reaction_ok_core`): in slow start
(`cwnd ≤ ssthresh`) at most one SMSS of growth (`adv_cc_ack_of_no_eceCut`: Reno's `OpenAck`,
CUBIC's `CubicShape` slow-start bound, `TcpLayerCubic.cubic_new_ack_slow_start_le`); in
congestion avoidance the ACK check's CUBIC call against the row's CUBIC state
(`RowMatchesInc.cubic_sync`) bounds the new window
(`est_adv_cubic_cw_bound`). The receive tail keeps the ACK
check's congestion state (`htailCong`); the receive of `x` moves SND.UNA to the ACK (`hunaq`). -/
theorem adv_cubic_cw_bound_any {nm : Nat} {x : Rx} {optRtt optUrg : Option Nat}
    {l : List (CallsEv Msg)} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hunaq : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hcub : c.settings.algorithm = .Cubic) :
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt optUrg)).1) := by
  intro hgrow
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  by_cases hle : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
  · have hss : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val := by
      rcases (TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_cc_ack_of_no_eceCut env hgo hnsr hntw htailCong
        hlift hadv hnf hno_ent hncut).1 with hopen | ⟨-, hshape⟩
      · exact hopen.2.2.2.1
      · exact hshape.2.2 hle
    exact ⟨Or.inl hss, fun hgt => absurd hle (by omega)⟩
  · have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hestL : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have hack_le : ack.val ≤ c.send.max.val := by
      obtain ⟨ack', hlift', _, hle'⟩ := TcpLayerTopDataArriveQuietInputs.open_go_ack_lift env hgo
      rw [hlift] at hlift'
      obtain rfl := TcpLayerArrive.ok_inj hlift'
      exact hle'
    have hnew : acksNew inc.agreed inc.proto x = true := by
      unfold acksNew
      rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
      simp only [TcpProtoSpec.Before.lt32,
        TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
          (by have := env.flight_le; omega),
        Bool.and_eq_true, decide_eq_true_eq]
      have := env.flight_le
      constructor <;> omega
    have hAeq : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
        (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
      rw [hunaq, env.snd_una]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega)
    exact est_adv_cubic_cw_bound (x := x) (m := m)
      (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
      hmatch0 hmatch0.cubic_sync env hgo hft hnsr hntw htailCong hlift hadv hcub hnf hno_ent hncut
      hestL hnew hAeq hgrow

#print axioms adv_cubic_cw_bound_any

/-- **`AdvReactionOk` of an advancing ACK outside fast recovery, with no SACK entry and no
ECN-Echo cut, on any open-data, CLOSING or LAST-ACK row past our SYN**, for the decision of any CE
mark and queue and every urgent report: the congestion record the ACK check leaves, no window
cut. Reno: `adv_cc_ack_of_no_eceCut` (any state but SYN-RECEIVED and TIME-WAIT) with
`adv_reaction_ok_open_all`; CUBIC: `adv_cubic_reaction_ok_core` with `adv_cubic_cw_bound_any`.
The facts every advancing ACK reads are `adv_base_any`'s; the receive tail keeps the ACK check's
send and congestion state (`htailSend`, `htailCong`). -/
theorem adv_open_reaction_ok_any {ceHon : Bool} {q : List UInt32} (optUrg : Option Nat)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)) m
      (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩) false (inc.own.any Ev.isRebuilt) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, -, hunaq, hnew, hrtt, hcap, honce⟩ :=
    adv_base_any (net := net) (m := m) ceHon q hrel hR hRows
      hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailSend hiu
      hlift hadv htv
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  have hcc := TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_cc_ack_of_no_eceCut env hgo hnsr hntw
    htailCong hlift hadv hnf hno_ent hncut
  cases halg : c.settings.algorithm with
  | Reno =>
    have hopen := hcc.2 halg
    have hcub : cubicOn (entries inc.log) = false := by
      rw [hmatch0.settings_sync.2.1, halg]
    exact TcpLayerTopDataGeneralGoReactInputs.adv_reaction_ok_open_all
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net
      (xOf := fun _ => openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))
      hmatch0 hft hestL hnf (fun _ => hnew) hcub hopen (fun _ optUrg => hcap optUrg) hss0.2.1
      hss0.2.2.1 env.una_le_max hspan
      (fun _ _ => TcpLayerTopDataGeneralGoReactInputs.adv_reaction_rest_open hmatch0 hft hestL hntw
        hcub hopen hss0.2.1 hss0.2.2.1 env.una_le_max hspan hrtt honce)
      q optUrg
  | Cubic =>
    exact adv_cubic_reaction_ok_core hmatch0 env hft hiu hestL
      halg hnf hcc.1 hnew (hcap optUrg) hrtt
      (adv_cubic_cw_bound_any hmatch0 env hgo htailCong hiu hlift hadv hnf hno_ent hncut hunaq halg)
      honce

#print axioms adv_open_reaction_ok_any

/-- **`AdvReactionOk` of an advancing ACK in fast recovery that takes no SACK entry, on any
open-data, CLOSING or LAST-ACK row past our SYN**, for the decision of any CE mark and queue: the
record of `adv_fast_congestion` (a partial ACK, RFC 6582 section 3.2 step 4, or a full ACK that
deflates the window, step 3), from `adv_reaction_ok_fast`. The facts every advancing ACK reads
are `adv_base_any`'s; the receive tail keeps the ACK check's send and congestion state. -/
theorem adv_fast_reaction_ok_any {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hf : c.congestion.recovery = .Fast)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)) m
      (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩) false (inc.own.any Ev.isRebuilt) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, hack_le, hunaq, hnew, hrtt, hcap, honce⟩ :=
    adv_base_any (net := net) (m := m) ceHon q hrel hR hRows
      hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailSend hiu
      hlift hadv htv
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hfinPos := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
  have hsaved : c.send_cold.loss_flight.val ≤ 1073741821 :=
    TcpLayerTopTimersTickRtoOk.saved_flight_from_log hmatch0
      ((hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem) hft hestL hf
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have := env.max_lim
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
    intro hF2
    by_contra hgt
    exact hno_ent ⟨hF2, fun h0 => hgt h0.2⟩
  obtain ⟨part, full, -⟩ := TcpLayerTopDataGeneralGoAdvCongCc.adv_fast_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
    hnsr hntw hiu hgo hlift hadv hack_le hf env.cold hsum hquiet
  -- `recover` is below SND.MAX, so a partial ACK is too
  have hrecmax : c.congestion.recover.val + 1 ≤ c.send.max.val := by
    obtain ⟨-, -, -, -, -, o6, o7, o8, -⟩ := hmatch0.cong_sync hft hestL
    have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
      rcases o6.mp hf with h0 | h0
      · exact o7 h0
      · exact h0
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
    exact (o8 ep hep).2.2.2.1
  have hmaxFar : c.send.max.val ≤ seq.FAR.val := by
    have := env.max_lim
    have hF : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    omega
  have hms : c'.congestion.mss = c.congestion.mss := by
    rw [htailCong]
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · exact (part hp).2.2.1
    · exact (full (by omega)).2.2.1
  have hssle : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
    rw [htailCong]
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · exact (part hp).2.2.2.2.2.1
    · exact (full (by omega)).2.2.2.2.2.2.1
  have hfull : c.congestion.recover.val < ack.val → c'.congestion.cwnd = c'.congestion.ssthresh := by
    intro hgt
    rw [htailCong]
    exact (full hgt).2.2.2.2.2.1
  have hpart : ack.val ≤ c.congestion.recover.val →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.repair = .Partial →
        c'.congestion.cwnd.val ≤ c.congestion.cwnd.val - (ack.val - c.send.una.val) +
          (if c.congestion.mss.val ≤ ack.val - c.send.una.val then c.congestion.mss.val else 0)) := by
    intro hp
    have pa := part hp
    have hcount : min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c =
        ack.val - c.send.una.val :=
      TcpLayerTopDataGeneralGoAckBuf.ackedText_eq_before_max hiu hadv (by omega) hmaxFar
        (hRows.send_max_le_buf at_ c hslot hft) hfinPos
    rw [hcount] at pa
    rw [htailCong]
    exact ⟨pa.2.2.2.2.2.2.2.2.1, pa.2.2.2.2.2.2.2.2.2.1⟩
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_reaction_ok_fast
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net hmatch0 hft hnss hntw hestL hf hnew
    (hcap optUrg) hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega) hunaq hadv
    hack_le hms hssle hfull hpart hrtt honce

#print axioms adv_fast_reaction_ok_any

/-- `same_ack_no_eceCut_not_fast_quietReaction_nil` for any receive tail that keeps the send
state, the congestion state, the agreement and the retransmission timer of the row `c2` the
ACK check left and takes the tail's ECN steps. -/
theorem same_ack_no_eceCut_not_fast_quietReaction_nil_tail {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (t : Nat)
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed) (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hncut : ¬ eceCut c sg)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    quietReaction c c' t (decide (eceCut c sg)) = [] := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, hlift, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨hcw2, hss2⟩ := same_ack_no_eceCut_not_fast_cong_eq lwE env.sacked hlim env.cong
    (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo hlift unadvanced hncut (fun ack _ => hquiet (same.mpr ack)) hkept hnf
  have hc'cong : c'.congestion = c2.congestion := vcong
  obtain ⟨-, -, -, -, -, -, -, r4, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row_tail (x := x) lwB lwE env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2
  have hru : c'.ecn.reduced_until = c.ecn.reduced_until :=
    (r4 hncut (fun first => hquiet first.1 first.2) hkept).2
  have hu : c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.ssthresh = c.congestion.ssthresh ∧
      c'.ecn.reduced_until = c.ecn.reduced_until := by
    rw [hc'cong]; exact ⟨hcw2, hss2, hru⟩
  unfold quietReaction
  exact ite_eq_left_of_eq_true _ _ (eq_true hu)

/-- `est_same_ack_quiet_step_and_latch_of_no_eceCut` for any receive tail that keeps the send
state, the congestion state, the agreement and the retransmission timer of the row `c2` the
ACK check left and takes the tail's ECN steps. -/
theorem est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hncut : ¬ eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
  by_cases hfast : c.congestion.recovery = .Fast
  · refine ⟨fun q optUrg => ?_, fun _ _ _ => hfast⟩
    by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧
        c'.ecn.reduced_until = c.ecn.reduced_until
    · have hnil : quietReaction c c' c.now.val (decide (eceCut c sg)) = [] := by
        unfold quietReaction
        exact ite_eq_left_of_eq_true _ _ (eq_true hu)
      rw [hnil]
      exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
    · have hrs_eq : quietReaction c c' c.now.val (decide (eceCut c sg)) =
          Entry.congestion c.now.val
            ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd false c.now.val := by
        unfold quietReaction
        rw [ite_eq_right_of_eq_false _ _ (eq_false hu), decide_eq_false hncut]
      rw [hrs_eq]
      have hc'cong : c'.congestion = c2.congestion := vcong
      rw [hc'cong]
      have hiu : c.send.iss.val < c.send.una.val :=
        takesText_iss_lt_una_of_fast hRows hslot env hrec hest hfast
      have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hmem : inc ∈ cs (slotRecordId at_ c) := by
        rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
        have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
          intro ev hev te hte
          have h1 := hrel.clock_inv.host_time_le ev hev te hte
          have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
            rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
          rw [hnow]; omega
        exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
      have hrb := open_go_records_bundle (now := c.now) (bts := tcpOcts bytes.val) (arv := arv)
        (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0
        hrec hnet hsyn
      have hsmssCap : c.congestion.mss.val ≤
          smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
            (entries inc.log ++
              [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
                (ce && ecnOn c) q none) m]) := by
        simpa [headEs, optEntry] using hrb.smss_cap hestL hrr (ce && ecnOn c) none none none q
      exact TcpLayerTopDataGeneralGoReactCong.same_ack_record_step (config.receive_bytes (slotRecordId at_ c)) key net
        (bufLaw laws) (runsLaw laws) env hmatch0 hiu hgo hseg rfl hack hsyn
        hnoadv (fun h hf ⟨a, b, g⟩ =>
          hquietc h hiu ⟨a, b, g, TcpLayerTopDataGeneralGoReact.fin_bne_false hseg hf⟩) hrecKept htime
        (fun _ _ _ hinRec hnoEp => by
          exfalso
          rcases (hmatch0.cong_sync hft hestL).2.2.2.2.2.1.mp hfast with h1 | h2
          · rw [hinRec] at h1; cases h1
          · rw [hnoEp] at h2; cases h2)
        (fun h0 => by cases h0)
        hsmssCap
  · have hnil : quietReaction c c' c.now.val (decide (eceCut c sg)) = [] :=
      same_ack_no_eceCut_not_fast_quietReaction_nil_tail (x := x) (bufLaw laws) (runsLaw laws)
        c.now.val env hseg hgo hest hkf1 hnoadv vsend vcong tagr tecn sameTimer est2 hncut
        (fun ack h => hquietc ack h.2.2.2.1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) hrecKept hfast
    refine ⟨fun q optUrg => ?_, fun _ hne => (hne hnil).elim⟩
    show ReactionStep deviceMtu _ _ _ _ _ _ (quietReaction c c' c.now.val (decide (eceCut c sg)))
    rw [hnil]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _

end DischargedSubObligations
end TcpLayerTopDataArriveQuietResidual
