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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.IssOffers
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.DataArriveOfDueAndGo
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.DataQuietGoInputsOfInputsResidual
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnSyncSliceNocut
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
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut open_fields quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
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
open TcpLayerTopDataArriveQuiet
  (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow effNow_route_eq
   una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8
   arrive_open_with_open_data_reduce_and_total dataQuietEst_live dataQuietOther_live
   dataArrive_of_due_and_go)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietInputs

variable {cookieKey : Option TcpCookieKey}

section OpenGoUniversal

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 2: Universal open-data `.Go` readbacks & RTT/TS/`RowRecords` bundles -/

/-- Bundled RTTM timestamp witness (`samp`), RFC 6298 / RFC 7323 RTT reaction witness
(`optRtt`), and `w_rtt_native` for any open-data `.Go` arrival. -/
structure OpenGoRttBundle (config : memory.Config) (key : Std.Array U8 32#usize)
    (c : conn.Conn Bf Rn) (inc : Inc Msg) (net : Network) (bts : Bytes)
    (arv : Arrival) (sg : arrive.Seg) (ack : U64) : Prop where
  exists_samples : ∃ (samp : Option UInt32) (optRtt : Option Nat),
    (∀ (ceHon : Bool) (q : List UInt32) sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process ceHon q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
    (∀ (ceHon : Bool) (q : List UInt32) r, optRtt = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process ceHon q samp) r) ∧
    (c.send.una.val < ack.val →
      ∀ tv' : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv' →
        optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv').map
          fun sample => sample.acknowledged_at.val - sample.sent_at.val) ∧
    (¬ c.send.una.val < ack.val → samp = none ∧ optRtt = none)

/-- Unconditional discharge of `OpenGoRttBundle` for all four `IsOpenDataState` states. -/
theorem open_go_rtt_bundle {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {net : Network} {bts : Bytes}
    {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) :
    OpenGoRttBundle (mem := mem) config key c inc net bts arv sg ack := by
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hsamp, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  refine ⟨⟨sampOf c sg.stamps ack tv, rttOf c sg.stamps ack tv,
    fun ceHon q sample hs => hsamp bts ceHon q sample hs,
    fun ceHon q r hr => hrtt bts ceHon q r hr,
    fun hadv => w_rtt_native_of hadv htv,
    fun hnadv => by simp [sampOf, rttOf, hnadv]⟩⟩

end OpenGoUniversal

section EstablishedProcOut

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 4: Discharged `Established` reaction & `ProcOut` producers -/

/-- **`AdvReactionOk` for Reno advancing ACKs outside fast recovery** (`algorithm = .Reno`,
`ecn = .Off`, `prev_loss_end = 0`, `c.congestion.recovery ≠ .Fast`,
`c2.congestion.recovery ≠ .Fast`): discharged from `RowRecords` (`RowPathCong`) and
`open_go_rtt_bundle`, leaving only `honce` (`RttSamplingPossible`). -/
theorem est_adv_reno_reaction_ok [noCookie : NoCookieKey cookieKey] {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hquiet : c2.congestion.recovery ≠ .Fast)
    (honce : ∀ (q : List UInt32) i s0 n,
      let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      (inc.own.any Ev.isRebuilt = false ∨ s0.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received xq])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received xq m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false (inc.own.any Ev.isRebuilt) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, r, cg, hcg, hc2cong, -, -⟩ := adv_open_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runsLaw laws) env.sacked hlim env.cong.1 hest hiu hgo hlift hadv hack_le hreno hnf hecn hprev
    hquiet
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc'cong : c'.congestion = c2.congestion := view.2.2.2.2.1
  have hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val := by
    rw [hc'cong, hc2cong]; exact TcpLayerTopDataGeneralGoAdvCong.open_ack_hyAcked_step hcg
  have hcub : cubicOn (entries inc.log) = false := by
    rw [hmatch0.settings_sync.2.1, hreno]
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState (Or.inl hest))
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
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env (Or.inl hest) hgo).takesText (Or.inl hest)).hasFourTuple
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrngInside).iss_kept
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrngInside).una_after
  have max2 : c2.send.max = c.send.max := (hi0 hrngInside).max_kept
  have hc'una : c'.send.una = ack := by
    rw [view.2.1, una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hnew : ∀ q, acksNew inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) = true := by
    intro q
    let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
    have hsndq := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
      (m := m) (x := xq) (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) hiu hshift hseg hsyn hack
      rfl rfl hgo view.2.1 hft' hc'im
    have hunaq : (sndState inc.agreed (inc.proto ++ [.received xq])).una = UInt32.ofNat ack.val := by
      have h1 := hsndq.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc xq m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
      exact h1
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  obtain ⟨_, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec hnet hsyn
  exact adv_reaction_ok_open_all (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL
    hnf hnew hcub hopen
    (fun q optUrg => hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv)
      (rttOf c sg.stamps ack tv) optUrg q)
    hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega)
    (fun q optUrg => adv_reaction_rest_open hmatch0 hft hestL
      (by rw [hest]; intro h0; cases h0) hcub hopen hss0.2.1 hss0.2.2.1 env.una_le_max
      (by have := env.flight_le; omega)
      (fun r hr => hrtt bts (ce && ecnOn c) q r hr) (honce q))

/-- **Discharged `ProcOut` + `ContainsEstimate` producer on the `Established` pre-FIN
`.accept` advancing-ACK slice** (both outside and inside fast recovery when `¬ advEntered`,
without `eceCut`): wires `goStep_adv` with `open_go_rtt_bundle`, `open_go_records_bundle`,
`est_adv_rto_hold`, `est_adv_karn_covered`, `advancing_ack_rto_sync`,
`est_adv_cong_sync_any`, `adv_kept_fin_backed`, `adv_tail_fields`, `est_proc_alive_sync`,
`adv_owed_sync`, and `adv_ecn_sync_slice_nocut`, leaving only `hreact` (`AdvReactionOk`)
and `hclock` (clock RTO margins). -/
theorem est_adv_procOut [noCookie : NoCookieKey cookieKey] {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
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
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- Remaining slice sub-obligations:
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false (inc.own.any Ev.isRebuilt))
    (_hclock : c.now.val + c.rtt.rto.val < seq.FAR.val ∧
      c.now.val + c'.rtt.rto.val < seq.FAR.val) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let cv : CongestionVars :=
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg (some cv) false
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false []
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key cookieKey s' cs l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hnfr := no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened
  have hhold := est_adv_rto_hold hRows hNB hslot hmatch0 env hseg hrst hsyn hack hgo hrun
    (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hiu hlift hadv ⟨hlo, hhi⟩
  have hkarn := est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hiu hlift hadv hhi
  obtain ⟨c5, c6, h6, hk, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) hlift hadv (fun h _ => hce_back h) hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) false hreact []
      (hnfr [] c.now.val).1 (fun _ _ => (hnfr _ 0).2.2) hhold hkarn (w_rtt_native_of hadv htv)
      (hnfr [] 0).2.1 hrb.w_rtt_contained hclk hnow' hrec.2.1.shift_off (fun _ _ h => nomatch h)
  rw [TcpLayerTopDataGeneralGo.text_keeps_no_fin (bufLaw laws) (runsLaw laws) hmatch0 hk (Or.inl hest)
    hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hsyn hfin0 hrfin hbytes hnoKept h6,
    Option.toList, List.append_nil] at hstep_adv
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  have hfinish := fun hf => hfinish0 hf (fun hia' => absurd hia' (TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest))
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg (some cv) false
  have hes_eq : burstEs x.t optRtt optUrg (some cv) false ++ ([] : List (Entry Msg)) =
      headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] := by
    simp [burstEs, headEs, optEntry, optCwnd, List.append_assoc]
  have hreact_es : ∀ e ∈ headEs x.t optRtt optUrg ++ [Entry.congestion (Message := Msg) x.t cv],
      ReactEntry e := by
    intro e he
    simp only [headEs, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · cases hr : optRtt with
      | none => simp only [hr, optEntry] at he; cases he
      | some r =>
        simp only [hr, optEntry, List.mem_singleton] at he
        exact Or.inl ⟨x.t, r, he⟩
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨x.t, n, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x.t, cv, rfl⟩))
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState (Or.inl hest))
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env (Or.inl hest) hgo).takesText (Or.inl hest)).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv view
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid := by
    rw [t_rtt]; exact (observation hiu).2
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
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) hiu hshift hseg hsyn hack
    rfl rfl hgo view.2.1 hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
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
    [Entry.congestion x.t cv]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    simp only [headEs, suffix, List.append_assoc] at he ⊢
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · rfl
  have hrto_est := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
    (l' := l) (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
    hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt observed htv (w_rtt_native_of hadv htv tv htv)
    (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv]))).rto ≤ (c'.rtt.rto.val : Rat) := by
    have h0 := (hrto_est.1 hft').1
    have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] := by
      simp [headEs, suffix, List.append_assoc]
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, hsp] at h0
    exact h0
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := l ++ procEv (slotRecordId at_ c)
      inc.pair x m :: advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (nm' := slotRecordId at_ c') (x := x) (m := m)
      (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hreact_es
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
  have hcong := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (reduced := false)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin
    (Or.inl hverd) hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hecn := TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_sync_slice_nocut
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hncut hrto' hno_ent rfl
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hun_nx
      (hrec.2.1.synack_head hft (by rw [hest]; intro h0; cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
    hfin (Or.inl hverd) hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) (fun h _ => hce_back h) hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) (fun h _ => hce_back h) hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
    intro _ he
    have hestP : established inc.agreed
        (inc.proto ++ [.received x] ++
          proj (headEs x.t optRtt optUrg ++ [Entry.congestion (Message := Msg) x.t cv])) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    hkept _ _ _
  have hefin' : Fld.early_fin_below_edge.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    hefin _ _ _
  have hsrco : Fld.syn_recv_crossing_offer.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
    intro hsr
    rw [t_st, (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
      (Or.inl hest) hgo).eq_of_ne (by rw [hest]; intro e; cases e), hest] at hsr
    cases hsr
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    est_adv_cubic_sync hR hcs_nm hmatch0 env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hiu hestL hestAfter hgo hlift hadv hhi hno_ent hncut
      view.2.2.2.2.1 view.2.2.2.2.2.1 hAlgorithm (by rw [view.2.1, iss2]) hc'una huna'
  have hres := hfinish (fun f => by
    rw [hes_eq]
    have hnew : acksNew inc.agreed inc.proto x = true := by
      unfold acksNew
      rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
      simp only [TcpProtoSpec.Before.lt32,
        TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
          (by have := env.flight_le; omega),
        Bool.and_eq_true, decide_eq_true_eq]
      have := env.flight_le
      constructor <;> omega
    have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
          advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
      show StreamClosed (network inc.pair) inc.agreed
        (entries (procInc inc (Entry.received x m ::
          (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))).log)
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries, show headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] =
        burstEs x.t optRtt optUrg (some cv) false by simpa using hes_eq.symm]
      have hne : c.state ≠ .TimeWait := fun h => by
        rw [hest] at h; cases h
      have hnsr : c.state ≠ .SynReceived := fun h => by
        rw [hest] at h; cases h
      refine TcpLayerTopStreamClosedRx.sc_rx_burst hmatch0 hft hne
        (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg hiu hncut rfl _)
        (Or.inr ?_)
      obtain ⟨⟨pc0, hpc0, hpcw, -, -⟩, -, -, -, -, hfast, -⟩ := hmatch0.cong_sync hft hestL
      by_cases hf : c.congestion.recovery = .Fast
      · right
        exact TcpLayerTopStreamClosedRx.deflation_of_recovery
          (TcpLayerTopStreamClosedRx.headEs_noCong _ _ _) hnew (hfast.mp hf)
      · left
        intro pc hpc
        rw [hpc0] at hpc
        cases hpc
        rw [hpcw]
        show c.congestion.cwnd.val ≤ c'.congestion.cwnd.val
        rw [view.2.2.2.2.1]
        exact TcpLayerTopStreamClosedRx.adv_noCut_cwnd_ge (runsLaw laws) env.sacked
          (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hne env.next_lim
          env.send_shift hgo hlift hadv hhi hf (fun h2 => hno_ent ⟨h2, fun h => hf h.1⟩) env.cold
          hncut (hrec.2.1.cwnd_le_largest hft).1
    exact adv_open_fields (hsc := hsc) (haor := TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc _ _ _ _ hreact_es) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept' hsrco hcubic hefin'
      (TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack env hmatch0 hft hgo ackTail
        (by rw [TcpLayerTopDataGeneralGoLog.procInc_entries])).2 f)
  dsimp only at hres ⊢
  rw [List.append_nil] at hres
  exact hres

end EstablishedProcOut

section Producers

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `dataQuietOther_live` with `unaIssCrossingOffers` discharged unconditionally via
`TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` and `DataQuietGoInputs`
reduced to `DataQuietGoInputsResidual`. -/
theorem dataQuietOther_of_inputsResidual [noCookie : NoCookieKey cookieKey]
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (res : (DataQuietGoInputsResidual cookieKey)) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key cookieKey base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t :=
  match cookieKey, noCookie with
  | _, ⟨rfl⟩ =>
    ((dataQuietOther_live challengeCountOk (dataQuietGoInputs_of_inputsResidual res)
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))))

/-- **Drop-in `DataArrive` producer over `TcpTopRel`**: discharges `unaIssCrossingOffers`
unconditionally via `unaIssCrossingOffers_live` and reduces `DataQuietGoInputs` to
`DataQuietGoInputsResidual`. -/
theorem dataArrive_of_due_and_inputsResidual [noCookie : NoCookieKey cookieKey]
    (dataDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key cookieKey s l h now b)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (res : (DataQuietGoInputsResidual cookieKey)) :
    DataArrive mem laws config key cookieKey :=
  match cookieKey, noCookie with
  | _, ⟨rfl⟩ =>
    ((dataArrive_of_due_and_go dataDue challengeCountOk
    (dataQuietGoInputs_of_inputsResidual res)
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))))

end Producers

#print axioms open_go_ack_lift
#print axioms open_go_rtt_bundle
#print axioms est_adv_reno_reaction_ok
#print axioms est_adv_procOut
#print axioms dataQuietOther_of_inputsResidual
#print axioms dataArrive_of_due_and_inputsResidual

end TcpLayerTopDataArriveQuietInputs
