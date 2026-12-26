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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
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
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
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

/-- **Unconditional `ReactionStep` (`hstep`) and `fastRetransmitRecord` latch (`hlatch`)**
on `established_same_quiet` whenever `¬ eceCut c sg`:
- when `c.congestion.recovery ≠ .Fast`, `quietReaction = []`, so `reactionStep_nil` discharges
  `hstep` and `hlatch` is vacuous;
- when `c.congestion.recovery = .Fast`, `hlatch` holds immediately (`fun _ _ => hfast`) and
  `same_ack_record_step` with `reduced := false` discharges `hstep` (with `hthird` vacuous
  since `inRecovery = true ∨ (lossEpisode _).1.isSome = true` from `RowMatchesInc.cong_sync`). -/
theorem est_same_ack_quiet_step_and_latch_of_no_eceCut
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hncut : ¬ eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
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
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le recvLimit (Nat.sub_le _ _)
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe hedge' hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws) env hmatch0
      timerWf.recv_ring timerWf.early_runs recvRoom recvLe hedge' hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest hgo
      posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact est_same_ack_quiet_step_and_latch_of_no_eceCut_tail (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr hest hkf1
    hsyn hack hnoadv hgo vsend vcong tagr tecn sameTimer est2' hquietc hrecKept hncut

/-- Combined `arrive_ack_with` + `go_tail_keep` readback of `.retrans`, `.outstanding_since`,
`.send`, `.state`, and `.idle` on an `Established` pre-FIN `.accept` same-ACK `.Go` arrival. -/
theorem same_ack_retrans_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (synAcked : c.send.iss.val < c.send.una.val)
    (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false) :
    c'.send = c2.send ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.state = c.state ∧ c'.idle = c.idle ∧ c'.send.iss = c.send.iss ∧
    (c.send.una.val < c.send.max.val → (c.send.window = 0#u64 ∨ c'.send.window = 0#u64) →
      c'.retrans.una_since = c.now ∧ c'.retrans.probe_since = seq.FAR ∧
      c'.retrans.r1_advised = false ∧ c'.retrans.retry_since = c.now) ∧
    (c.send.window ≠ 0#u64 → c'.send.window ≠ 0#u64 →
      c'.retrans = c.retrans ∧ c'.retrans.retry_since = c.retrans.retry_since) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, hlift, unadvanced, _⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨hwalk_zero, hwalk_nz, _⟩ :=
    same_ack_retrans_walk lwE env.sacked hlim (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo hlift unadvanced
  obtain ⟨-, -, -, -, t_send, -, t_st, -, -, t_retrans, t_os, -, t_idle, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep lwB lwE env hm hwf hruns hroom hle hedge hseg
      hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, sameUna, sameMax, -⟩ :=
    same_ack_ecn_row (x := x0) lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have a_idle : c2.idle = c.idle :=
    (hin2 hrangeInside).idle_kept
  have a_iss : c2.send.iss = c.send.iss :=
    (hin2 hrangeInside).iss_kept
  rw [t_retrans, t_os]
  have t_st' : c'.state = c.state := t_st.trans
    ((TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo hlift).trans
      (hkf1.state_same hlift (Nat.not_lt.mpr unadvanced)))
  exact ⟨t_send, sameUna, sameMax, t_st', t_idle.trans a_idle, by rw [t_send, a_iss],
    fun flight hz => hwalk_zero flight synAcked (by rwa [t_send] at hz),
    fun h0 h1 => hwalk_nz h0 (by rwa [t_send] at h1)⟩

/-- **Unconditional `Fld.retrans_sync` on `Established` pre-FIN `.accept` same-ACK `.Go` slices**
(both `established_same_quiet` and `established_same_third`, for any reaction entries `rs`,
the optional urgent report among them), through `same_ack_retrans_sync_row`. -/
theorem same_ack_retrans_sync_any {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (harr_x : x.arrival = arv) (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, ReactEntry e)
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := by assumption) :
    Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: rs)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    by_cases hE : c.state = .Established
    · rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hE] at h0 <;> cases h0
    · have hlt := hkiss hE
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
  obtain ⟨t_send, huna_eq, hmax_eq, t_st, t_idle, hiss', hzero_case, hnz_case⟩ :=
    same_ack_retrans_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1 hiu hrfin hgeometry
      hfin hverd hbytes hnoadv
  have hft' : HasFourTuple c'.state := by rw [t_st]; trivial
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack harr_x hact_x
      hgo t_send
  have hiu' : c'.send.iss.val < c'.send.una.val := by rwa [hiss', huna_eq]
  have hum' : c'.send.una.val ≤ c'.send.max.val := by
    rw [huna_eq, hmax_eq]; exact env.una_le_max
  have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have h1 := hss1.2.2.2.1
    rw [hp1, show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at h1
    rw [h1, decide_eq_true hiu']
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [harr_x]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [harr_x]; exact hsyn
  have nonadvancing : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    change lt32 (sndState inc.agreed inc.proto).una x.arrival.segment.header.ack = false
    rw [harr_x, env.snd_una]
    exact hnoadv
  have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := by
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x nonadvancing,
      env.snd_una]
  have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
      decide (c'.send.window = 0#u64) := by
    have hadz := adoptedZero_of_snd_sync (l1 := l') (nm' := slotRecordId at_ c')
      (inc := inc) (x := x) (m := m) hsnd1 hft'
        (by rw [t_st]; rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) hiu' hum'
    unfold zeroWindowRegime
    rw [hsa1, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hadz
  exact same_ack_retrans_sync_row hmatch0 hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) env.iss_le_una
    env.una_le_max env.flight_le huna_eq hmax_eq t_idle
    (hsa1.trans (decide_eq_true hiu).symm) huna1
    (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1)
    hack_x hsyn_x hact_x hxt hrs
    (fun flight _ => hzero_case flight) hnz_case (fun _ early => (Nat.not_le_of_gt hiu early).elim)

/-- `same_ack_retrans_sync_any` on the row a CLOSE in SYN-RECEIVED left (SND.UNA = ISS, RFC 9293
section 3.10.4): the log stays unestablished (`una_iss_not_established`,
`established_snoc_rx_noadv`), so the stall clock reads the same-ACK walk's pre-SYN clause
(`same_ack_retrans_walk`) through `same_ack_retrans_sync_row`. -/
theorem same_ack_retrans_sync_iss {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (harr_x : x.arrival = arv) (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, ReactEntry e)
    (hui : c.send.una = c.send.iss) :
    Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: rs)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, hlift, unadvanced, _⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  obtain ⟨-, hwalk_nz, hwalk_pre⟩ :=
    same_ack_retrans_walk (runsLaw laws) env.sacked hlim
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo hlift unadvanced
  obtain ⟨-, -, -, -, t_send, -, -, -, -, t_retrans, t_os, -, t_idle, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hbytes
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, sameUna, sameMax, -⟩ :=
    same_ack_ecn_row (x := x0) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hbytes hnoadv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have a_idle : c2.idle = c.idle :=
    (hin2 hrangeInside).idle_kept
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [harr_x]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [harr_x]; exact hsyn
  have nonadvancing : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    change lt32 (sndState inc.agreed inc.proto).una x.arrival.segment.header.ack = false
    rw [harr_x, env.snd_una]
    exact hnoadv
  have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := by
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x nonadvancing,
      env.snd_una]
  -- the log stays unestablished, with the peer's SYN taken: our SYN is unacknowledged
  have hunest : established inc.agreed (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv _ _ x hsyn_x nonadvancing]
    exact TcpLayerTopDataGeneralGoHost.una_iss_not_established hmatch0 env hft hui
  have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = false := by
    unfold established at hunest
    rw [TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ hsyn_x, env.peer_syn,
      Bool.true_and] at hunest
    exact hunest
  have hnotAcked : ¬ c.send.iss.val < c.send.una.val := by omega
  exact same_ack_retrans_sync_row hmatch0 hft
    (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) env.iss_le_una
    env.una_le_max env.flight_le sameUna sameMax (t_idle.trans a_idle)
    (by rw [hsa1, decide_eq_false hnotAcked]) huna1
    (by unfold zeroWindowRegime; rw [hsa1, decide_eq_false hnotAcked]; rfl)
    hack_x hsyn_x hact_x hxt hrs (fun _ h => absurd h hnotAcked)
    (fun h0 h1 => by
      rw [t_retrans, t_os]
      exact hwalk_nz h0 (by rwa [t_send] at h1))
    (fun flight pre => by
      rw [t_retrans, t_os, t_send]
      exact hwalk_pre flight pre)

#print axioms same_ack_retrans_sync_iss

end DischargedSubObligations

#print axioms est_same_ack_quiet_step_and_latch_of_no_eceCut
#print axioms same_ack_retrans_fields
#print axioms same_ack_retrans_sync_any
end TcpLayerTopDataArriveQuietResidual
