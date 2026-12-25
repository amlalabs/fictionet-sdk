import TcpLayer.Inv.TopInv.RtoFloor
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Timers
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.EstAdvKeptJoinReactionOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Open.AdvancingAckJoinsRetainedFin
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (KeptJoinSlice OtherGoKeptStepOf KeptFinStepOk)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_una_ne_iss_of_not_finWait1
  peerFin_bare_snd_sync peerFin_go_acks_new peerFin_crossingAckCompatible_of_not_finWait1
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Timers and host fields of the row a `KeptJoinSlice` receive leaves** (item 1),
the kept analog of `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers`
on ESTABLISHED: the ACK stage's timers (`peerFin_ack_stage_timers`), the text stage
(`text_taken` may arm the delayed-ACK timer, so the ACK deadline is the old one or the
row has unacknowledged octets) and `arrive_fin`'s ESTABLISHED shapes (idle Off kept,
idle On rearmed). Also the generation, `owes` (the ACK is owed), the probe count with
keep-alive off and the outstanding mark. -/
theorem kept_join_timers
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinText laws c arv sg)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let cv : CongestionVars :=
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt none (some cv) false ++ ([] : List (Entry Msg))
    let rest := advRest (slotRecordId at_ c) x.t optRtt none (some cv) false []
    let _l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let _inc' := procInc inc (Entry.received x m :: es)
    ColdMaskSound c' ∧ c'.owes = true ∧ c'.generation = c.generation ∧
    c'.timers.retransmit = c2.timers.retransmit ∧
    (c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val) ∧
    c'.timers.persist = c2.timers.persist ∧
    c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + rtoFloorOf c') seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c') ∧
      KaOwedDue c') ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.probe_answered = c2.probe_answered ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) ∧
    c'.outstanding_since = c2.outstanding_since := by
  intro _ _ _ _ _ _ _ _
  obtain ⟨hest, hkept, hverd, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have o_kam := (hRows.slot_wf at_ c hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ c hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ c hslot).idle_off_iff
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_lh := (hwf.connected hft).last_heard
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept hseg hsyn
      env.next_lim lifted textLifted inOrder newText (by
        have hroomK := (hwf.connected hft).window_storage
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega))
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage := TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL hgo
  have hrecv2 := ackStage.recv_kept
  have state2 : c2.state = .Established := by
    have state := ackStage.state_after
    rw [hest] at state
    exact state
  -- The ACK stage (`arrive_ack_with`) on the timers, the clock and the idle state.
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨-, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, inactiveTimer, -, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo
      (fun h0 => by rw [hest] at h0; cases h0) (fun h0 => by rw [hest] at h0; cases h0)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le
  obtain ⟨htw2, htwf2⟩ := inactiveTimer (Or.inl (by rw [state2]; exact conn.State.noConfusion))
  have hackfs : c2.generation = c.generation ∧ c2.nagle = c.nagle ∧ c2.opened = c.opened ∧
      c2.tos = c.tos ∧ c2.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have inRangeFacts := hin2' (TcpEffect.AckInside.of_out hout' (by intro h; cases h))
    have hn2 := inRangeFacts.nagle_kept
    have hop2 := inRangeFacts.opened_kept
    have hgen2 := inRangeFacts.generation_kept
    have htos2 := inRangeFacts.tos_kept
    have hhop2 := inRangeFacts.hop_limit_kept
    exact ⟨hgen2, hn2, hop2, htos2, hhop2⟩
  -- `heard`, the Timestamps and ECN steps (`c5`).
  obtain ⟨hc5shape, _, h5ecn, h5rt, -, h5tw, h5pers, h5wake, _, _, h5off, h5on, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a (fun h0 => hc5b (fun hc => h0 hA hc))
  have hidle5 : c5.idle = c.idle := by rw [hc5shape]; exact hidle2
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [hc4b (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  -- The text stage takes the retained FIN (`go_text_stage_joins_retained_fin`).
  obtain ⟨hkeep, -⟩ := TcpLayerTopDataGeneralGo.go_stage_rx (bufLaw laws) (runsLaw laws) env (Or.inl hest)
    hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  obtain ⟨closed, -, -, -, -, -, owed6, -, -, -, -, -, beforeFin, -, -, afterFin, finish, atFin,
    shapeBefore, _, tm, shape6, tmRt, tmTw, tmP, tmI, tmWake⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin (bufLaw laws) (runsLaw laws)
      h5recv ((h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest) stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask (bufLaw laws) (runsLaw laws) env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf.recv_ring hwf.early_runs hedge' hrfin hkept lifted textLifted inOrder newText hfin0
      hbytes reaches hc6
  obtain ⟨-, -, hncl⟩ := htail hA
  obtain ⟨_u, -, hc'eq⟩ := hncl (by rw [closed]; intro h0; cases h0)
  obtain ⟨_u, -, uShape, -, bfShape, -⟩ := shapeBefore
  rw [uShape] at bfShape
  have bfNext : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [atFin]; exact Nat.lt_trans hkept.2 hedge'
  have bfFin : beforeFin.recv.fin = false :=
    (congrArg (fun x : conn.Conn Bf Rn => x.recv.fin) bfShape).trans
      (by change c5.recv.fin = false; rw [h5recv]; exact hrfin)
  have bfState : beforeFin.state = .Established :=
    (congrArg (fun x : conn.Conn Bf Rn => x.state) bfShape).trans (by change c5.state = _; exact (h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest)
  have hidB : beforeFin.idle = c5.idle :=
    (congrArg (fun x : conn.Conn Bf Rn => x.idle) bfShape).trans rfl
  -- `arrive_fin` on ESTABLISHED: CLOSE-WAIT, idle Off kept, idle On rearmed.
  obtain ⟨af, afRun, -, afSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    beforeFin bfNext
  rw [finish] at afRun
  have hafe : afterFin = af := TcpLayerArrive.ok_inj afRun
  obtain ⟨_, _, _, _, hcms1, hestF, -⟩ := afSpec bfFin
  obtain ⟨hoff, hon⟩ := hestF bfState
  -- The fields of `c'` the tail leaves as `c5` had them.
  have hk : c'.now = c5.now ∧ c'.idle = c5.idle ∧ c'.keep_alive_ms = c5.keep_alive_ms ∧
      c'.user_timeout_ms = c5.user_timeout_ms ∧ c'.keep_alive_owed = c5.keep_alive_owed ∧
      c'.keep_alive_from = c5.keep_alive_from ∧ c'.last_heard = c5.last_heard ∧
      c'.probes_unanswered = c5.probes_unanswered ∧ c'.rtt = c5.rtt ∧ c'.retrans = c5.retrans ∧
      c'.outstanding_since = c5.outstanding_since ∧ c'.reopen = c5.reopen ∧ c'.send = c5.send ∧
      c'.agreed = c5.agreed ∧ c'.ack_delay_ms = c5.ack_delay_ms ∧ c'.challenge = c5.challenge ∧
      c'.tx_base_sum = c5.tx_base_sum ∧ c'.tx_max_len = c5.tx_max_len ∧ c'.nagle = c5.nagle ∧
      c'.opened = c5.opened ∧ c'.tos = c5.tos ∧ c'.hop_limit = c5.hop_limit ∧
      c'.probe_answered = c5.probe_answered ∧ c'.generation = c5.generation ∧
      c'.incarnation.tw_at_far = c5.incarnation.tw_at_far ∧
      c'.ecn.timer_hold = c5.ecn.timer_hold ∧ c'.timers = tm := by
    rw [hc'eq, shape6]
    cases hid : beforeFin.idle with
    | Off =>
      rw [hafe, hoff hid, bfShape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | On =>
      obtain ⟨_, _, e, -⟩ := hon hid
      rw [hafe, e, bfShape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k_now, k_idle, k_kam, k_utm, k_kao, k_kaf, k_lh, k_pr, k_rtt, k_retrans, k_os, k_reopen,
    k_send, k_agreed, k_ad, k_ch, k_sum, k_len, k_nag, k_op, k_tos, k_hop, k_pa, k_gen, k_twf,
    k_hold, k_tm⟩ := hk
  have hnow' : c'.now = c.now := by rw [k_now, hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by rw [k_idle]; exact hidle5
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by rw [k_kam, hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by rw [k_utm, hc5shape]; exact hutm2
  have hrtt' : c'.rtt = c2.rtt := by rw [k_rtt, hc5shape]
  have holdKept : c2.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun held => by
    rw [k_hold, h5ecn]
    exact held
  have hretrans' : c'.retrans = c2.retrans := by rw [k_retrans, hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by rw [k_os, hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by rw [k_reopen, hc5shape]
  have hsend' : c'.send = c2.send := by rw [k_send, hc5shape]
  have hagr' : c'.agreed = c2.agreed := by rw [k_agreed, hc5shape]
  have had' : c'.ack_delay_ms = c2.ack_delay_ms := by rw [k_ad, hc5shape]
  have hch' : c'.challenge = c2.challenge := by rw [k_ch, hc5shape]
  have hsum' : c'.tx_base_sum = c2.tx_base_sum := by rw [k_sum, hc5shape]
  have hlen' : c'.tx_max_len = c2.tx_max_len := by rw [k_len, hc5shape]
  have hpa' : c'.probe_answered = c2.probe_answered := by rw [k_pa, hc5shape]
  have hgen' : c'.generation = c.generation := by rw [k_gen, hc5shape]; exact hackfs.1
  have hnag' : c'.nagle = c.nagle := by rw [k_nag, hc5shape]; exact hackfs.2.1
  have hop' : c'.opened = c.opened := by rw [k_op, hc5shape]; exact hackfs.2.2.1
  have htos' : c'.tos = c.tos := by rw [k_tos, hc5shape]; exact hackfs.2.2.2.1
  have hhop' : c'.hop_limit = c.hop_limit := by rw [k_hop, hc5shape]; exact hackfs.2.2.2.2
  have htwf' : c'.incarnation.tw_at_far = false := by rw [k_twf, hc5shape]; exact htwf2
  have hst' : c'.state = .CloseWait := by rw [hc'eq]; exact closed
  have hft' : HasFourTuple c'.state := by rw [hst']; trivial
  have howes' : c'.owes = true := by rw [hc'eq]; simp [TcpLayerTopDataGeneralGo.tailOwes, owed6]
  -- The timers: `arrive_fin` keeps retransmit / TIME-WAIT / persist, the text stage too.
  have haf : afterFin.timers.retransmit = c5.timers.retransmit ∧
      afterFin.timers.time_wait = c5.timers.time_wait ∧
      afterFin.timers.persist = c5.timers.persist := by
    cases hid : beforeFin.idle with
    | Off => rw [hafe, hoff hid, bfShape]; exact ⟨rfl, rfl, rfl⟩
    | On => obtain ⟨_, _, e, -⟩ := hon hid; rw [hafe, e, bfShape]; exact ⟨rfl, rfl, rfl⟩
  have hrt' : c'.timers.retransmit = c2.timers.retransmit := by
    rw [k_tm, tmRt, haf.1]; exact h5rt
  have hpers' : c'.timers.persist = c2.timers.persist := by
    rw [k_tm, tmP, haf.2.2]; exact h5pers
  have htw' : c'.timers.time_wait = seq.FAR := by
    rw [k_tm, tmTw, haf.2.1]; exact h5tw.trans htw2
  have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) := by
    rw [k_tm]
    rcases tmWake with hw | htmEq
    · exact hw
    · rw [htmEq, hafe]
      cases hid : beforeFin.idle with
      | Off =>
        rw [hoff hid, bfShape]
        change c5.timers.wake.val = min c5.timers.retransmit.val
          (min c5.timers.ack.val (min c5.timers.time_wait.val
            (min c5.timers.persist.val c5.timers.idle.val)))
        rcases h5wake with hw | hw
        · exact hw
        · rw [hw]
          rcases hwake2 with hw2 | hw2
          · exact hw2
          · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot
      | On =>
        obtain ⟨_, _, e, _, hw⟩ := hon hid
        rw [e]
        exact hw
  -- The cold mask: `arrive_fin`'s row with the state moved ESTABLISHED -> CLOSE-WAIT.
  have hs1 : beforeFin.incarnation.state = .Established := bfState
  have hcms' : ColdMaskSound c' := by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · cases hid : beforeFin.idle with
      | Off =>
        rw [hc'eq, shape6, hafe, hoff hid] at hx ⊢
        apply hcms1.1
        unfold coldTx
        simp only [hs1]
        exact hx
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        rw [hc'eq, shape6, hafe, e] at hx ⊢
        apply hcms1.1
        unfold coldTx
        simp only [hs1]
        exact hx
    · cases hid : beforeFin.idle with
      | Off => rw [hc'eq, shape6, hafe, hoff hid] at hx ⊢; exact hcms1.2 hx
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        rw [hc'eq, shape6, hafe, e] at hx ⊢; exact hcms1.2 hx
  -- Keep-alive state, idle Off and idle On.
  have hkao_no_all : c.idle = .Off → c'.keep_alive_owed = .No := by
    intro hoff0
    obtain ⟨-, -, -, e_kao, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    rw [k_kao, e_kao, hkao2]; exact (d_off hoff0).2.2
  have hkao_on_all : c.idle = .On →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧ c'.last_heard = c.now ∧
      c'.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨e_kao, e_kaf, e_lh, _⟩ := h5on (hidle2.trans hon0)
      (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
      (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hon0; cases hon0)
      hisu2 (by rw [hnow2]; exact hos2)
    exact ⟨by rw [k_kao]; exact e_kao, by rw [k_kaf, e_kaf]; exact hnow2,
      by rw [k_lh, e_lh]; exact hnow2, by rw [k_pr]; exact hpr5_on hon0⟩
  have hkao_tw : c'.keep_alive_owed = .No := by
    cases hid0 : c.idle with
    | Off => exact hkao_no_all hid0
    | On => exact (hkao_on_all hid0).1
  have hkaf_le' : c'.keep_alive_from.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e_kaf, -, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', k_kaf, e_kaf, hkaf2]; exact o_kaf
    | On => rw [(hkao_on_all hid0).2.1, hnow']
  have hlh_le' : c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, -, e_lh, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', k_lh, e_lh, hlh2]; exact o_lh
    | On => rw [(hkao_on_all hid0).2.2.1, hnow']
  have hOff : c.idle = .Off →
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧ c'.timers.idle = seq.FAR := by
    intro hoff0
    have hid : beforeFin.idle = .Off := hidB.trans (hidle5.trans hoff0)
    obtain ⟨e_tm, e_ka, e_ut, -, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨w1, w2, w3⟩ := hidleOff2 hoff0
    have hti : c'.timers.idle = c5.timers.idle := by
      rw [k_tm, tmI, hafe, hoff hid, bfShape]
    refine ⟨?_, ?_, by rw [hti, e_tm]; exact w1⟩
    · rw [hc'eq, shape6, hafe, hoff hid, bfShape]; exact e_ka.trans w2
    · rw [hc'eq, shape6, hafe, hoff hid, bfShape]; exact e_ut.trans w3
  have hclOn : c.idle = .On → TcpLayerTopDataGeneralGo.IdleClauses c' := by
    intro hon0
    have hid : beforeFin.idle = .On := hidB.trans (hidle5.trans hon0)
    have hkOn : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c' ∧
        c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c' ∧
        afterFin.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val := by
      obtain ⟨_, _, e, hidl, -⟩ := hon hid
      rw [hc'eq, shape6, hafe, e]
      exact ⟨rfl, rfl, hidl⟩
    obtain ⟨e_kao, e_kaf, _, e_pr0⟩ := hkao_on_all hon0
    exact idleClauses_of_rearm c' (hidle'.trans hon0) hft' (by rw [hkam']; exact o_kam)
      (by rw [hutm']; exact o_utm) e_kao e_pr0 (e_kaf.trans hnow'.symm)
      (by rw [hos', hnow']; exact hos2) (by rw [hsend']; exact hisu2) hkOn.1 hkOn.2.1
      (by rw [k_tm, tmI]; exact hkOn.2.2)
  refine ⟨hcms', howes', hgen', hrt',
    Or.inr (by rw [hc'eq, shape6]; exact sat_unack_pos _),
    hpers', htw', htwf',
    by rw [hrt', hnow']; exact fun finite => rtoFloorOf_kept holdKept hrtt' (hrto2 finite),
    by rw [hpers', hnow']; exact hpersF2,
    by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
    ?_, ?_, ?_, hwake',
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hkaf_le', by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hlh_le',
    by rw [hretrans', hnow']; exact hps2,
    hidle', had', hch', hsum', hlen', hnag', hop', htos', hhop', hkam', hutm',
    fun hon => by
      have hon0 : c.idle = .On := by rw [← hidle']; exact hon
      obtain ⟨_, hkaf, hlh, hpr0⟩ := hkao_on_all hon0
      exact ⟨hpr0, hlh, hkaf⟩,
    hpa',
    fun hoff0 => by
      obtain ⟨-, -, -, -, -, -, e_pr⟩ := h5off (hidle2.trans hoff0)
      rw [k_pr, e_pr]; exact hpr2,
    hos'⟩
  · intro h0
    cases hid0 : c.idle with
    | Off => exact absurd (hOff hid0).2.1 h0
    | On => exact (hclOn hid0).ut_valid h0
  · intro h0
    cases hid0 : c.idle with
    | Off => exact absurd (hOff hid0).2.2 h0
    | On => exact (hclOn hid0).idle_pos h0
  · cases hid0 : c.idle with
    | Off =>
      obtain ⟨ka', ut', idl'⟩ := hOff hid0
      exact ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => hkao_tw,
        fun _ => ⟨ka', ut', hkao_tw⟩, (fun hon => by rw [hidle', hid0] at hon; cases hon),
        KaOwedDue.of_no hkao_tw⟩
    | On =>
      exact ⟨(hclOn hid0).idle_min, fun _ => hkao_tw,
        (fun hoff => by rw [hidle', hid0] at hoff; cases hoff),
        fun _ => ⟨(hclOn hid0).ka_exact, (hclOn hid0).ut_exact⟩, KaOwedDue.of_no hkao_tw⟩

/-- **The receive fields of the CLOSE-WAIT row** (item 3): the processed decision's
queue (none left: the FIN's run was the last held run), `rcv_sync`, the ring and
early-run bytes from `TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row`,
and `early_above_next` and `kept_fin_backed` (no early runs, the FIN taken). -/
theorem kept_join_recv
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (samp : Option UInt32) (es : List (Entry Msg)) (rest : List (CallsEv Msg))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hslice : KeptJoinText laws c arv sg)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' := by
  intro x _ inc'
  have hest : c.state = .Established := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  obtain ⟨-, -, -, hrfin', hnext', hearly0, hedge', hirs', -, -, -, -, position, textPosition,
    beforeFin, lifted, textLifted, hb, hring, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked env hmatch0 hft hiu
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have noSynBit : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  obtain ⟨p0, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [lifted] at run0
  rw [← TcpLayerArrive.ok_inj run0] at value0
  have hpos : textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
    rw [noSynBit] at textLifted
    change position + 0#u64 = ok textPosition at textLifted
    obtain ⟨sum, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := position) (y := 0#u64) (by
        have zero : (0#u64).val = 0 := rfl
        rw [zero, Nat.add_zero]
        scalar_tac))
    rw [textLifted] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    have zero : (0#u64).val = 0 := rfl
    rw [value, zero, Nat.add_zero]
    exact value0
  have hruns := (hRows.slot_wf at_ c hslot).early_runs
  obtain ⟨hq, h1, h2, h3⟩ := TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row
    (bufLaw laws) (runsLaw laws) (bts := bts) env hmatch0 hest (Bool.or_eq_true_iff.mpr (Or.inl hestL)) hseg hdata hsyn (by
      obtain ⟨-, k0, -, p0', t0', l0', tl0', i0', n0', -⟩ := hslice
      exact TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.spec hfin k0 hseg hB2 noSynBit l0' tl0' i0' n0') hverd
    hrfin hkept hpos hruns hrfin' hnext' hb hring hearly0 hedge' hirs' (ce && ecnOn c) samp
  have hnr : ∀ e ∈ es, ∀ y m', e ≠ .received y m' := by
    intro e he y m' heq
    rcases hes e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] at heq <;> cases heq
  obtain ⟨r1, r2, r3⟩ := TcpLayerTopDataGeneralGoTextRecv.rx_payload_procInc (c6 := c') (c' := c')
    (m := m) (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he)) hnr rfl rfl rfl rfl h1 h2 h3
  refine ⟨hq, fun _ _ => r1, fun _ _ => r2, fun _ _ => r3, ?_, ?_⟩
  · intro _ k hk
    rw [hearly0] at hk; simp at hk
  · intro _ h
    unfold keptPeerFin at h; rw [hrfin'] at h; simp at h

end TcpLayerTopDataArriveOtherGoKeptFin
