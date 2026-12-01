import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsRow
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualSlotRows
import TcpLayerTopCloseArrivePeerFinResidualOpenFields
import TcpLayerTopDataGeneralGoTake

/-! # TcpLayerTopCloseArrivePeerFinResidual: CUBIC sync, RowMatchesInc, ECN hold clock, retransmit armed and ProcRowOk from a match -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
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
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section Infrastructure
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`RowMatchesInc.cubic_sync` after a peer-`<FIN>` arrival** (`peerFin_rowMatchesInc`): the
ACK check (`arrive_ack_with`, `.Go`) leaves the CUBIC state of the row `c2`, which the FIN tail
keeps (`FinTailKeep`). An advancing ACK keeps the epoch and cwnd or makes the call
`cubic_new_ack` (`adv_active_epoch`, `rowCubicSync_ca_ack`); a same or older ACK keeps the
epoch, cwnd and recovery (`same_or_older_ack_epoch`). The log's W_est bound survives the
reaction, which records at most one congestion state (`cubic_bounds_close_reaction`). At
SND.UNA = ISS an active epoch after the arrival means TIME-WAIT (`synEpoch`), where the clause
says nothing. The same route as `close_go_cubic_sync`. -/
theorem peerFin_cubic_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : IsOpenDataState c.state)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hsyn : x.seg.header.flags.syn = false)
    (hset' : c'.settings = c.settings) (hiss' : c'.send.iss = c.send.iss)
    (hmax' : c'.send.max = c.send.max) (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (reactions : ∀ e ∈ es, ReactEntry e)
    (single : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      (es.filter Entry.isCongestion).length ≤ 1)
    (saved : established inc.agreed inc.proto = true → c.congestion.recovery = .Fast →
      c.send_cold.loss_flight.val ≤ 1073741821)
    (hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)))
    (recorded : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)))
    (synEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro four' live' active
  have four : HasFourTuple c.state := open_data_has_four_tuple hst
  have stateOpen := open_data_state6 hst
  have live : c.state ≠ .TimeWait := by
    rcases stateOpen with h | h | h | h | h | h <;> rw [h] <;> exact nofun
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases stateOpen with h | h | h | h | h | h <;> rw [h] <;> exact nofun
  have issued : c.send.iss.val < c.send.una.val := by
    apply Nat.lt_of_le_of_ne env.iss_le_una
    intro same
    exact live' (synEpoch (UScalar.eq_of_val_eq same.symm) active)
  have oldIssMax := issued.trans_le env.una_le_max
  have cc : c'.cc = c2.cc := htk.cc
  have congestionEq : c'.congestion = c2.congestion := htk.congestion
  have c2Active : c2.cc.cubic.epoch_active = true := by rwa [cc] at active
  have algorithm : c'.settings.algorithm = c.settings.algorithm := by rw [hset']
  have oldEstablished : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (matched.snd_sync four oldIssMax).2.2.2.1, decide_eq_true issued]
    rfl
  have newIssMax : c'.send.iss.val < c'.send.max.val := by rw [hiss', hmax']; exact oldIssMax
  have newIssued : c'.send.iss.val < c'.send.una.val := by
    rw [hiss']; exact issued.trans_le huna_ge
  have snd := hsnd four' newIssMax
  have sameSnd := TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es reactions
  have unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have read := snd.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at read
    exact read
  have synAcked : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have read := snd.2.2.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil,
      decide_eq_true newIssued] at read
    exact read
  have establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true := by
    obtain ⟨peer, _⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
    unfold established
    rw [peer, env.peer_syn, synAcked]
    rfl
  let inc' := procInc inc (Entry.received x m :: es)
  have log : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    dsimp only [inc']
    rw [procInc_entries]
    simp
  have established' : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ reactions
    rw [TcpProtoSpec.SendStream.proj_append]
    exact establishedRx
  obtain ⟨⟨prior, priorRecord, priorCwnd, priorThreshold, priorMss⟩, _, _, _, _, fastIff, _⟩ :=
    matched.cong_sync four oldEstablished
  obtain ⟨⟨final, finalRecord, finalCwnd, _, _⟩, _⟩ := recorded four' established'
  have baseRecord : congestionNow (entries inc.log ++ [Entry.received x m]) = some prior := by
    rw [TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact priorRecord
  have tail (cw : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val) :
      (cubicCaBounds inc.agreed (entries inc.log ++ [Entry.received x m])).2 ≤
        (cubicCaBounds inc.agreed (entries inc'.log)).2 := by
    have noDrop : prior.cwnd ≤ final.cwnd := by rwa [priorCwnd, finalCwnd]
    rw [log] at finalRecord ⊢
    exact (congrArg Prod.snd
      (TcpLayerTopCloseArriveClosingGoRest.cubic_bounds_close_reaction _ _ _ _ _ baseRecord
        finalRecord noDrop reactions (single issued active))).ge
  have old (epoch : c.cc.cubic.epoch_active = true) :
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast :=
    ⟨(matched.cubic_sync four live epoch).2.1, (matched.cubic_sync four live epoch).2.2.1⟩
  have keepEpoch (epoch : c2.cc.cubic = c.cc.cubic)
      (window : c2.congestion.cwnd = c.congestion.cwnd) (notFast : c2.congestion.recovery ≠ .Fast) :
      rowCubicSync c' inc' := by
    have cc' := (congrArg (·.cubic) cc).trans epoch
    have cw' := (congrArg (·.cwnd) congestionEq).trans window
    apply TcpLayerTopCubicSync.rowCubicSync_keep matched.cubic_sync cc' (fun _ => four)
      (fun _ => live)
    intro _ _
    refine ⟨established', algorithm, by rwa [congestionEq], hiss', huna_ge, by rw [cw'], ?_⟩
    exact (TcpLayerTopCubicSync.cubicCaBounds_snoc_received_mono _ _ x m).trans
      (tail (by rw [cw']))
  obtain ⟨ack, lifted, low, within⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  by_cases advances : c.send.una.val < ack.val
  · have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hs0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
    rw [lifted] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    have una2 : c2.send.una = ack := by
      rw [(hi0 ⟨low, within⟩).2.2.2.2.2.2.2.2.2.2.1]; simp [advances]
    have unaC : c'.send.una = ack := by
      rw [show c'.send = c2.send from htk.send]; exact una2
    have sum (fast : c.congestion.recovery = .Fast) :
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      have maximum := env.max_lim
      rw [limit] at maximum
      have bounded := saved oldEstablished fast
      omega
    obtain ⟨nonFast, quiet, kept | ⟨count, cubic, bounded, ack', rtt, now, app, call⟩⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_active_epoch (runsLaw laws) env.sacked
        (env.una_le_max.trans_lt env.max_lim) env.cong notSynReceived live env.next_lim
        env.send_shift issued hgo lifted advances within env.cold old sum c2Active
    · exact keepEpoch kept.1 kept.2 quiet four' live' active
    · have noLoss := fun h => nonFast (fastIff.mpr h)
      have noRecovery : inRecovery inc.agreed (entries inc.log) = false := by
        cases h : inRecovery inc.agreed (entries inc.log)
        · rfl
        · exact (noLoss (Or.inl h)).elim
      have noEpisode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1
        · rfl
        · exact (noLoss (Or.inr (by rw [h]; rfl))).elim
      have enabled := matched.settings_sync.2.1
      rw [cubic] at enabled
      have acknowledged : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
        rw [unaRx, env.snd_una, unaC]
        exact TcpLayerTopDataProcPos.ofNat32_sub_toNat advances.le
          (by have := env.flight_le; omega)
      have newAck : acksNew inc.agreed inc.proto x = true := by
        unfold acksNew
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        simp only [TcpProtoSpec.Before.lt32, acknowledged, Bool.and_eq_true, decide_eq_true_eq]
        have := env.flight_le
        constructor <;> omega
      have native : congestion.cubic_new_ack c.congestion c.cc.cubic count ack' rtt now app =
          ok (c'.congestion, c'.cc.cubic) := by rw [congestionEq, cc]; exact call
      have grows := TcpLayerCubic.cubic_new_ack_active_window_mono _ _ _ _ _ _ _ _ _
        native nonFast active
      have countLog : count.val ≤ ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat := acknowledged.symm ▸ bounded
      have afterIss : c.send.iss.val + 1 < c'.send.una.val := by rw [unaC]; omega
      have sync := TcpLayerTopCubicSync.rowCubicSync_ca_ack (inc' := inc') (es := [])
        (m := m) matched.cubic_sync four live nonFast priorRecord priorCwnd priorThreshold priorMss
        enabled cubic newAck noRecovery noEpisode (by simp) native countLog rfl (tail grows)
        established' algorithm hiss' afterIss
      exact sync four' live' active
  · obtain ⟨epoch, window, recovery⟩ :=
      TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched stateOpen issued
        hgo lifted (Nat.le_of_not_gt advances) c2Active
    rw [epoch] at c2Active
    exact keepEpoch epoch window (by rw [recovery]; exact (old c2Active).2) four' live' active

/-- The row parts a peer-`<FIN>` arrival may change (`peerFin_rowMatchesInc`): every
part but the clock (kept), the send FIN, ISS and SND.MAX, the Agreed, the ends and
the user settings. -/
def peerFinChanged : List TcpLayerTopFrame.Part :=
  [.state, .bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext,
    .sendWindow, .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs,
    .recvFin, .recvBuffer, .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs,
    .recvColdFin, .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent,
    .lastAckSent, .ackOwed, .retransState, .congestion, .cubic, .repair, .timersAck,
    .timersRetransmit, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed,
    .probeAnswered, .outstandingSince, .rtt, .karn, .crossing]

/-- The groups of log observers a peer-`<FIN>` arrival keeps: the record names and
the bytes sent (an arrival and its reactions send nothing). -/
def peerFinKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

private theorem peerFin_rowMatchesInc_core {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack_le : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (hack_unacked : c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  intro x es
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hft' : HasFourTuple c'.state := by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnsr' : c'.state ≠ .SynReceived := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hes : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt optUrg optCong emitCwndRed (fun e h => (hrs e h).1)
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries (procInc inc (Entry.received x m :: es)).log =
      entries inc.log ++ [Entry.received x m] ++ es := by rw [procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := env.phase
  have hph1 := TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized inc.agreed inc.proto x hsyn hphase
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
  -- The zero-window allowance (`outsideWindow`) owes one more reply, the ACK of RCV.NXT;
  -- no reset is owed either way.
  obtain ⟨hended, hawaiting, hno_rst⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      ∀ o, Reply.rst o ∉ owedReplies inc.agreed (inc.proto ++ [.received x]) := by
    rcases hverd with hv | hv
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl (by show rxVerd c arv.segment = .accept; exact hv) hphase hmatch0.not_ended
      exact ⟨h1, h2, by rw [h4]; exact hmatch0.no_owed_rst⟩
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside inc.agreed
        inc.proto x rfl (by show rxVerd c arv.segment = .outsideWindow; exact hv) hphase
        hmatch0.not_ended
      refine ⟨h1, h2, fun o ho => ?_⟩
      rw [h4, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · cases ho
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoLog.go_log (row' := c') (es := Entry.received x m :: es) hmatch0
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' hnag' (by rw [hset']) (by rw [hset']) hutm' hkam' (by rw [hset'])
      htos' hhop' hop' (by rw [hagr']) hfin'
  -- Discharge `no_pending_obl` directly from `go_slice_trace_open_compatible` + `hstep`!
  have hnpo : Fld.no_pending_obl.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
      TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
        hrecv rfl hdisc (by rcases hverd with hv | hv <;> rw [hv] <;> intro h <;> cases h) hrst hsyn hack ce
        hce hce_back (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) [] samp
        (hactOk _ _ _) hrq hsamp
    have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      intro hla_true
      have h0 := (hmatch0.state_sync hft).2.2.1
      rcases (open_data_state6 hst) with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · simp [IsOpenDataState, h1] at hst
      · simp [IsOpenDataState, h1] at hst
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
        inc.agreed (entries inc.log) x := by constructor <;> intro h <;> cases h
    have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := x) hR hmatch0.in_names hmem
      ⟨hdst, hsrc⟩
    have hlocal := hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
    obtain ⟨htr_b, hnpo_b⟩ := go_slice_trace_open_compatible config.receive_bytes key net
      (bufLaw laws) (runsLaw laws) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) env hmatch0 hcompat hla htr0 hrecvx rfl hsyn hchallenge
      hurg_ok hurg_new hports htime hlocal hret hreact
    have htr_full := hstep htr_b hnpo_b
    change NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (procInc inc (Entry.received x m :: es)).log) inc.start.isReopened
    rw [procInc_entries]
    simpa only [es, x, openRx, List.cons_append, List.append_assoc] using htr_full.2
  -- Send-buffer & `sent_before` fields
  obtain ⟨wf1, wf2, sb, hrepair⟩ := peerFin_send_buf_and_sent_before hR hRows hslot hst hcs_nm hmatch0
    env hgo htk hfin' hes hsnd
  -- `state_sync` transported across `proj es`
  have hst_sync' : Fld.state_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _
    rw [hproto, hagreed]
    have htw_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (timeWait inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    have hcl_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (closing inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    have hla_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (lastAck inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    have hfa_cw : ourFinAcked inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ourFinAcked inc.agreed (inc.proto ++ [.received x]) := by
      unfold ourFinAcked
      rw [TcpLayerTopDataGeneralGoAdvRow.ourFinSeq_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
    rw [htw_cw, hcl_cw, hla_cw, hfa_cw]
    exact hstate_sync
  -- `crossing_offers`
  have hco' : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _ hne hc hu
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcrossing] at hc
    have hc_set : crossingOptionsSettled (inc.proto ++ [.received x] ++ proj es) =
        crossingOptionsSettled (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoRest.crossingOptionsSettled_cwnd _ _ hws
    rw [hproto, hc_set] at hu
    have hu0 : crossingOptionsSettled inc.proto = false := by
      cases h0 : crossingOptionsSettled inc.proto with
      | false => rfl
      | true =>
        rw [TcpLayerTopCloseArriveClosingGoRest.crossingOptionsSettled_mono_rx inc.agreed inc.proto x hsyn h0] at hu
        cases hu
    have hne0 : established inc.agreed inc.proto = false := by
      cases h0 : established inc.agreed inc.proto with
      | false => rfl
      | true =>
        have hcontra := (hmatch0.agreed_sync hft hnss).2.2.2.2.2 h0 hc
        rw [hu0] at hcontra; cases hcontra
    obtain ⟨h1, h2⟩ := hmatch0.crossing_offers hft hne0 hc hu0
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, o_pss, hours, hpeer_syns, hagr']
    exact ⟨h1, h2⟩
  -- `settings_reads`
  have hsr' : Fld.settings_reads.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.settings_reads
      (fun e he => by
        rcases hes e he with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;>
          rw [h0] <;> rfl)
      hset'
  have hoff : ∀ f : Fld, f.offIn c'.state = true →
      f.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := fun f h => f.off_holds h
  have hb := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot
  have hrow : ∀ p, p ∉ peerFinChanged → p.Same c c' := by
    intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, hnow', hfin', hiss', hmax', hagr', hends', hnag',
          hop', htos', hhop', hkam', hutm', hset', Nat.le_refl, and_self]
  have hlog : ∀ o ∈ peerFinKept, o.Kept (slotRecordId at_ c) l inc (l ++ r)
      ((Entry.received x m :: es).map Ev.entry) := by
    intro o ho
    simp only [peerFinKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · intro n hn
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      exact Or.inl hn
    · intro t
      change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
      rw [hproto]; exact o_bytes t
  have hrest : ∀ f : Fld, f.Touched peerFinChanged peerFinKept = true →
      f.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := by
    frame_rest
    case not_ended =>
      change ended (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]; exact hended
    case not_awaiting_rst =>
      change awaitingRstClose (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]; exact hawaiting
    case not_pending_abort =>
      change pendingAbort (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, hagreed]; exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
    case no_abort_call => exact g_abort
    case syn_ack_ts_stamps =>
      exact TcpLayerTopInv.syn_ack_ts_stamps_of_live hmatch0 hft
        (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> intro h <;> cases h)
        (by rw [hagr'])
        (by
          rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours])
    case no_owed_rst =>
      change ∀ o, Reply.rst o ∉ owedReplies (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto
      rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
      exact hno_rst
    case no_pending_obl => exact hnpo
    case pair_eq => intro _; rw [hends']; exact hmatch0.pair_eq hft
    case phase_eq =>
      change phase (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = rowPhase c'
      rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
      unfold rowPhase; rcases hst'3 with h0 | h0 | h0 <;> rw [h0]
    case listening_eq =>
      change listening (entries (procInc inc (Entry.received x m :: es)).log) =
        (match c'.state with | .Listen => true | _ => false)
      have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
        tcpEndpointConfig (entries inc.log) x m rfl hsyn hmatch0.not_ended).2.2.2.2.2.2.2.2.2.1
      rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hmatch0.listening_eq]
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · simp [IsOpenDataState, h0] at hst
      · simp [IsOpenDataState, h0] at hst
    case listen_sync => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_sent_syns => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_passive => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_reopened => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_not_resumed => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_listen_carried => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_crossing_offer => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case agreed_scaling_sync =>
      intro _ _; rw [hagr', hproto, o_pss, hpeer_syns]; exact hmatch0.agreed_scaling_sync hft hnss
    case agreed_sack_sync =>
      intro _ _ _
      rw [hagr', hproto,
        TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
          (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
        TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hpeer1, hours]
      exact hmatch0.agreed_sack_sync hft hnss (open_data_state_ne hst).2.1
    case repair_sack_sync =>
      intro _
      rw [hrepair, hagr']
      exact hmatch0.repair_sack_sync hft
    case live_sync =>
      intro _
      refine ⟨?_, fun h => absurd h hnss'⟩
      change connectionLive inc.agreed (entries (procInc inc (Entry.received x m :: es)).log)
        inc.start.isReopened = true
      rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes,
        TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
          x m inc.start.isReopened rfl hphase hph1 hmatch0.not_ended]
      exact (hmatch0.live_sync hft).1
    case state_sync => exact hst_sync'
    case fin_called_iff => intro _; exact g_closecall
    case fin_in_closing =>
      intro hcl
      rcases hcl with h0 | h0 | h0 | h0 | h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · exact hclosing_fin h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · have hof := hmatch0.fin_sent_iff hft
        cases hf : c.send.fin with
        | None =>
          exfalso
          have hst_tw := (hst_sync' hft').1
          rw [h0] at hst_tw
          have hofa : ourFinAcked inc.agreed (procInc inc (Entry.received x m :: es)).proto = true := by
            unfold timeWait at hst_tw
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hst_tw).1).2
          unfold ourFinAcked at hofa
          rw [hproto, o_fin, hof.2 (Or.inl hf)] at hofa; cases hofa
        | Queued => rw [hfin', hf]; intro hc; cases hc
        | Sent _ => rw [hfin', hf]; intro hc; cases hc
    case fin_sent_iff => intro _; rw [hfin', hproto, o_fin]; exact hmatch0.fin_sent_iff hft
    case snd_sync => exact hsnd
    case unsent_syn_no_syns =>
      intro _ h
      exfalso
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      have hlt := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
        (open_data_state6 hst) hlast hmatch0
      have h1 := congrArg UScalar.val hmax'; have h2 := congrArg UScalar.val hiss'; omega
    case rcv_sync => exact hrecv_fields.1
    case unacked_rx_le =>
      obtain ⟨hnx, hed⟩ := hrecv_move
      have hwnd := env.wnd_le
      show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val
        (procInc inc (Entry.received x m :: es)).agreed (procInc inc (Entry.received x m :: es)).proto
      rw [hagreed]
      refine unackedRxLe_arrival hmatch0.unacked_rx_le (fun _ => hft) (fun h => absurd h hnss')
        (fun _ => ⟨rfl, hnx, Nat.le_of_eq (by rw [hed])⟩) x (proj es) hproto
        (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
        (fun _ => by
          rw [hed]
          have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
          omega)
      intro hft0 _
      obtain ⟨rs', h1, h2, -⟩ := hrecv_fields.1 hft0 hnss'
      rw [hproto] at h1
      exact ⟨rs', h1, h2⟩
    case rx_ack_window_sync =>
      exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes rfl hack hhas' hlastw' hseg.window
    case rx_urgent_sync => intro _ _ h; rw [hrfin'] at h; cases h
    case agreed_sync =>
      intro _ _
      rw [hagr', hends', hagreed, hproto]
      obtain ⟨hmss, hrcv, hsnd0, hts, hpaws, -⟩ := hmatch0.agreed_sync hft hnss
      -- An established log with crossed SYNs has processed the ACK of our SYN
      -- (`crossingAckSeen_of_established`, RFC 9293 section 3.10.7.4), so its options are settled.
      refine ⟨hmss, hrcv, hsnd0, hts, hpaws, fun hest' hc => ?_⟩
      unfold crossingOptionsSettled
      rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
      rfl
    case our_syns_ws =>
      change crossingSyns (procInc inc (Entry.received x m :: es)).proto = false → _
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
      exact hmatch0.our_syns_ws
    case ts_sync => exact hts_sync
    case settings_sync => exact g_settings
    case cong_sync => exact openF.cong_sync
    case cubic_sync =>
      exact peerFin_cubic_sync env hmatch0 hst hgo htk hsyn hset' hiss' hmax' huna_ge hes hsingle
        (fun est fast => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm
          hmatch0 hft est fast)
        hsnd openF.cong_sync hsynEpoch
    case ecn_sync => exact openF.ecn_sync
    case owed_sync => exact openF.owed_sync
    case receive_mss_ok => intro _; exact g_mss
    case path_room =>
      intro e he t n hmtu
      rw [hproto] at he
      rcases List.mem_append.mp he with hn | hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact hmatch0.path_room e hn t n hmtu
        · rw [List.mem_singleton] at hn; subst e; rcases hmtu with hm' | hm' <;> cases hm'
      · obtain ⟨t', rfl⟩ := hws e hn; rcases hmtu with hm' | hm' <;> cases hm'
    case syn_unacked_no_text => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_ack_peer_sync => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case early_fin_below_edge => intro _ h; rw [hrfin'] at h; cases h
    case syn_unacked_fin_sent =>
      intro _ hui _
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      have hfw : c.state = .FinWait1 ∨ c.state = .Closing := by
        rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui0 with h | h | h | h
        · rw [h] at hst; exact hst.elim
        · rw [h] at hst; exact hst.elim
        · exact Or.inl h
        · exact Or.inr h
      rw [hfin']; exact hmatch0.syn_unacked_fin_sent hft hui0 hfw
    case syn_unacked_syn_acks =>
      intro _ hui _ hnc s hs
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      have hnc0 : crossingSyns inc.proto = false := by
        have h : crossingSyns (procInc inc (Entry.received x m :: es)).proto = false := hnc
        rwa [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcrossing] at h
      have hs0 : s ∈ ourSyns inc.proto := by
        have h : s ∈ ourSyns (procInc inc (Entry.received x m :: es)).proto := hs
        rwa [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours] at h
      rw [hagr']
      exact hmatch0.syn_unacked_syn_acks hft hui0 hnss hnc0 s hs0
    case syn_ack_ts_offer =>
      intro _ hui _ hnil syn hp
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      have hnil0 : ourSyns inc.proto = [] := by
        have h : ourSyns (procInc inc (Entry.received x m :: es)).proto = [] := hnil
        rwa [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours] at h
      have hps : peerSyns (procInc inc (Entry.received x m :: es)).proto = peerSyns inc.proto := by
        rw [hproto, o_pss, hpeer_syns]
      have hp0 : peerInitialSyn inc.proto = some syn := by
        have h : peerInitialSyn (procInc inc (Entry.received x m :: es)).proto = some syn := hp
        rwa [TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq hps] at h
      obtain ⟨pre, e, hf, hv⟩ := hmatch0.syn_ack_ts_offer hft hui0 hnss hnil0 syn hp0
      refine ⟨pre, e, ?_, ?_⟩
      · rw [hentries, List.append_assoc]; exact TcpLayerTopInv.synTaken_find_append hf
      · rw [hagr']; exact hv
    case ecn_setup_syn_ack =>
      intro _ _ hui
      rw [hproto, o_pss, hpeer_syns]
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      exact hmatch0.ecn_setup_syn_ack hft (by rwa [← hagr']) hui0
    case urgent_sync => exact openF.urgent_sync
    case alive_sync => exact openF.alive_sync
    case ack_allowance_sync =>
      exact TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hmatch0 hft hnss hws
        hproto rfl rfl hunack_le
    case ack_timer_unacked =>
      intro _ _ hne
      exact hack_unacked hne
    case syn_probe_unanswered => intro _ hui; exact hprobe_syn hui
    case tw_una_max => exact fun htw => ⟨htw_um' htw, htw_kao' htw⟩
    case syn_sent_edge => exact fun h => absurd h hnss'
    case tw_retransmit_clear => exact htw_rt'
    case settings_reads => exact hsr'
    case retrans_sync => exact openF.retrans_sync
    case rto_sync => exact openF.rto_sync
    case retrans_timer_ge_lastSend => exact openF.retrans_timer_ge_lastSend
    case last_send_rto => exact openF.last_send_rto
    case karn_sync => exact openF.karn_sync
    case sent_before => exact sb
    case written_eq => exact wf1
    case send_buf_bytes => exact wf2
    case recv_buf_bytes => exact hrecv_fields.2.1
    case recv_early_bytes => exact hrecv_fields.2.2.1
    case early_above_next => exact hrecv_fields.2.2.2.1
    case kept_fin_backed => exact hrecv_fields.2.2.2.2
    case rx_urgent_floor => intro _ _ h; rw [hrfin'] at h; cases h
    case crossing_offers => exact hco'
  exact TcpLayerTopFrame.rowMatchesInc_frame hmatch0 hb peerFinChanged hrow peerFinKept hlog hrest

/-- `peerFin_rowMatchesInc` with the delayed-ACK timer premise in its weakest form: an armed ACK
timer after the step is the one before it or comes with text not yet acknowledged. Into TIME-WAIT
the text taken after `enter_time_wait` may arm it (arrive.rs `text_taken`, native test
`text_joining_a_kept_fin_in_fin_wait_arms_the_ack_timer_in_time_wait`). -/
theorem peerFin_rowMatchesInc_of_ackTimer {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (hack_timer' : c'.timers.ack ≠ seq.FAR →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  apply peerFin_rowMatchesInc_core (hunack_le := hunack'.2)
    (hack_unacked := fun hne => by
      rcases hack_timer' hne with hsame | hpos
      · rw [hsame] at hne
        exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
      · exact hpos) <;> assumption

/-- **Unified `RowMatchesInc` assembler for open-data peer-`<FIN>` arrivals** (`CloseWait`
duplicate `<FIN>` or bare in-order `<FIN>` on `Established`/`FinWait1`/`FinWait2`):
discharges 49 of the 59 fields of `RowMatchesInc` directly (including `no_pending_obl`
from `AdvReactionOk` + `ReactionStep` via `go_slice_trace_open_compatible` and `ts_sync`),
taking only `PeerFinOpenFields` (the 10 remaining slice-specific fields). -/
theorem peerFin_rowMatchesInc_arm {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack_le : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (hack_arm : c'.state ≠ .TimeWait → c'.timers.ack ≠ seq.FAR →
      0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_ack' : c'.state = .TimeWait → c'.timers.ack = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  apply peerFin_rowMatchesInc_core (hunack_le := hunack_le)
    (hack_unacked := fun hne => by
      by_cases htw : c'.state = .TimeWait
      · exact absurd (htw_ack' htw) hne
      · exact hack_arm htw hne) <;> assumption

#print axioms peerFin_rowMatchesInc_arm

/-- `peerFin_rowMatchesInc` from the old row's unacknowledged count kept or raised by one and
the delayed-ACK timer kept or armed over unacknowledged segments. -/
theorem peerFin_rowMatchesInc {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (htimer_ack' : c'.state ≠ .TimeWait →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_ack' : c'.state = .TimeWait → c'.timers.ack = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  apply peerFin_rowMatchesInc_arm (hunack_le := hunack'.2)
    (hack_arm := fun htw hne => by
      rcases htimer_ack' htw with hsame | hpos
      · rw [hsame] at hne
        exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
      · exact hpos) <;> assumption

theorem peerFin_ecn_hold_clock {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hHoldClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow_le : c.now.val ≤ s'.clock.val)
    (hnow' : c'.now = c.now) (hrhi : c'.rtt.rto.val ≤ 60000)
    (hecn_hold : c'.state ≠ .TimeWait → c'.ecn.timer_hold = c2.ecn.timer_hold)
    (hrt_eq : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit) :
    EcnHoldClock c' s'.clock := by
  by_cases htw : c'.state = .TimeWait
  · exact EcnHoldClock.of_time_wait htw
  · have hft : HasFourTuple c.state := open_data_has_four_tuple hst
    have hntw0 : c.state ≠ .TimeWait := by
      intro waiting
      exact (show IsOpenDataState .TimeWait from waiting ▸ hst)
    have o_rhi : c.rtt.rto.val ≤ 60000 :=
      ((hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have huna_lim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨ack, step', c2', hstep', hlift', hout, hin2⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      by_contra hn; cases (hout (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnow2, -⟩ := hin2 hrange
    obtain ⟨_, hst2, -⟩ := open_data_ack_go_fields hst (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift' hrange hgo
    have hc2_ne : c2.state ≠ .Closed ∧ c2.state ≠ .TimeWait := by
      rcases TcpLayerTopDataArriveDueKeep.open_cases hst with h0 | h0 | h0 | h0 <;> rw [h0] at hst2
      · simp [hst2]
      · have finWait (acked : Prop) [Decidable acked] :
            (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .Closed ∧
            (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .TimeWait := by
          by_cases h : acked <;> simp [h]
        rw [hst2]
        exact finWait _
      · simp [hst2]
      · simp [hst2]
    obtain ⟨step2, c2'', hstep2, hold2⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift' hrange env.state env.cold env.send_buf
        env.sacked env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hstep2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep2)
    have hsource : TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
      have actual := hold2 hc2_ne.1 hc2_ne.2
      unfold TcpLayerTopCloseArriveAckSpec.AckHoldSource
      rw [htk.rtt, hnow'.trans hnow2.symm, hrt_eq htw, hecn_hold htw]
      exact actual
    exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host hsource hHoldClock hft hntw0 o_rhi hrhi
      hclk hnow_le (by rw [hnow']; exact hnow_le)

/-- **The retransmission timer of the processed open-data row with data outstanding**
(`unacked_retransmit_armed`, RFC 6298 section 5.1: while data is outstanding the timer runs),
outside TIME-WAIT. On an ACK of new data short of SND.MAX the ACK check leaves the timer armed
(`AckRtoArmed`, RFC 6298 section 5.3), which the host clock reads through the old row's
`EcnHoldClock` (`ack_rto_armed_at_host`). On an ACK of nothing new SND.UNA and SND.MAX are the
old row's, whose `DueInv` clause gives a running timer, the clock past the RTO or a queued FIN;
the ACK check keeps the timer or arms it at now plus the RTO (`handle_ece`, RFC 3168 section
6.1.2), keeps the estimator and the FIN, and never clears the timer hold (`same_ack_ecn_walk`,
`same_ack_handle_ece`, `duplicate_ecn`). The receive tail keeps the timer, the estimator, the
hold and the send record, and raises `owes`. -/
theorem peerFin_retransmit_armed {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hHoldClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow_le : c.now.val ≤ s'.clock.val)
    (howes' : c'.owes = true)
    (hecn_hold : c'.state ≠ .TimeWait → c'.ecn.timer_hold = c2.ecn.timer_hold)
    (hrt_eq : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit) :
    c'.state ≠ .TimeWait → c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
  intro hntw hlt
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hntw0 : c.state ≠ .TimeWait := (open_data_state_ne hst).2.1
  have hnl : c.state ≠ .Listen := (open_data_state_ne hst).2.2.1
  have hcl : c.state ≠ .Closing := fun h => by simp [IsOpenDataState, h] at hst
  have hla : c.state ≠ .LastAck := fun h => by simp [IsOpenDataState, h] at hst
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have o_rhi : c.rtt.rto.val ≤ 60000 :=
    ((hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have huna_lim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, step', c2', hstep', hlift', hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, a_max, -, -, -, a_now, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfa⟩ := hin2 hrange
  obtain ⟨_, hst2, -⟩ := open_data_ack_go_fields hst (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hlift' hrange hgo
  have hc2_ne : c2.state ≠ .Closed ∧ c2.state ≠ .TimeWait := by
    rcases TcpLayerTopDataArriveDueKeep.open_cases hst with h0 | h0 | h0 | h0 <;> rw [h0] at hst2
    · simp [hst2]
    · have finWait (acked : Prop) [Decidable acked] :
          (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .Closed ∧
          (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .TimeWait := by
        by_cases h : acked <;> simp [h]
      rw [hst2]
      exact finWait _
    · simp [hst2]
    · simp [hst2]
  have k_send : c'.send = c2.send := htk.send
  have k_rtt : c'.rtt = c2.rtt := htk.rtt
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := hrt_eq hntw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := hecn_hold hntw
  have hready' : RowReadyOrDeferred c' := Or.inl howes'
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax hc2_ne.1 hc2_ne.2)
        hHoldClock hft hntw0 o_rhi hclk hnow_le (by rw [a_now]; exact hnow_le) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    have e_una : c'.send.una = c.send.una := by rw [k_send, a_una]; simp [hadv]
    have e_max : c'.send.max = c.send.max := by rw [k_send]; exact a_max
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    -- SND.UNA does not move, so the FIN is kept in every state
    have hfin2 : c2.send.fin = c.send.fin := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa.1 h).2.2.2.2.2.1) (fun h => ?_)
      by_cases hfw1 : c.state = .FinWait1
      · exact ((hfa.2 h).1 hfw1).2.2.2.2.2.2.1
      · exact ((hfa.2 h).2.2.2 hfw1 hcl hla).2.2.2.2.2.1
    -- the estimator kept, the timer kept or armed at now plus the RTO
    have hkr : c2.rtt = c.rtt ∧ (c2.timers.retransmit = c.timers.retransmit ∨
        c2.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) := by
      by_cases hfw1 : c.state = .FinWait1
      · obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift' hrange env.state env.cold
            env.send_buf env.sacked env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim
            env.send_shift env.cong env.rtt_valid env.rtt_bounded hfl'
        rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
        obtain ⟨hrtt, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
        have hcr : c2.rtt = r.rtt ∧ c2.timers.retransmit = r.timers.retransmit := by
          refine bool_cases (b := match c.send.fin with
            | .Sent at' =>
              decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
            | _ => false) (fun h => by rw [(r_after.1 h).2]; exact ⟨rfl, rfl⟩) (fun h => ?_)
          obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h hfw1
          cases hri : r.idle with
          | Off => rw [hfw_off hri]; exact ⟨rfl, rfl⟩
          | On =>
            obtain ⟨idl, w, e, -, -⟩ := hfw_on hri
            rw [e]; exact ⟨rfl, rfl⟩
        exact ⟨hcr.1.trans hrtt, by rw [hcr.2]; exact hrt⟩
      · obtain ⟨hrtt, -, -, ⟨hrt, -⟩, -⟩ := hsame hfw1 hcl hla hrange hadv
        exact ⟨hrtt, hrt⟩
    -- the timer hold is never cleared
    have hkeep : c.ecn.timer_hold = true → c2.ecn.timer_hold = true := by
      intro hh
      obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
          hecev, hcall, hskip, hframe, -, -, -, -, -, hdup0, hnodup0, hk30, -⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk (runsLaw laws) env.sacked
          huna_lim env.cong env.state hgo hlift' hle
      have hk3 := (hk30.imp_left (Or.imp_left And.left)).resolve_right (fun h => hc2_ne.2 h.2)
      obtain ⟨fmss, -, -, -, -, -, -⟩ := hframe
      obtain ⟨-, -, -, c24, -, -⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (sg := sg) e1ecn e1tim e1cong
          e1una e1max e1fin e1now e1rtt e1iss hecev hcall hskip
      have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
      have h32 : s3.ecn.timer_hold = s2.ecn.timer_hold := by
        by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧
            ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
        · exact (TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 (hdup0 hB.1 hB.2)).2.1
        · have e3 := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
          rw [e3]
      have hc3 : c2.ecn.timer_hold = s3.ecn.timer_hold := by
        rcases hk3 with k | k
        · rw [k.1]
        · rw [k.1]
          unfold TcpLayerArrive.sackEntryEcn
          split <;> rfl
      rw [hc3, h32]
      exact c24 hh
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans hkr.1
    have e_fin : c'.send.fin = c.send.fin := by rw [k_send]; exact hfin2
    have e_hold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun h => by
      rw [k_hold]; exact hkeep h
    rcases hkr.2 with hk | hk
    · rcases hDue.unacked_retransmit_armed at_ c inc hact hlt0 with h | h | h
      · exact Or.inl (by rw [k_rt, hk]; exact h)
      · exact Or.inr (h.of_frame (by rw [e_rtt]) e_hold hclk)
      · exact absurd h hnl
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [k_rt, hk]; exact h)
      · exact Or.inr (Or.inl (by rw [e_rtt]; omega))

/-- The four facts about the receive ring that `peerFin_procRowOk_of_match`
reads (the window shift, the ring's well-formedness, its capacity, and the
open window inside the free room), for a row whose ring is the old row's and
whose RCV.NXT did not move back. -/
theorem peerFin_ring_of_eq {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hbuf : c'.recv_buffer = c.recv_buffer) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val) :
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  obtain ⟨w_rr, -, w_rc, -, -, -, -, -, -, -, -, -, -, -, -, w_four⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_room,
    -⟩ := w_four hft
  refine ⟨by rw [hbuf]; exact hRows.rx_shift_eq at_ c hslot, by rw [hbuf]; exact w_rr,
    by rw [hbuf]; exact w_rc, ?_⟩
  rw [hedge', hbuf]
  omega

/-- **Unified `ProcRowOk` assembler for open-data peer-`<FIN>` arrivals**:
discharges ALL 34 outer fields of `ProcRowOk` (including `gen_mono`, `cold_mask_sound`, all 28
non-`RowMatchesInc` `slot_wf` conjuncts, all 10 `NotBeforeInv` clauses, all 10 `DueInv` clauses
including `ack_deadline_armed` via `c'.ack_owed = true ∧ c'.owes = true`, `unacked_rto_armed`,
and `pending_report_pullable`, and `from_tw_clear`) given `RowMatchesInc` and the row/timer
readbacks already proved above. -/
theorem peerFin_procRowOk_of_match {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    {emitCwndRed : Bool} {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (_hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    -- Row / timer / recv / match facts already proved per slice:
    (hgen : c'.generation = c.generation)
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hack_owed' : c'.ack_owed = true) (howes' : c'.owes = true)
    (hcms' : ColdMaskSound c')
    (hclose : c'.reports.close = c.reports.close)
    (hring' : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)
    (hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length)
    (hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))))
    (hirs' : c'.recv.irs = c.recv.irs) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val) (hnext_le : c'.recv.next.val ≤ c.recv.edge.val)
    (had_eq : c'.ack_delay_ms = c2.ack_delay_ms) (hch_eq : c'.challenge = c2.challenge)
    (hsum_eq : c'.tx_base_sum = c2.tx_base_sum) (hlen_eq : c'.tx_max_len = c2.tx_max_len)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val)
    (hsyn_una : HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨ c'.state = .Closing))
    (hrto_fl : c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val)
    (hpers_fl : c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val)
    (hpers_w : PersistWake s'.clock c')
    (htw_ex : let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      c'.state = .TimeWait →
        c'.timers.time_wait.val =
          min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.incarnation.tw_at_far =
          decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val))
    (htw_only : c'.state ≠ .TimeWait → c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false)
    (hut_v : c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val)))
    (hidle_pos : c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val)
    (hidle_ex : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c'))
    (hwake_eq : c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))))
    (hftw : c'.reopen.from_tw = false)
    (hkam_wf : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutm_wf : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR))
    (hrlo : 1000 ≤ c'.rtt.rto.val) (hrhi : c'.rtt.rto.val ≤ 60000)
    (hkaf : c'.keep_alive_from.val ≤ c'.now.val) (hus : c'.retrans.una_since.val ≤ c'.now.val)
    (hos : c'.outstanding_since.val ≤ c'.now.val) (hlh : c'.last_heard.val ≤ c'.now.val)
    (hps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val)
    (hmatch' : let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (hrtx : c'.state ≠ .TimeWait → c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    ProcRowOk mem laws config key s' l' at_ c' inc' := by
  intro es rest inc' l'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hft' : HasFourTuple c'.state := by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hncl' : c'.state ≠ .Closed := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnl' : c'.state ≠ .Listen := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnss' : c'.state ≠ .SynSent := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hrid : slotRecordId at_ c' = slotRecordId at_ c := by unfold slotRecordId; rw [hgen]
  have hreadyR : RowReadyOrDeferred c' := Or.inl howes'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w_four⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨o_ci, o_iu, -, -, o_ml, o_fl, -, -, o_ss, o_rs, o_cirs, o_in, _, o_ew, o_es, o_el,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_gen⟩ := w_four hft
  obtain ⟨g_sr, g_sc, g_kc, g_ad, g_ch, g_iss, g_max, g_uge, g_un, g_nm, g_win, g_mw, g_rv, g_rb,
      g_tx, g_cw, g_sb, g_agr, g_ends, -, -, -⟩ :=
    peerFin_slot_rows hRows hslot hst env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨-, f_smb, f_fp⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hst env hgo htk hfin_flight
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, hcfg2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hreset2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr2s2, -, -, -, -, -, -, htso2, -, -, -,
    -, -⟩ := hin2 hrange
  have hrest_log : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    have hr := TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest (slotRecordId at_ c) x.t optRtt
      optUrg optCong emitCwndRed rs
    simpa [rest, es] using hr
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hst) (by rw [hcs_nm]; simp) hmatch0
  refine
    { gen_mono := gen_mono_proc (fun g hg => hRows.gen_mono at_ c g hslot hg) hgen hrest_log
      cold_mask_sound := hcms'
      live_no_reset := fun _ => by rw [htk.reset, hreset2]; exact hRows.live_no_reset at_ c hslot hncl
      live_no_close_report := fun _ => by rw [hclose]; exact hRows.live_no_close_report at_ c hslot hncl
      est_fin_none := fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      est_recv_fin := fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      rx_shift_eq := hring'.1
      retrans_limits_wf := by rw [htk.retrans, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot
      syn_una_iss_sync := hsyn_una
      ts_offset_sync := fun _ => by
        have old := hRows.ts_offset_sync at_ c hslot hft
        have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by rw [htk.send_cold]; exact htso2
        simp only [ets, g_ends]; exact old
      receive_shift_sync := fun _ => by
        have old := hRows.receive_shift_sync at_ c hslot hft
        rw [g_agr]
        rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · simp [IsOpenDataState, h0] at hst
        · simp [IsOpenDataState, h0] at hst
      pre_sync_clean := ⟨fun h => absurd h hncl', fun h => absurd h hnl', fun h => absurd h hnss'⟩
      send_max_le_buf := fun _ => f_smb
      slot_wf := ⟨hring'.2.1, g_sr,
        hring'.2.2.1, g_sc, hearly_cap, g_kc, g_sb, hearly_runs,
        g_ad, g_ch, hkam_wf, hutm_wf, hidle_iff,
        fun h => absurd h hncl', fun h => absurd h hnl',
        fun _ => ⟨by rw [g_iss]; exact o_ci,
          by have := congrArg UScalar.val g_iss; omega,
          g_un, g_nm, by rw [g_max]; exact o_ml,
          by have := congrArg UScalar.val g_max; omega,
          g_win, g_mw, by rw [g_agr]; exact o_ss, by rw [g_agr]; exact o_rs,
          by rw [hirs']; exact o_cirs, by rw [hirs']; omega,
          by rw [hedge']; exact hnext_le, by rw [hedge']; omega,
          by rw [hedge', g_agr]; omega, by rw [hedge']; exact o_el,
          g_rv, g_rb, hrlo, hrhi, hkaf, hus, hos, hlh, g_tx, g_cw, f_fp,
          hring'.2.2.2, hps,
          by rw [hrid]; exact hmatch', by rw [hgen]; exact o_gen⟩⟩
      rto_floor := hrto_fl
      persist_floor := hpers_fl
      persist_at_una := hpers_w
      time_wait_exact := htw_ex
      time_wait_only := htw_only
      user_timeout_valid := hut_v
      idle_positive_and_eligible := hidle_pos
      idle_deadlines_exact := hidle_ex
      rtt_min_floor := by rw [htk.rtt_config, hcfg2]; exact hNB.rtt_min_floor at_ c hslot
      timers_wake_eq := hwake_eq
      owed_conn_replies := fun _ => hreadyR
      active_open_syn_due := fun h => absurd h hnss'
      ack_deadline_armed := fun _ _ _ _ _ => ⟨hncl', hnl', hnss', Or.inl ⟨hack_owed', howes'⟩⟩
      unacked_rto_armed := fun t0 ht0 =>
        ⟨una_lt_max_of_earliest (lwB := bufLaw laws) (lwE := runsLaw laws)
          (l := l') (nm := slotRecordId at_ c) hmatch'.snd_sync hft' (by rw [g_iss, g_max]; exact hiss_max)
          (le_trans g_un g_nm) ht0, Or.inl hreadyR⟩
      unacked_retransmit_armed := fun hlt => by
        by_cases htw : c'.state = .TimeWait
        · have e := congrArg UScalar.val (hmatch'.tw_una_max htw)
          omega
        · exact (hrtx htw hlt).imp_right Or.inl
      zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl hreadyR, fun _ => Or.inl hreadyR⟩
      fin_queued_progress := fun _ => Or.inl hreadyR
      fin_queued_ready := fun _ _ _ _ => hreadyR
      unsent_progress := fun _ _ _ _ => Or.inl hreadyR
      pending_reset_tracked := fun _ => howes'
      pending_report_pullable := fun h => absurd hmatch'.no_pending_obl h
      from_tw_clear := hftw
      ecn_hold_clock := hecn_hold_clock }

end Infrastructure

#print axioms peerFin_rowMatchesInc

#print axioms peerFin_procRowOk_of_match

end TcpLayerTopCloseArrivePeerFinResidual
