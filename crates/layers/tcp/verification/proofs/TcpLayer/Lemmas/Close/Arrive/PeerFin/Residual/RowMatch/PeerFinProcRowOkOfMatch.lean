import TcpLayer.Effect.Arrive.AckTimerStep
import TcpLayer.Inv.TopInv.RtoFloor
import FictionetLayerTcp
import TcpLayer.Lemmas.Frame.Outer.AckWithKeepsBinding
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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvCongSyncSliceFast
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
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
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_held open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseArrivePeerFinResidual: CUBIC sync, RowMatchesInc, ECN hold clock, retransmit armed and ProcRowOk from a match -/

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
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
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
    (hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)))
    (recorded : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)))
    (synEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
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
  have keepEpoch (epoch : TcpLayerCubic.EpochKept c.cc.cubic c2.cc.cubic)
      (window : c2.congestion.cwnd = c.congestion.cwnd) (notFast : c2.congestion.recovery ≠ .Fast) :
      rowCubicSync c' inc' := by
    have cc' : TcpLayerCubic.EpochKept c.cc.cubic c'.cc.cubic := by rw [cc]; exact epoch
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
    obtain ⟨a0, st0, r0, hs0, hl0, hout, hi0, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hs0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
    rw [lifted] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    have ackInside : TcpEffect.AckInside c ack :=
      TcpEffect.AckInside.of_out hout (by intro h; cases h)
    have una2 : c2.send.una = ack := by
      rw [(hi0 ackInside).una_after]; simp [advances]
    have unaC : c'.send.una = ack := by
      rw [show c'.send = c2.send from htk.send]; exact una2
    have sum (fast : c.congestion.recovery = .Fast) :
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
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
      TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched stateOpen
        hgo lifted (Nat.le_of_not_gt advances) c2Active
    rw [epoch] at c2Active
    exact keepEpoch (.of_eq epoch) window (by rw [recovery]; exact (old c2Active).2) four' live' active

/-- The row parts a peer-`<FIN>` arrival may change (`peerFin_rowMatchesInc`): every
part but the clock (kept), the send FIN, ISS and SND.MAX, the Agreed, the ends and
the user settings. -/
def peerFinChanged : List TcpLayerTopFrame.Part :=
  [.state, .bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext,
    .sendWindow, .sendTaken, .sendEdge, .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs,
    .recvFin, .recvBuffer, .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs,
    .recvColdFin, .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent,
    .lastAckSent, .ackOwed, .retransState, .congestion, .cubic, .repair, .timersAck,
    .timersRetransmit, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed,
    .probeAnswered, .probes, .retrySince, .rtt, .karn, .crossing, .resend, .recvColdLast]

/-- The groups of log observers a peer-`<FIN>` arrival keeps: the record names and
the bytes sent (an arrival and its reactions send nothing). -/
def peerFinKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent, .invalidAckAt]

/-- The delayed-ACK timer premise of `peerFin_rowMatchesInc_arm` from the TIME-WAIT row's cleared
timer and an armed timer outside TIME-WAIT over unacknowledged segments. -/
theorem peerFin_ackArm_of_tw {B E : Type} {c' : conn.Conn B E}
    (htw_ack' : c'.state = .TimeWait → c'.timers.ack = seq.FAR)
    (hack_arm : c'.state ≠ .TimeWait → c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) :
    c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val := fun hne => by
  by_cases htw : c'.state = .TimeWait
  · exact absurd (htw_ack' htw) hne
  · exact hack_arm htw hne

theorem peerFin_ecn_hold_clock {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (opened : c'.state ≠ .SynReceived)
    (hHoldClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow_le : c.now.val ≤ s'.clock.val)
    (hnow' : c'.now = c.now) (hrhi : c'.rtt.rto.val ≤ 60000) (hrlo : 1000 ≤ c'.rtt.rto.val)
    (hecn_hold : c'.state ≠ .TimeWait → c'.ecn.timer_hold = c2.ecn.timer_hold)
    (hecn_end : c'.state ≠ .TimeWait → c'.ecn.hold_end = c2.ecn.hold_end)
    (hrt_eq : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit) :
    EcnHoldClock c' s'.clock := by
  by_cases htw : c'.state = .TimeWait
  · exact EcnHoldClock.of_time_wait htw
  · have hft : HasFourTuple c.state := open_data_has_four_tuple hst
    have hntw0 : c.state ≠ .TimeWait := by
      intro waiting
      exact (show IsOpenDataState .TimeWait from waiting ▸ hst)
    have o_rhi : c.rtt.rto.val ≤ 60000 :=
      ((hRows.connected hslot hft)).rto_max
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have huna_lim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨ack, step', c2', hstep', hlift', hout, hin2⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    have hrangeInside : TcpEffect.AckInside c ack :=
      TcpEffect.AckInside.of_out hout (by intro h; cases h)
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      hrangeInside.window_range
    have hnow2 := (hin2 hrangeInside).clock_kept
    have hst2 := (open_data_ack_go_fields hst (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift' hgo).state_after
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
        (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift' hrangeInside env.state env.cold env.send_buf env.flight.planning
        env.sacked env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hstep2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep2)
    have hsource : TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
      have actual := hold2 hc2_ne.1 hc2_ne.2
      exact actual.of_same (hrt_eq htw) (hnow'.trans hnow2.symm) htk.rtt (hecn_hold htw)
        (hecn_end htw)
    exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host hsource hHoldClock hft hntw0 o_rhi hrhi
      ((hRows.connected hslot hft)).rto_min hrlo hclk hnow_le hnow' opened

/-- The four facts about the receive ring that `peerFin_procRowOk_of_match`
reads (the window shift, the ring's well-formedness, its capacity, and the
open window inside the free room), for a row whose ring is the old row's and
whose RCV.NXT did not move back. -/
theorem peerFin_ring_of_eq {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hbuf : c'.recv_buffer = c.recv_buffer) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val) :
    tcpShiftFor c'.recv_buffer.size.val =
        tcpShiftFor (config.receive_bytes (slotRecordId at_ c)).val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      c'.recv_buffer.size.val = (config.receive_bytes (slotRecordId at_ c)).val ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        c'.recv_buffer.size.val - c'.recv_buffer.len.val := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have w_rr := (hRows.slot_wf at_ c hslot).recv_wf (open_data_held hst)
  have w_rc := (hRows.slot_wf at_ c hslot).recv_storage
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_room,
    -⟩ := w_four hft
  refine ⟨by rw [hbuf]; exact hRows.rx_shift_eq at_ c hslot, by rw [hbuf]; exact w_rr,
    by rw [hbuf]; exact w_rc, ?_⟩
  rw [hedge', hbuf]
  omega

/-- **Unified `ProcRowOk` assembler for open-data peer-`<FIN>` arrivals**:
discharges ALL 33 outer fields of `ProcRowOk` (including `cold_mask_sound`, all 28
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
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hring' : tcpShiftFor c'.recv_buffer.size.val =
        tcpShiftFor (config.places (slotRecordId at_ c)).receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      c'.recv_buffer.size.val = (config.places (slotRecordId at_ c)).receive_bytes.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        c'.recv_buffer.size.val - c'.recv_buffer.len.val)
    (hearly_cap : ((runsLaw laws).view c'.early.rows).length = (config.places (slotRecordId at_ c)).early_runs.val)
    (hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (c'.recv_buffer.size.val - c'.recv_buffer.len.val))))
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
        min (t_arm + rtoFloorOf c') seq.FAR.val ≤ c'.timers.retransmit.val)
    (hpers_fl : c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val)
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
      (TcpEffect.undelivered c' = true ∨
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
        c'.user_timeout_at.val = userTimeoutDeadline c') ∧
      KaOwedDue c')
    (hwake_eq : c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))))
    (hftw : c'.reopen.from_tw = false)
    (hkam_wf : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutm_wf : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR))
    (hrlo : 1000 ≤ c'.rtt.rto.val) (hrhi : c'.rtt.rto.val ≤ 60000)
    (hkaf : c'.keep_alive_from.val ≤ c'.now.val) (hus : c'.retrans.una_since.val ≤ c'.now.val)
    (hos : c'.retrans.retry_since.val ≤ c'.now.val) (hlh : c'.last_heard.val ≤ c'.now.val)
    (hps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val)
    (hmatch' : let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (hrtx : c'.state ≠ .TimeWait → c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' := by
  intro es rest inc' l'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hft' : HasFourTuple c'.state := by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hncl' : c'.state ≠ .Closed := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnl' : c'.state ≠ .Listen := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnss' : c'.state ≠ .SynSent := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hrid : slotRecordId at_ c' = slotRecordId at_ c := by unfold slotRecordId; rw [hgen]
  have hreadyR : RowReadyOrDeferred c' := Or.inl howes'
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨o_ci, o_iu, -, -, o_ml, o_fl, -, -, o_ss, o_rs, o_cirs, o_in, _, o_ew, o_es, o_el,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_gen⟩ := w_four hft
  obtain ⟨g_sr, g_sc, g_kc, g_ad, g_ch, g_iss, g_max, g_uge, g_un, g_nm, g_win, g_mw, g_rv, g_rb,
      g_tx, g_cw, g_sb, g_agr, g_ends, -, -, -⟩ :=
    peerFin_slot_rows hRows hslot hst env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨f_fin, f_smb, f_fp, f_end, f_isn⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hst env hgo htk hfin_flight
  have hfrf : finRoom c'.send.fin = finRoom c.send.fin := by rw [f_fin]
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  -- The ACK stage leaves a well-formed flight table (`AcceptAckFlightPost.afterFin`) and the
  -- receive tail keeps it (`FinTailKeep.flight`).
  have hflight' : FlightSlotWf (runsLaw laws) c'.flight c'.send.iss c'.send.una c'.send.max
      c'.send_buffer.len := by
    obtain ⟨_, post, -⟩ := inRangeFacts.flight_stage
    rw [htk.flight, htk.send, htk.send_buffer]
    exact post.afterFin.slot
  have hcfg2 := inRangeFacts.rtt_config_kept
  have hreset2 := inRangeFacts.reset_kept
  have hr2s2 := inRangeFacts.r2_syn_ms_kept
  have htso2 := inRangeFacts.ts_bytes_offset_kept
  have hrest_log : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    have hr := TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest (slotRecordId at_ c) x.t optRtt
      optUrg optCong emitCwndRed rs
    simpa [rest, es] using hr
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hst) (by rw [hcs_nm]; simp) hmatch0
  have stored := Stored.of_rings hring'.2.1 g_sr hring'.2.2.1 g_sc hearly_cap g_kc
  refine
    { places := (placesOf_of_rings hring'.2.1 g_sr hring'.2.2.1 g_sc hearly_cap g_kc).trans ((hRows.slot_wf at_ c hslot).stored.held (open_data_held hst)).symm
      toRowClauses := (hRows.rows at_ c hslot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
        .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext,
        .recvEdge, .recvSize, .recvLen, .r2Syn, .ends, .tsOffset, .receiveShift, .scaling,
        .earlyLen, .offerTimestamps, .activeTsOffer, .stamps]
        (by row_same; rw [htk.next_rtt_config, inRangeFacts.next_rtt_config_kept])
        (by
          row_rest
          case coldMaskSound =>
            exact hcms'
          case liveNoReset =>
            exact fun _ => by rw [htk.reset, hreset2]; exact hRows.live_no_reset at_ c hslot hncl
          case liveNoCloseReport =>
            exact fun _ => by rw [hclose]; exact hRows.live_no_close_report at_ c hslot hncl
          case estFinNone =>
            exact fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
          case closedFinNone =>
            exact fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
          case issLt =>
            rw [htk.send, inRangeFacts.iss_kept]; exact hRows.iss_lt at_ c hslot
          case estRecvFin =>
            exact fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
          case rxShiftEq =>
            exact hring'.1
          case retransLimitsWf =>
            rw [htk.retrans, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot
          case synUnaIssSync =>
            exact hsyn_una
          case tsOffsetSync =>
            exact (hRows.ts_offset_sync at_ c hslot).of_stamps (fun _ => hft)
              (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> nofun) g_ends
              (by rw [htk.send_cold]; exact htso2) (by rw [g_agr])
          case receiveShiftSync =>
            exact fun _ => by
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
          case preSyncClean =>
            exact ⟨fun h => absurd h hncl', fun h => absurd h hnl', fun h => absurd h hnss'⟩
          case sendMaxLeBuf =>
            exact fun _ => f_smb)
      slot_wf := {
        recv_ring := hring'.2.1.sized, send_ring := g_sr.sized,
        recv_storage := hring'.2.2.1, send_storage := g_sc,
        stored, sack_board := g_sb, early_runs := hearly_runs,
        ack_delay_le := g_ad, challenge_le := g_ch, keep_alive_ms_ok := hkam_wf,
        user_timeout_ms_ok := hutm_wf,
        keep_alive_intvl_ms_ok := by
          rw [htk.settings, inRangeFacts.settings_kept]
          exact (hRows.slot_wf at_ c hslot).keep_alive_intvl_ms_ok,
        keep_alive_probes_ok := by
          rw [htk.settings, inRangeFacts.settings_kept]
          exact (hRows.slot_wf at_ c hslot).keep_alive_probes_ok,
        idle_off_iff := hidle_iff,
        closed := fun h => absurd h hncl', listener := fun h => absurd h hnl',
        unconnected_empty := .of_live hncl' hnl',
        flight := hflight',
        initial_none := (hRows.slot_wf at_ c hslot).initial_none.of_run
          (by
            rw [htk.send_cold]
            exact TcpLayerOuter.Out.initial (TcpLayerOuter.arrive_Conn_arrive_ack_with_out _ _ _ _ c sg sack sackLen) hgo)
          g_iss (by rw [g_max]),
        deferred_first := by
          obtain ⟨step, -⟩ := TcpEffect.arrive_ack_with_timer hgo (hRows.slot_wf at_ c hslot).sack_board
          exact (hRows.slot_wf at_ c hslot).deferred_first.of_frame (by rw [htk.retrans]; exact step.handoff)
            (by rw [htk.send]; exact step.una) g_max (g_un.trans g_nm),
        connected := fun _ => ⟨by rw [g_iss]; exact o_ci,
          by have := congrArg UScalar.val g_iss; omega,
          g_un, g_nm, by rw [g_max]; exact o_ml,
          ⟨by have := congrArg UScalar.val g_max; have := o_fl.1; omega, by
            have := o_fl.2
            rw [isnRoom_congr f_isn]
            omega⟩,
          g_win, g_mw, by rw [g_agr]; exact o_ss, by rw [g_agr]; exact o_rs,
          by rw [hirs']; exact o_cirs, by rw [hirs']; omega,
          by rw [hedge']; exact hnext_le, by rw [hedge']; omega,
          by rw [hedge', g_agr]; omega, by rw [hedge']; exact o_el,
          g_rv, g_rb, hrlo, hrhi, hkaf, hus, hos, hlh, g_tx, g_cw, f_fp,
          hring'.2.2.2, hps,
          by rw [hrid]; exact hmatch', by rw [hgen]; exact o_gen⟩ }
      rto_floor := hrto_fl
      persist_floor := hpers_fl
      time_wait_exact := htw_ex
      time_wait_only := fun inactive => htw_only inactive.1
      user_timeout_valid := hut_v
      idle_positive_and_eligible := hidle_pos
      idle_deadlines_exact := hidle_ex
      rtt_min_floor := by rw [htk.rtt_config, hcfg2]; exact hNB.rtt_min_floor at_ c hslot
      timers_wake_eq := hwake_eq
      owed_conn_replies := fun _ => Or.inl hreadyR
      active_open_syn_due := fun h => absurd h hnss'
      ack_deadline_armed := fun _ _ _ _ _ => ⟨hncl', hnl', hnss', Or.inl ⟨hack_owed', howes'⟩⟩
      unacked_rto_armed := fun t0 ht0 =>
        ⟨una_lt_max_of_earliest (deviceMtu := deviceMtu) (lwB := bufLaw laws) (lwE := runsLaw laws)
          (l := l') (nm := slotRecordId at_ c) hmatch'.snd_sync hft' (by rw [g_iss, g_max]; exact hiss_max)
          (le_trans g_un g_nm) ht0, Or.inl hreadyR⟩
      unacked_retransmit_armed := fun hlt => by
        by_cases htw : c'.state = .TimeWait
        · have e := congrArg UScalar.val (hmatch'.tw_una_max htw)
          omega
        · exact (hrtx htw hlt).imp_right Or.inl
      fin_queued_progress := fun _ => Or.inl hreadyR
      fin_queued_ready := fun _ _ _ _ => .inl hreadyR
      text_kept := .of_ready hreadyR
      resend_owed := .of_ready hreadyR
      unsent_progress := fun _ _ _ _ => Or.inl hreadyR
      pending_reset_tracked := fun _ => howes'
      pending_report_pullable := fun h => absurd hmatch'.no_pending_obl h
      from_tw_clear := hftw
      ecn_hold_clock := hecn_hold_clock
      fresh_isn := by rcases hst'3 with h0 | h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }

end Infrastructure

#print axioms peerFin_procRowOk_of_match

end TcpLayerTopCloseArrivePeerFinResidual
