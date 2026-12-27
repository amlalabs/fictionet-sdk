import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.FastGate
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.AckStage.SackCount
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Text.Gate
import TcpLayer.Lemmas.Arrive.Text.Iw
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Ack.SameAckSackEntryLog
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Rows
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.CwndBnd.Row
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The loss-recovery record of the processed SYN-RECEIVED row (route 1)

`goRowRecovery`: `TcpLayerTopRowsInvPlusArriveSynRecvGoRows.GoRowRecovery`. Before the ACK
SND.UNA = ISS and SND.MAX = ISS + 1; after it SND.UNA = SND.MAX (RFC 9293 section 3.10.7.4).

* `synRecv_go_recovery_native`: the ACK stage and the receive tail keep the hand-off marker,
  the timer-resent end and `last_send`, leave the retransmission timer off unless the ECN
  timer hold keeps it (RFC 6298 section 5.2), and leave the probe clock off on a zero window
  (RFC 9293 section 3.8.6.1; `accept_ack_idle_far`).
* NewReno, Limited Transmit, the RTO origin and RecoveryPoint: an ACK of new data
  (`TcpLayerTopRowRecoveryAck.adv_syncs`; `recover` kept, `SynRecvGoCongNative.recover`).
* With nothing outstanding Karn's range, the flight cover and the timer-resent range are
  empty, the deferred origin clears (no hand-off waited: data was in flight), and the
  timeout bit clears with the ACK of new data.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecvGoRows

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

/-- The ECN setting of an old SYN,ACK keeps the mask bits of Limited Transmit and the initial
window. -/
theorem settled_bits {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {p c5 : conn.Conn B E} {sg : arrive.Seg}
    {syn : Bool} (synAck : TcpEffect.GoSynAckEcn iR iM eR eM p sg syn c5) :
    TcpLayerTopAckStageGate.limBit c5 = TcpLayerTopAckStageGate.limBit p ∧
      TcpLayerTopArriveTextIw.iwBit c5 = TcpLayerTopArriveTextIw.iwBit p := by
  cases syn with
  | true =>
    obtain ⟨_, settle, refresh⟩ := synAck
    obtain ⟨_, _, _, _, rfl⟩ := (TcpEffect.syn_ack_ecn_effect iR iM eR eM _ _ _).mp settle
    obtain ⟨_, -, limited⟩ := TcpLayerTopAckStageGate.refresh_gate iR iM eR eM _ _ refresh
    obtain ⟨_, -, initial⟩ := TcpLayerTopAckStageGate.refresh_gate_iw iR iM eR eM _ _ refresh
    exact ⟨limited, initial⟩
  | false =>
    obtain rfl : c5 = p := synAck
    exact ⟨rfl, rfl⟩

/-- **What the processed SYN-RECEIVED row keeps of the loss-recovery state** (see the module
comment). -/
theorem synRecv_go_recovery_native {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (ownFin : seg.header.flags.fin = true → c.send.fin = .None ∨ c.send.fin = .Queued)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (oldN : c.send.next ≠ c.send.max → c.congestion.recover.val + 1 = c.send.max.val)
    (oldL : TcpLayerTopAckStageGate.LimitedMask c)
    (notFast0 : c.congestion.recovery ≠ .Fast) (notFast' : c'.congestion.recovery ≠ .Fast)
    (max' : c'.send.max = c.send.max) :
    c'.retrans.first_handoff = c.retrans.first_handoff ∧
    c'.send_cold.timer_resent = c.send_cold.timer_resent ∧
    c'.incarnation.last_send = c.incarnation.last_send ∧
    (c'.ecn.timer_hold = false → c'.timers.retransmit = seq.FAR) ∧
    TcpLayerTopAckStageGate.LimitedMask c' ∧
    c'.send_cold.limited_credit = 0#u8 ∧
    (HasFourTuple c'.state → TcpLayerTopAckStageGate.iwBit c' = conn.COLD_IW.val) ∧
    (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR) ∧
    (c.ecn.timer_hold = false → c'.ecn.timer_hold = false) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨handoffK, resentK, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hgo
  -- The ACK check: an advancing ACK, through `synAckedRow`.
  obtain ⟨ack, hackL, hout, hle, -⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have ackInside : TcpEffect.AckInside c ack := by
    by_contra outside
    have := hout outside
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle ackInside (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, cmLim, mask, hacc⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_accept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at recvLimit; exact recvLimit) shift ack hackL hin2
      advancing
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  -- SND.UNA = ISS and SND.MAX <= ISS + 1: the ACK is at SND.MAX
  have hfull : ack.val = opened.send.max.val := by
    have := congrArg UScalar.val hui
    change ack.val = c.send.max.val
    change c.send.una.val < ack.val at advancing
    change ack.val ≤ c.send.max.val at hin2
    omega
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  have state6 : opened.state = .Established ∨ opened.state = .FinWait1 ∨ opened.state = .FinWait2 ∨
      opened.state = .CloseWait ∨ opened.state = .Closing ∨ opened.state = .LastAck := by
    rcases openedState with e | f
    · exact Or.inl e
    · exact Or.inr (Or.inl f)
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  subst sameNext
  have inRangeFacts := core
  have hrecv2 := inRangeFacts.recv_kept
  have hls2 := inRangeFacts.last_send_kept
  -- a full ACK without the ECN timer hold leaves the retransmission timer off, and an ACK
  -- leaving a zero window clears the probe clock
  obtain ⟨zero2, far2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_idle_far
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight hgo'
  have far2 : c2.ecn.timer_hold = false → c2.timers.retransmit = seq.FAR :=
    far2' advancing (UScalar.eq_of_val_eq hfull)
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, st5, -, -, -, -, keep, -, -, h6, -,
      hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack ownFin hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [hrecv2]; exact recvLimit
  obtain ⟨shape5, -, ecn5, h5rt, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2) hlim2 hc3 hc4a hc4b hc5a hc5b settled
  have k6 := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame keep.frame
  obtain ⟨send5, cong5, cold5, retrans5, lastSend5⟩ : c5.send = c2.send ∧
      c5.congestion = c2.congestion ∧ c5.send_cold = c2.send_cold ∧ c5.retrans = c2.retrans ∧
      c5.incarnation.last_send = c2.incarnation.last_send := by
    rw [shape5]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- The budget gate's Limited Transmit clause across the ACK stage (`AckSackStage.gate`) and
  -- the receive tail (`pre_text_bit`, `arrive_text_bit`).
  obtain ⟨stepS, cS, r, ⟨runS, rState, -⟩, afterS, ⟨stage, -⟩, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_core
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨stepEq, cEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans runS))
  subst stepEq
  subst cEq
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 afterS
  have oldRow : TcpLayerTopAckStageFastGate.GateRow opened :=
    { recover_end := oldN, limited := fun hc => by
        change cm.val &&& conn.COLD_LIMITED.val ≠ 0
        rw [cmLim]; exact oldL hc,
      fast := fun f => absurd f notFast0 }
  have unaPos : 0 < opened.send.una.val := by
    have : 0 < seq.CYCLE.val := by rewrite [seq.CYCLE_eq]; decide
    change 0 < c.send.una.val
    omega
  have rowMax : r.send.max = opened.send.max := by
    rw [← go.send]
    have m := max'
    rw [hc'] at m
    change c6.send.max = c.send.max at m
    rw [k6.send, send5] at m
    exact m
  have rNotFast : r.congestion.recovery ≠ .Fast := by
    rw [← go.congestion]
    intro h
    apply notFast'
    rw [hc']
    change c6.congestion.recovery = .Fast
    rw [k6.cong, cong5]
    exact h
  obtain ⟨rowGate, -, gZero, gIw⟩ := TcpLayerTopAckStageFastGate.AckSackStage.gate _ _ _ _ stage oldRow unaPos
    (unaNxt.trans nxtMax) hin2 congestion.1 rowMax (fun _ f _ => absurd f rNotFast)
    (fun f => absurd f notFast0)
  have lm2 : TcpLayerTopAckStageGate.LimitedMask c2 := fun hc => by
    have e : TcpLayerTopAckStageGate.limBit c2 = TcpLayerTopAckStageGate.limBit r := by
      unfold TcpLayerTopAckStageGate.limBit; rw [go.mask]
    rw [e]
    exact rowGate.limited (by rw [← go.send_cold]; exact hc)
  obtain ⟨settledLimited, settledInitial⟩ := settled_bits settled
  have bit5 := settledLimited.trans (TcpLayerTopArriveTextGate.pre_text_bit mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst hc3 hc4a hc4b hc5a hc5b).1
  have notSr5 : c5.incarnation.state ≠ .SynReceived := by
    change c5.state ≠ .SynReceived
    rw [st5]
    rcases go.state with e | e | e <;> rw [e]
    · rw [rState]
      intro h
      rcases openedState with e' | e' <;> have := h.symm.trans e' <;> cases this
    · intro h; cases h
    · intro h; cases h
  have bit6 := TcpLayerTopArriveTextGate.arrive_text_bit mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c5 c6 (TcpLayerOldSyn.textSeg sg) bytes notSr5 h6
  have lmC : TcpLayerTopAckStageGate.LimitedMask c' := fun hc => by
    have e : c'.send_cold = c2.send_cold := by
      rw [hc']
      show c6.send_cold = _
      rw [k6.cold, cold5]
    have b : TcpLayerTopAckStageGate.limBit c' = TcpLayerTopAckStageGate.limBit c2 := by
      rw [hc']
      show TcpLayerTopAckStageGate.limBit c6 = _
      rw [bit6, bit5]
    rw [b]
    exact lm2 (by rw [← e]; exact hc)
  refine ⟨?_, ?_, ?_, fun hold' => ?_, lmC, ?_, ?_, fun w0 => ?_, fun off => ?_⟩
  · rw [hc']
    show c6.retrans.first_handoff = _
    rw [k6.retrans, retrans5]
    exact handoffK
  · rw [hc']
    show c6.send_cold.timer_resent = _
    rw [k6.cold, cold5]
    exact resentK
  · rw [hc']
    show c6.incarnation.last_send = _
    rw [k6.lastSend, lastSend5]
    exact hls2
  · have h6 : c6.ecn.timer_hold = false := by rw [hc'] at hold'; exact hold'
    have h2 : c2.ecn.timer_hold = false := by rw [k6.hold, ecn5] at h6; exact h6
    rw [hc']
    show c6.timers.retransmit = _
    rw [keep.retransmit, h5rt]
    exact far2 h2
  · rw [hc']
    change c6.send_cold.limited_credit = 0#u8
    rw [k6.cold, cold5, go.send_cold]
    by_contra active
    obtain ⟨_, _, _, _, facts⟩ := stage
    rcases (TcpLayerTopAckStageSackCount.sack_count facts congestion.1 oldRow.limited hin2).credit
      rNotFast (fun off => active (gZero advancing off)) active with ⟨-, left, -⟩ | ⟨still, -⟩
    · have below := left.2
      rw [TcpLayerTopAckStageSackCount.unaAfter,
        ite_eq_left (show opened.send.una.val < ack.val from advancing)] at below
      exact Nat.ne_of_lt below hfull
    · exact still advancing
  · intro live
    have ackInitial : ack.val = opened.send.iss.val + 1 := by
      change ack.val = c.send.iss.val + 1
      have same := congrArg UScalar.val hui
      have finishes : ack.val = c.send.max.val := hfull
      have adv : c.send.una.val < ack.val := advancing
      omega
    have first : TcpLayerTopAckStageGate.iwBit r = conn.COLD_IW.val :=
      gIw advancing ackInitial rNotFast
    have fromAck : TcpLayerTopArriveTextIw.iwBit c2 = conn.COLD_IW.val := by
      change c2.cold_mask.val &&& conn.COLD_IW.val = _
      rw [go.mask]
      exact first
    have atText := (TcpLayerTopArriveTextIw.pre_text_iw
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hc3 hc4a hc4b hc5a hc5b).1
    have liveText : HasFourTuple c6.incarnation.state := by rw [hc'] at live; exact live
    have afterText := TcpLayerTopArriveTextIw.arrive_text_iw _ _ _ _
      c5 c6 (TcpLayerOldSyn.textSeg sg) bytes notSr5 h6 liveText
    rw [hc']
    exact afterText.trans (settledInitial.trans (atText.trans fromAck))
  · have w2 : c2.send.window = 0#u64 := by
      rw [hc'] at w0
      change c6.send.window = _ at w0
      rw [k6.send, send5] at w0
      exact w0
    rw [hc']
    show c6.retrans.probe_since = _
    rw [k6.retrans, retrans5]
    exact zero2 w2
  · have uncut : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := fun cut =>
      TcpLayerTopDataGeneralGoSameAckFields.eceCut_una_ne_iss cut (congrArg UScalar.val hui)
    have h2 := (TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
      (fun hs => (hs state).elim) sendRing wf0.flight.planning.bounds board issCycle maxLimit congestion
      rttConfig rtt (span_of_room span) recvLimit shift
      (by change c.incarnation.state ≠ .TimeWait; rw [state]; intro no; cases no) issUna hgo hackL advancing
      hin2).2.2.2.2.2.2.2.2 fun both => uncut both.1
    rw [hc']
    change c6.ecn.timer_hold = false
    rw [k6.hold, ecn5, h2]
    exact off

#print axioms synRecv_go_recovery_native


/-- **The loss-recovery record of the processed SYN-RECEIVED row.** -/
theorem goRowRecovery : (GoRowRecovery cookieKey deviceMtu) := by
  unfold GoRowRecovery
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc hret hce_eq hbelow hnet_pair htake
    wr hrw hnot env hnc hopen hce'1 hceOn hgen hverd hflags hact hstep hreply hseg
    ceHon q samp rest inc' urg hout
  have hag : inc'.agreed = inc.agreed := hout.agreed (peerSyn_of_synReceived env.phase)
  obtain ⟨past, keeps, timedSlot, hlo, hwnd, hruns, hroomR, hnotB, hgv, hrfin, hnoKept, hbytes,
    ⟨c2a, hgoA⟩, hu1, hmx⟩ :=
    TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecvGo_ctx F hRel hR hRowsPlus hslot hsr
      hcs_nm hm env hgen hverd hflags hact hstep hseg
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have oldRec := hRowsPlus.recovery hslot hlastR
  have oldReads := hRowsPlus.reads hslot hlastR
  have k := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo
    hwnd hruns hroomR hnotB hseg hflags.1 past hflags.2 (fun _ => env.fin) hgv hrfin hnoKept
    hbytes hgoA hgen
  obtain ⟨es, hlog, hes⟩ := hout.burst
  set x := TcpLayerOldSyn.processedRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
    (arrOf srcA dstA segIn seg).arrival ceHon q samp with hx
  have freshR := oldReads.syn_recv_fresh hsr
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
    hseg hflags.1 past hflags.2 hgv hrfin hnoKept hbytes hgoA hgen freshR.not_fast
    freshR.prev_loss_zero env.una_iss (oldReads.synrecv_max hsr)
  have hft' : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨oldGN, oldGS, oldGL, -⟩ := oldRec.fast_gate hft'
  obtain ⟨handoffN, resentN, lastN, farN, limN, creditZero, firstBit, zeroN, heldN⟩ :=
    synRecv_go_recovery_native
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
    hseg hflags.1 past hflags.2 (fun _ => env.fin) hgv hrfin hnoKept hbytes hgoA hgen env.una_iss
    (oldReads.synrecv_max hsr) oldGN oldGL freshR.not_fast cg.not_fast k.max
  obtain ⟨ack, _, _, _, _, _, _, hlift, hadvA, hle, _, _⟩ := id hstep
  have hui : row.send.una.val = row.send.iss.val := congrArg UScalar.val env.una_iss
  have hiss_max : row.send.iss.val < row.send.max.val := by omega
  have hackv : ack.val = row.send.iss.val + 1 := by omega
  have hc'max : c'.send.max.val = row.send.max.val := congrArg UScalar.val k.max
  have hc'iss : c'.send.iss.val = row.send.iss.val := congrArg UScalar.val k.iss
  have hidleV : c'.send.una.val = c'.send.max.val := by omega
  have react : ∀ e ∈ es, TcpLayerTopRowRecovery.Reaction e := fun e he =>
    TcpLayerTopRowRecovery.reaction_of_react (hes e he)
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x segIn.ip]) ++ es := by
    rw [hlog]; simp
  obtain ⟨hissS, huS, hnxtS, -⟩ := hm.snd_sync hft hiss_max
  have hpost := TcpLayerTopDataGeneralGoRttInputs.advancing_post_una (c := row) (x := x)
    hm hft env.send_cycle env.send_iss_una (env.send_una_nxt.trans env.send_nxt_max)
    env.send_max_lim env.send_span hseg.ack rfl hflags.2 hlift hadvA hle
  have hiss0 : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hissS]; rfl
  have hsnd1 := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack inc.agreed
    inc.proto x rfl hflags.2 hiss0
  have hiss' : (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true := by
    rw [hsnd1]; exact hiss0
  have hnxt' : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val := by
    rw [hsnd1]; exact hnxtS
  have hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    rw [hpost.1, show c'.send.una.val = ack.val by omega]
  have hackE : acksNew inc.agreed (proj (entries inc.log)) x = true := hpost.2.1
  -- no loss episode after the ACK: the row is not in fast recovery
  obtain ⟨l', nm', hm'⟩ := TcpLayerTopOpenGoFacts.go_matched hout
  obtain ⟨net', records⟩ := TcpLayerTopOpenGoFacts.go_cong_records hout
  have noEp := TcpLayerTopRowRecoveryAck.noEp_of_cong hm' (TcpLayerTopOpenGoFacts.go_four hout)
    records (fun _ => cg.not_fast)
  have loss := TcpLayerTopRowRecoveryAck.loss_of_noEp (row := row) (row' := c') noEp hag hlog react
  obtain ⟨hnr, hlim, -, hrto⟩ := TcpLayerTopRowRecoveryAck.adv_syncs oldRec (fun _ => hft) hiss0
    huS hu' hnxtS hiss' hnxt' hackE k.una_gt (by omega) env.send_span k.iss k.max cg.recover
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) loss hag hlog react
  -- data was in flight before the ACK, so no hand-off waited, and none waits after it
  have none0 : row.retrans.first_handoff = .None :=
    (oldRec.deferred_origin hft).flight_no_handoff (by omega)
  have hnone' : c'.retrans.first_handoff = .None := handoffN.trans none0
  have outAfter : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      none := by
    apply TcpLayerTopRowsInvPlusClose.earliestOutstanding_none_of_idle
    show (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt
    rw [hu', hnxt', show c'.send.una.val = row.send.max.val by omega]
  have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
      some (UInt32.ofNat row.send.una.val) := by
    have different : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val :=
      TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt (by omega) (by have := env.send_span; omega)
    show earliestOutstanding inc.agreed inc.proto = _
    simp [earliestOutstanding, hissS, huS, hnxtS, different]
  have originNone : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
    rw [hag, hlog', TcpLayerTopOpenGoRowRecords.deferredRtoOrigin_append_reaction _ _ _ react,
      TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq,
      TcpLayerTopRowRecovery.proj_snoc_received, outAfter, before]
    simp
  -- The budget gate: SND.NXT = SND.MAX = SND.UNA after the ACK, SACK agreement and repair kept
  -- (`SynRecvGoKeep`), the Limited Transmit clause (`synRecv_go_recovery_native`), no fast
  -- recovery (`SynRecvGoCongNative.not_fast`).
  have fastGateC : TcpLayerTopRowRecovery.FastGate c' inc' := by
    have four' := TcpLayerTopOpenGoFacts.go_four hout
    have unaNxt' := (hout.ok.slot_wf.connected four').una_le_next
    have nxtMax' := (hout.ok.slot_wf.connected four').next_le_max
    intro _
    refine ⟨fun ne => ?_, fun _ on => ?_, limN, fun f => absurd f cg.not_fast⟩
    · exact absurd (UScalar.eq_of_val_eq (by omega) : c'.send.next = c'.send.max) ne
    · rw [k.repair]
      have on' := on
      rw [k.agreed] at on'
      exact oldGS (by rw [hsr]; intro h; cases h) on'
  have initial : c'.send.una.val = c'.send.iss.val + 1 := by omega
  have idle : c'.send.max = c'.send.una := UScalar.eq_of_val_eq hidleV.symm
  have lostBefore : synLost inc'.proto = synLost inc.proto := by
    change synLost (proj (entries inc'.log)) = synLost inc.proto
    rw [hlog', TcpLayerTopRowRecovery.append_of_snoc TcpLayerTopRowRecovery.Silent
      (fun tr => synLost (proj tr)) TcpLayerTopRowRecovery.synLost_snoc_silent]
    · rw [TcpLayerTopRowRecovery.proj_snoc_received]
      exact (keeps x rfl rfl).1.lost
    · intro e he
      rcases react e he with silent | ⟨_, _, rfl⟩
      · exact silent.silent
      · exact Or.inl rfl
  have window (lost : synLost inc.proto = true) :
      c'.congestion.cwnd.val ≤ c'.congestion.mss.val := by
    rw [cg.mss]
    exact cg.cwnd_le.trans ((oldReads.syn_recv_lost hsr).2 lost)
  have initialCount : TcpLayerTopRowIwCount.IwCount c' inc' := by
    intro live _ _ _ _ _
    refine ⟨?_, initial, ?_, fun lost => ?_⟩
    · change TcpLayerTopAckStageGate.iwBit c' ≠ 0
      rw [firstBit live]
      rewrite [conn.COLD_IW_eq]
      decide
    · rw [TcpLayerTopStreamCwndBndRow.iwSends_eq_zero_of_idle hm' live idle initial]
      exact Nat.zero_le _
    · rw [lostBefore] at lost
      exact ⟨window lost, by rw [cg.recovery_none]; intro impossible; cases impossible⟩
  have flightNew : earliestOutstanding inc'.agreed (proj (entries inc'.log)) = none := by
    unfold earliestOutstanding
    rw [hag, hlog', TcpLayerTopOpenGoRowRecords.sndState_append_reaction _ _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received]
    unfold earliestOutstanding at outAfter
    exact outAfter
  have noWindow : congestionNow (entries inc.log) = none := by
    obtain ⟨_, _, -, trace⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [hcs_nm]; simp)
    have none_ := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established trace.congestion_records
      (TcpLayerTopRowsInvPlusArriveSynRecv.established_false_of_synReceived inc.agreed inc.proto env.phase)
      (entries inc.log).length
    rwa [List.take_length] at none_
  refine TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq hidleV.symm)
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle (Nat.le_of_eq hidleV.symm) hnone'
        flightNew originNone
      iw_count := initialCount
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_zero creditZero
      newreno_sync := hnr, limited_sync := hlim, rto_sync := hrto,
      handoff_sync := fun _ _ => ⟨fun hd => (by rw [hnone'] at hd; cases hd), fun _ => originNone⟩,
      syn_resent_timeout := fun st => ?_,
      karn_unsampled := ?_, rto_est_sync := hout.rto_est, last_send_sync := ?_,
      deferred_origin := fun _ =>
        { unheld_deferred := fun _ _ _ _ armed free => absurd (farN free) armed
          flight_no_handoff := fun h => absurd h (by omega)
          non_live_no_handoff := fun _ => hnone'
          fin_acked_no_handoff := fun _ => hnone'
          syn_prefix_sync := ?_
          idle_probe_sync := fun _ _ hd => by rw [hnone'] at hd; cases hd
          idle_probe_far := fun _ _ hcase => by
            rcases hcase with ⟨w0, -⟩ | atIss
            · exact zeroN w0
            · have := congrArg UScalar.val atIss
              omega },
      timer_start := .of_idle (Nat.le_of_eq hidleV.symm) hnone',
      hold_start := .of_free (fun _ => by
          rw [hag, hlog]
          exact (oldRec.hold_start.counted ⟨hft, by rw [hsr]; nofun⟩).arrival
            (fun _ _ member => (react _ member).not_received _ _ rfl) fun echo =>
              absurd echo (TcpLayerEcnEcho.not_echo_of_no_window noWindow))
        (heldN (oldReads.syn_recv_unheld hsr)) fun put => (nomatch hnone'.symm.trans put),
      una_since_far := fun _ hc _ => ?_,
      resent_sync := ?_, fast_gate := fastGateC, dup_idle := ?_,
      spec_round := fun _ _ _ fast => (cg.not_fast fast).elim }
  · rcases k.live_state with e | e | e | e | e <;> rw [e] at st <;> cases st
  · -- Karn: nothing is outstanding after the ACK; a marker it clears logged its sample
    have nosend : ∀ e ∈ Entry.received x segIn.ip :: es, ∀ z n, e ≠ .sent z n := by
      intro e he z n
      rcases List.mem_cons.mp he with rfl | he
      · intro h; cases h
      · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          intro h <;> cases h
    by_cases act2 : c'.karn.active = true
    · intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨act2, fun y h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega)⟩
    · have cleared : c'.karn.active = false := by simpa using act2
      have stampsEq : c'.agreed.stamps = row.agreed.stamps := by rw [k.agreed]
      by_cases act : row.karn.active = true
      · intro f off
        obtain ⟨_, seqMax, _⟩ := (hm.karn_sync hft).1 act
        obtain ⟨e, he, hsettled⟩ := hout.karn_settle off cleared act (by omega) (by omega) es hlog
        refine TcpLayerTopRowRecovery.karnUnsampled_of_settle (inc := inc)
          (es := .received x segIn.ip :: es) (by rw [hlog]) nosend
          ⟨e, List.mem_cons_of_mem _ he, ?_⟩ f off
        rcases hsettled with ⟨t, r, rfl⟩ | ⟨t, y, rfl⟩
        · exact Or.inl ⟨t, r, rfl⟩
        · exact Or.inr (Or.inl ⟨t, y, rfl⟩)
      · exact TcpLayerTopRowRecovery.karnUnsampled_of_old_idle (flag := hout.own_rebuilt) oldRec.karn_unsampled
          (fun _ => hft) stampsEq (fun _ _ => by simpa using act) hag (by rw [hlog]) nosend
  · refine TcpLayerTopRowRecovery.lastSendLe_of_same oldRec.last_send_sync (fun _ => hft) lastN ?_
    rw [hlog', TcpLayerTopRowRecovery.lastTextSendAt_append_reaction _ _ react]
    unfold TcpLayerTopRowRecovery.lastTextSendAt
    rw [TcpLayerTopRowRecovery.proj_snoc_received, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  · rw [hag, hlog']
    exact TcpLayerTopOpenGoRowRecords.syn_prefix_sync_append_reaction _ _ _ react
      (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received _ _ x segIn.ip
        (oldRec.deferred_origin hft).syn_prefix_sync)
  · rcases hc with h | h
    · exact absurd h (by omega)
    · rw [hnone'] at h; cases h
  · refine TcpLayerTopRowRecovery.ResentSync.of_idle (by omega) ?_
      (fun hm0 => absurd (congrArg UScalar.val hm0) (by omega)) ?_
      (by rw [cg.recovery_none]; intro h; cases h)
    · rw [resentN, k.max]
      have bound := (oldRec.resent_sync hft).2.1
      exact ⟨bound.1.trans (by omega), bound.2⟩
    · rw [hag, hlog']
      refine TcpLayerTopRowRecovery.timerResentPosition_bit_append_reaction inc.agreed 0 _ es react ?_
      rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
      simp [hackE]

  · exact TcpLayerTopRowRecovery.DupIdle.received oldRec.dup_idle (fun _ => hft) huS hnxtS hu' k.max
      (fun hno => by rw [hackE] at hno; cases hno) hag hlog react
#print axioms goRowRecovery

end TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery
