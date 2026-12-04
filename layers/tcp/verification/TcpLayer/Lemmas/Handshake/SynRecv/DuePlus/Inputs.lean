import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Restore
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Handshake.SynRecv.Due
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Route
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Close
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Challenge.Wire
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SavedTw
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken
/-! # TcpLayerTopHandshakeSynRecvDuePlus: SynRecvDuePlusInputs and the selected due tick -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowsInvPlusReturns
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-- Named post-tick continuations for `arrive_synRecv_due_sent_plus` over
`TcpTopInvPlus` — eliminating `twStay`, `hco`, `hnc`, and `hchallenge` from
`SynRecvDueInputs`, and handing `TcpTopInvPlus` directly to the post-tick
continuations on `after`. -/
structure SynRecvDuePlusInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputsCs` for any due sent `SYN-RECEIVED` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
    TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now)
  /-- Pre-reopen `SavedTwRecords` for any reopened `SYN-RECEIVED` row (`reopen.from_tw = true`,
  satisfied at `TIME-WAIT` reopen by `savedTwRecords_of_reopen`). -/
  savedTwRecords : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
    (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived →
    row.reopen.from_tw = true → row.reopen.saved = some sv →
    cs (slotRecordId slot row) = pre ++ [prev, inc] →
    SavedTwRecords sv prev row.now.val
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host `after`. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopInvPlus mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  /-- Non-reopen (`reopenTwScope = false`) live `TIME-WAIT` arrival on `after` (`0 < owed_len`
  and `RST = false`), receiving `TcpTopInvPlus` on `after` and the already-discharged
  `offer_timestamps` and `TwStayOpen` (`twStay_of_plus`) callbacks. -/
  twOrdinary : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
    TcpTopInvPlus mem laws config key after l' h →
    TargetsRow mem after b slot current hasFin →
    current.state = .TimeWait →
    TcpLayerTopCloseSpec.isTimeWaitDue current
      (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock) = false →
    ¬ (current.user_timeout_at.val < seq.FAR.val ∧
      current.user_timeout_at.val ≤
        (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock).val) →
    DestinationUnicast b →
    current.incarnation.timers.retransmit = seq.FAR →
    (∀ cs1 inc1, ActiveRowInc mem laws after cs1 l' slot current inc1 →
      current.settings.offer_timestamps =
        tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened) →
    (∀ cs1 inc1 c' rx clk, ActiveRowInc mem laws after cs1 l' slot current inc1 →
      TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx →
      TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx) →
    (∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot)) →
      TcpLayerTopCloseArriveSpec.reopenTwScope current seg = false) →
    ArriveObl mem laws config key after l' h (effNow s now) b
  /-- Open `Outcome.process` arm (taken) for a ticked quiet `SYN-RECEIVED` row over `TcpTopInvPlus`. -/
  hprocTaken : SynRecvProcArmTakenPlus

/-- Adapter constructing `SynRecvDuePlusInputs.twOrdinary` from `arrive_phase3_timeWait`
using the already-discharged `TwStayOpen` (`twStay_of_plus`, zero `twStay` premise) and
`RowReads.challenge_sync` from `H_after : TcpTopInvPlus` (zero `twChallenge` premise). -/
theorem twOrdinary_of_twChallenge {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv} {now : U64} :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current
        (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock) = false →
      ¬ (current.user_timeout_at.val < seq.FAR.val ∧
        current.user_timeout_at.val ≤
          (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock).val) →
      DestinationUnicast b →
      current.incarnation.timers.retransmit = seq.FAR →
      (∀ cs1 inc1, ActiveRowInc mem laws after cs1 l' slot current inc1 →
        current.settings.offer_timestamps =
          tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened) →
      (∀ cs1 inc1 c' rx clk, ActiveRowInc mem laws after cs1 l' slot current inc1 →
        TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx →
        TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx) →
      (∀ decoded seg,
        (∃ proto dg src dst net bytes sy,
          b = .Upward (.Transport proto dg) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          network_of src dst = ok (some net) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
          arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
          syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
          Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
            ok (some slot)) →
        TcpLayerTopCloseArriveSpec.reopenTwScope current seg = false) →
      ArriveObl mem laws config key after l' h (effNow s now) b :=
  fun H_after htarg htw hnot_tw hnot_ut hunicast hrtoFar hoffer hstay hord =>
    let ⟨cs1, hR1, hRowsPlus1, hNb1, hDue1⟩ := H_after.witness
    have four : HasFourTuple _ := by rw [htw]; trivial
    TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait mem laws config key (effNow s now) _
      H_after.toRel htarg htw hnot_tw hnot_ut hunicast hrtoFar hoffer
      ⟨cs1, hR1, hRowsPlus1.1, hNb1, hDue1, fun _ hact =>
        ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
          ((hRowsPlus1.reads hact.1 hact.2.2.1).challenge_sync four).2 config.receive_bytes key⟩⟩
      hord hstay

def SelectedSynRecvDueTick {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (condition : conn.Conn Bf Rn → Prop) : Prop :=
  ∀ {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l0 : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn},
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row →
    TcpTopRel mem laws config key s0 l0 h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l0) cs →
    RowsInvPlus mem laws config key s0 cs l0 →
    NotBeforeInv mem laws s0 cs l0 → DueInv mem laws s0 cs l0 →
    s0.clock = effNow s now → SlotSome mem s0 slot row → row.state = .SynReceived →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR) →
    condition row →
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key after (l0 ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l0 ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l0 ++ events) ∧
      NotBeforeInv mem laws after cs' (l0 ++ events) ∧
      DueInv mem laws after cs' (l0 ++ events) ∧
      (tcpHostForm config.receive_bytes key).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l0 events (effNow s now).val
        (effNow s now).val ∧
      SynRecvDueTickOutcome row (effNow s now) closed current ∧
      (row.send.iss.val < row.send.max.val ∨
        (row.send.una = row.send.max ∧ row.retrans.first_handoff = .Deferred)) ∧
      (current.state = .SynReceived → SynRecvProcArmTakenPlus)

#print axioms twOrdinary_of_twChallenge

end TcpLayerTopHandshakeSynRecvDuePlus
