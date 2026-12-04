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
/-! # TcpLayerTopHandshakeSynRecvDuePlus: SavedTwRecords: the R2 return to TIME-WAIT -/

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

/-! ## Section 4: `SavedTwRecords` (R2 return to `TIME-WAIT`) and unsent `TickEcnRelease` -/

/-- The pre-reopen `RowRecords` clauses of a saved `TIME-WAIT` incarnation `sv`
against `prev.log.dropLast` (the clauses not already recorded in `SavedTw` or
`SavedEst`, which supply `sv.state = .TimeWait`, `sv.send.una = sv.send.max`,
`sv.karn.active = false`, and `RtoEst`). -/
structure SavedTwRecords (sv : conn.Incarnation) (prev : Inc Msg) (nowVal : Nat) : Prop where
  probes_zero : sv.probes_unanswered = 0#u8
  no_handoff : sv.retrans.first_handoff = .None
  deferred_none : deferredRtoOrigin prev.agreed (entries prev.log.dropLast) = none
  ecn_off_quiet : sv.agreed.ecn = .Off → sv.ecn.ece_owed = false
  ecn_may_mark : sv.agreed.ecn = .On →
    TcpProtoSpec.ecnMayMark (proj (entries prev.log.dropLast)) = true
  challenge_window : sv.challenge.window_ms.val ≤ nowVal
  challenge_count : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    sv.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf rb k) prev.agreed (entries prev.log.dropLast) sv.challenge.window_ms.val
  probe_seen : sv.retrans.probe_seen = true ↔
    ((withPrefix (proj (entries prev.log.dropLast))).any fun pe => match pe.2 with
      | .sent x => isEffProbe prev.agreed pe.1 x.seg | _ => false) = true
  probe_answered : sv.probe_answered = conn.Answered.Yes → sv.retrans.probe_seen = true
  newreno_sync : sv.send.iss.val < sv.send.max.val →
    (∀ e, newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) = some e →
      e = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.send.una.val ≤ sv.congestion.recover.val + 1 ∧
      (sv.congestion.recover.val + 1 ≤ sv.send.max.val ∨
        (sv.send.una.val = sv.send.max.val ∧ sv.congestion.recover.val = sv.send.una.val ∧
          sv.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) = none →
      sv.congestion.recover.val + 1 < sv.send.una.val)
  limited_sync : established prev.agreed (proj (entries prev.log.dropLast)) = true →
    (lossEpisode prev.agreed (entries prev.log.dropLast)).1 = none →
    dupAcks prev.agreed (entries prev.log.dropLast) < 3 →
    limitedSent prev.agreed (entries prev.log.dropLast) ≤ sv.send_cold.limited_sent.val
  rto_sync : sv.send.iss.val < sv.send.max.val →
    ∀ rp, rtoRecoveryPoint prev.agreed (entries prev.log.dropLast) = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.send.una.val ≤ sv.congestion.recover.val ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val
  last_send_sync : ∀ t0,
    TcpLayerTopRowRecovery.lastTextSendAt (entries prev.log.dropLast) = some t0 →
    t0 ≤ sv.last_send.val
  shift_off : sv.agreed.scaling = .Off → sv.agreed.send_shift.val = 0
  /-- The SACK history of the TIME-WAIT log is empty (SND.UNA = SND.MAX there). -/
  sack_nil : sackedBlocksSinceRto prev.agreed (entries prev.log.dropLast) = []
  syn_prefix : ∀ pre, pre <+: entries prev.log.dropLast → ∀ o,
    deferredRtoOrigin prev.agreed pre = some o → o.syn = !(sndState prev.agreed (proj pre)).synAcked

/-- Every field of `SavedTwRecords` holds at `TIME-WAIT` reopen (`prev = extendLast twInc e`,
`sv = tw.incarnation`, `tw.now.val ≤ nowVal`) directly from the `TIME-WAIT` row's `RowRecords`. -/
theorem savedTwRecords_of_reopen {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {tw : conn.Conn Bf Rn} {twInc : Inc Msg} {e : Ev Msg} {nowVal : Nat}
    (old : RowRecords lwE tw twInc)
    (htw : tw.state = .TimeWait)
    (hunaMax : tw.send.una = tw.send.max)
    (hnow : tw.now.val ≤ nowVal) :
    SavedTwRecords tw.incarnation (TcpLayerTopRecoverable.extendLast twInc e) nowVal := by
  have four : HasFourTuple tw.state := by rw [htw]; trivial
  have hdrop : (TcpLayerTopRecoverable.extendLast twInc e).log.dropLast = twInc.log :=
    extendLast_log_dropLast twInc e
  have hag : (TcpLayerTopRecoverable.extendLast twInc e).agreed = twInc.agreed := rfl
  have hno_hf : tw.retrans.first_handoff = .None := old.2.1.tw_no_handoff htw
  refine
    { probes_zero := old.2.1.tw_probes_zero htw
      no_handoff := hno_hf
      deferred_none := by rw [hag, hdrop]; exact (old.1.handoff_sync four hunaMax).2 hno_hf
      ecn_off_quiet := old.2.1.ecn_off_quiet four
      ecn_may_mark := by
        rw [hdrop]
        exact old.2.1.ecn_may_mark four (by rw [htw]; exact conn.State.noConfusion)
          (by intro syn; rw [htw] at syn; cases syn)
      challenge_window := Nat.le_trans (old.2.1.challenge_sync four).1 hnow
      challenge_count := fun rb k => by
        rw [hag, hdrop]; exact (old.2.1.challenge_sync four).2 rb k
      probe_seen := by
        change tw.retrans.probe_seen = true ↔
          ((withPrefix (proj (entries (TcpLayerTopRecoverable.extendLast twInc e).log.dropLast))).any
            fun pe => match pe.2 with
              | .sent x => isEffProbe (TcpLayerTopRecoverable.extendLast twInc e).agreed pe.1 x.seg
              | _ => false) = true
        rw [hag, hdrop]; exact (old.2.1.probe_sync four).1
      probe_answered := (old.2.1.probe_sync four).2
      newreno_sync := fun hlt => by rw [hag, hdrop]; exact old.1.newreno_sync four hlt
      limited_sync := fun hest hloss hdup => by
        rw [hag, hdrop] at hest hloss hdup ⊢
        exact old.1.limited_sync four hest hloss hdup
      rto_sync := fun hlt rp hrp => by
        rw [hag, hdrop] at hrp; exact old.1.rto_sync four hlt rp hrp
      last_send_sync := fun t0 ht0 => by
        rw [hdrop] at ht0; exact old.1.last_send_sync four t0 ht0
      shift_off := old.2.1.shift_off four (by rw [htw]; exact conn.State.noConfusion)
      syn_prefix := by rw [hag, hdrop]; exact (old.1.deferred_origin four).syn_prefix_sync
      sack_nil := by
        rw [hag, hdrop]
        exact old.2.2.2.hist_nil_of_una_eq_max four (by rw [hunaMax]) }

/-- Derive `SavedTwRecords` directly from `RowsInvPlus`: every clause comes from
`SavedEst.twRecords`. -/
theorem savedTwRecords_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
    (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hslot : SlotSome mem s slot row) (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true) (hsav : row.reopen.saved = some sv)
    (hcs : cs (slotRecordId slot row) = pre ++ [prev, inc]) :
    SavedTwRecords sv prev row.now.val := by
  have base : TcpLayerTopRowsInvPlus.SavedTwRecords sv prev row.now.val :=
    (hRowsPlus.2 slot row hslot).saved.twRecords hsr hftw hsav hcs
  refine
    { probes_zero := base.probes_zero
      no_handoff := base.no_handoff
      deferred_none := base.deferred_none
      ecn_off_quiet := base.ecn_off_quiet
      ecn_may_mark := base.ecn_may_mark
      challenge_window := base.challenge_window
      challenge_count := base.challenge_count
      probe_seen := base.probe_seen
      probe_answered := base.probe_answered
      newreno_sync := base.newreno_sync
      limited_sync := base.limited_sync
      rto_sync := base.rto_sync
      last_send_sync := base.last_send_sync
      syn_prefix := base.syn_prefix
      sack_nil := base.sack_nil
      shift_off := base.shift_off }

#print axioms savedTwRecords_of_reopen

#print axioms savedTwRecords_of_rowsInvPlus

#print axioms TcpLayerTopRowsInvPlusReturns.rowRecords_restore_time_wait

end TcpLayerTopHandshakeSynRecvDuePlus
