import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A successful native SACK check changes the row exactly when the recovery
point permits a new episode and the first outstanding octet is lost. -/
theorem enter_sack_recovery_outcome (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (uncovered : TcpProtoSpec.SackRecovery.sacked
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len) row.send.una.val = false)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    (next ≠ row ↔ row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧ row.send.una.val < row.send.max.val ∧
      TcpLayerScoreboard.isLostKept
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.sacked.dropped.val row.congestion.mss.val row.send.una.val = true) ∧
    (next ≠ row → next.congestion.recovery = .Fast ∧ next.resend = .First) := by
  obtain ⟨out, edge, edgeRun, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at edgeRun
  have lost := (TcpLayerScoreboard.lost_edge_kept (lwE.view row.sacked.rows)
    row.sacked.len row.congestion.mss row.sacked.dropped edge edgeRun board.apart) row.send.una.val uncovered
  let stopsHere := row.congestion.recovery ≠ .None ∨
    row.send.una.val - 1 < row.congestion.recover.val ∨
    row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val
  have guard : ¬ stopsHere ↔ row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧ row.send.una.val < row.send.max.val ∧
      TcpLayerScoreboard.isLostKept
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.sacked.dropped.val row.congestion.mss.val row.send.una.val = true := by
    simp only [stopsHere, not_or, not_ne_iff, not_lt, not_le, lost]
  refine ⟨?_, fun changed => ?_⟩
  · constructor
    · exact fun changed => guard.mp fun stop => changed (stops stop)
    · intro allowed eq
      have go := guard.mpr allowed
      have fast := (enters go).recovery
      rw [eq, allowed.1] at fast
      cases fast
  · have go : ¬ stopsHere := fun stop => changed (stops stop)
    exact ⟨(enters go).recovery, (enters go).resend⟩

/-- **The episode budget of a SACK recovery entry** (RFC 6675 section 5 entering loss
recovery, RFC 5681 section 4.3 "half the number of outstanding segments"): when the native
SACK check enters recovery, a budget above one segment is at most half the row's data flight
(SND.MAX - SND.UNA without the SYN and FIN octets) in `largest_flight_segment` units, rounded
up, and `largest_flight_segment` is positive. Read from `enter_sack_recovery_total`. -/
theorem enter_sack_recovery_budget (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (changed : next ≠ row) :
    1 < next.send_cold.ep_seg_budget.val →
      0 < row.send_cold.largest_flight_segment.val ∧
      next.send_cold.ep_seg_budget.val ≤ max ((((row.send.max.val - row.send.una.val) -
        (recoverySynLen row row.send.una row.send.max +
          recoveryFinLen row row.send.una row.send.max) +
        row.send_cold.largest_flight_segment.val - 1) /
          row.send_cold.largest_flight_segment.val) / 2) 1 := by
  obtain ⟨out, edge, _, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  have allowed : ¬ (row.congestion.recovery ≠ .None ∨
      row.send.una.val - 1 < row.congestion.recover.val ∨
      row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val) :=
    fun blocked => changed (stops blocked)
  exact (enters allowed).episode_budget

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.enter_sack_recovery_budget

end TcpLayerTopCloseArriveUnaSpec
