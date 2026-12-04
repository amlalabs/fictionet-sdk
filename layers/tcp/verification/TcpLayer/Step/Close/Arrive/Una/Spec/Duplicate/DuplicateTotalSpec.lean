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
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate.DuplicateTotalCapSpec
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

theorem duplicate_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block newSack : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.incarnation.send.una.val)
    (huna_lt_max : c.incarnation.send.una.val < c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block newSack =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      ecn'.timer_hold = c.incarnation.ecn.timer_hold ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.incarnation.send.una ∧ sc.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cg.mss = c.incarnation.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.settings.algorithm cg.ssthresh.val c.incarnation.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.incarnation.karn.active) := by
  obtain ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged, _, _⟩ :=
    duplicate_total_cap_spec iR iM eR eM lwE c window ece_block newSack hcms hsacked
      huna_lo huna_lt_max hmax_lim hwf
  exact ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_spec

end TcpLayerTopCloseArriveUnaSpec
