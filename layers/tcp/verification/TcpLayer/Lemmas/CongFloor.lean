import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Seq.Min64

/-! # Lower bounds of cwnd and ssthresh (`TcpLayerTopCongFloor`)

The congestion steps keep ssthresh at least SMSS and cwnd at least SMSS outside fast recovery
(`TcpLayerTopRowReads.CwndFloor`): the lemmas here give those lower bounds per step, beside the
upper bounds of `RowReads.cwnd_le_largest`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCongFloor

/-- `open_ack` does not lower cwnd below its value when that is within the largest window,
and keeps SMSS and ssthresh. -/
theorem open_ack_floor {c c' : congestion.Congestion} {bytes una next : U64}
    (h : congestion.open_ack c bytes una next = ok c') (hle : c.cwnd.val ≤ 1073725440) :
    c.cwnd.val ≤ c'.cwnd.val ∧ c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss ∧
      c'.recovery = congestion.Recovery.None := by
  obtain ⟨d, hd, hm, -, -, hs, -, hr⟩ := TcpLayerTopCloseArriveCcSpec.open_ack_total_spec c bytes una next
  rw [hd] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  refine ⟨?_, hs, hm, hr⟩
  obtain ⟨lw, hlw, hlwv⟩ := TcpLayerTopDataCong.largest_window_spec
  unfold congestion.open_ack at hd
  split_ifs at hd
  all_goals first
    | (rw [← TcpLayerArrive.ok_inj hd])
    | (obtain ⟨i, hi, hd⟩ := TcpLayerArrive.bind_ok_inv hd
       obtain ⟨i1, hi1, hd⟩ := TcpLayerArrive.bind_ok_inv hd
       obtain ⟨i2, hi2, hd⟩ := TcpLayerArrive.bind_ok_inv hd
       obtain ⟨i3, hi3, hd⟩ := TcpLayerArrive.bind_ok_inv hd
       rw [← TcpLayerArrive.ok_inj hd]
       rw [hlw] at hi2
       obtain rfl := TcpLayerArrive.ok_inj hi2
       simp only [lift] at hi1
       obtain rfl := TcpLayerArrive.ok_inj hi1
       have e3 := TcpEffect.min64_val hi3
       rw [core.num.U64.saturating_add_val_eq, hlwv] at e3
       show c.cwnd.val ≤ i3.val
       have hmax : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
       omega)

/-- A timeout keeps ssthresh at least SMSS and leaves cwnd at least SMSS: one SMSS, or, for a
zero-window probe timeout, the cwnd it had, which is at least SMSS outside fast recovery and,
in fast recovery, at the probe (`rtoProbe` there means only the probe at SND.UNA is out). -/
theorem backoff_floor {B E : Type} {row : conn.Conn B E} {after : congestion.Congestion}
    (h : TcpLayerTopTimersTickRtoShape.CongestionBackoff row after)
    (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val)
    (cw : row.congestion.recovery ≠ .Fast ∨ row.retrans.probe_at = row.send.una →
      row.congestion.mss.val ≤ row.congestion.cwnd.val)
    (fastOut : row.congestion.recovery = .Fast → row.send.una.val < row.send.max.val) :
    after.mss.val ≤ after.ssthresh.val ∧ after.mss.val ≤ after.cwnd.val := by
  dsimp only [TcpLayerTopTimersTickRtoShape.CongestionBackoff] at h
  obtain ⟨hm, -, -, -, -, hz, hnz⟩ := h
  rw [hm]
  cases hzwp : TcpLayerTopTimersTickRtoShape.rtoProbe row
  · obtain ⟨hc, hs⟩ := hnz hzwp
    refine ⟨?_, by rw [hc]⟩
    rw [hs]
    split
    · exact ss
    · cases row.settings.algorithm <;>
        simp only [TcpProtoSpec.lossThresholdFor, TcpProtoSpec.lossThreshold, ↓reduceIte, Bool.false_eq_true] <;> omega
  · obtain ⟨hc, hs⟩ := hz hzwp
    rw [hc, hs]
    refine ⟨ss, cw ?_⟩
    by_cases hf : row.congestion.recovery = .Fast
    · right
      have lt := fastOut hf
      unfold TcpLayerTopTimersTickRtoShape.rtoProbe at hzwp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzwp
      have nb := hzwp.2
      unfold TcpLayerTier1.flightBeyondProbe TcpLayerTier1.probeOctets at nb
      by_contra hne
      simp only [hne, ↓reduceIte] at nb
      have nb' : ¬ (0 < row.send.max.val - row.send.una.val) := by simpa using nb
      omega
    · exact Or.inl hf

/-- In fast recovery something is outstanding: SND.UNA is at most `recover` (`fast_una_le`) and
`recover` is below SND.MAX (`newreno_sync`). -/
theorem fast_una_lt_max {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rec : TcpLayerTopRowRecovery.RowRecovery row inc) (rd : TcpLayerTopRowReads.RowReads row inc)
    (four : HasFourTuple row.state) (hiss : row.send.iss.val < row.send.max.val) :
    row.congestion.recovery = .Fast → row.send.una.val < row.send.max.val := by
  intro hf
  have hle := rd.fast_una_le four hf
  obtain ⟨hs, hn⟩ := rec.newreno_sync four hiss
  cases h : TcpProtoSpec.newRenoRecoveryEnd inc.agreed (TcpProtoSpec.entries inc.log) with
  | none => have := hn h; omega
  | some e =>
    rcases (hs e h).2.2 with lt | ⟨_, _, nf⟩
    · omega
    · exact absurd hf nf

end TcpLayerTopCongFloor

#print axioms TcpLayerTopCongFloor.open_ack_floor
#print axioms TcpLayerTopCongFloor.backoff_floor
#print axioms TcpLayerTopCongFloor.fast_una_lt_max
