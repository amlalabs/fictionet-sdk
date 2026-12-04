import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundIngest

section Native

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopAckStageGate (ep_round_check_reason ep_round_ack_reason)

/-! # TcpLayerTopRoundIngest: why the fast-recovery round's send count goes to zero on an arrival

The native row ends a fast-recovery round (RFC 5681 section 4.3) in `ep_round_check`: at an
ACK that covers the round's last send (`ep_last_seq`), cumulatively (`ep_round_ack`) or by a
SACK block (`ingest_sack_blocks`), no sooner than `ep_min_until`; or, with SACK repair, at or
after `ep_round_until`. Here each of the three steps is read with its reason, and the two
covering reasons are read on the log as `recoveryAckCovers`, the term of `recoveryRoundBound`. -/

/-- An ACK that stays in recovery keeps the round's timing and can reset its count
only through the round check. -/
theorem recovery_ack_round_frame {row after : conn.Conn B E} {acked ack : U64}
    (run : arrive.Conn.recovery_ack iR iM eR eM row acked ack = ok after)
    (within : ack.val ≤ row.congestion.recover.val) :
    after.send_cold.ep_last_seq = row.send_cold.ep_last_seq ∧
    after.send_cold.ep_round_until = row.send_cold.ep_round_until ∧
    after.send_cold.ep_min_until = row.send_cold.ep_min_until ∧
    (after.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent ∨
      (after.send_cold.ep_seg_sent = 0#u64 ∧
        ((row.send_cold.ep_last_seq.val < ack.val ∧ row.send_cold.ep_min_until.val ≤ row.now.val) ∨
          (row.congestion.repair = .Sack ∧ row.send_cold.ep_round_until.val < seq.FAR.val ∧
            row.send_cold.ep_round_until.val ≤ row.now.val)))) := by
  obtain ⟨count, congestion, repaired, checked, _, repair, stayed, _⟩ :=
    TcpLayerArrive.recovery_ack_steps iR iM eR eM row after acked ack run
  obtain ⟨_, reason⟩ := ep_round_ack_reason iR iM eR eM checked
  let staged : conn.Conn B E :=
    { row with
      incarnation.congestion := congestion
      incarnation.send_cold := { row.incarnation.send_cold with ep_seg_sent := count } }
  obtain ⟨slow, partialAck, sackAck⟩ :=
    TcpLayerArrive.recovery_acked_cases iR iM eR eM staged repaired repair
  rw [stayed (Nat.not_lt.mpr within)]
  by_cases fast : staged.incarnation.congestion.recovery = .Fast
  · cases mode : staged.incarnation.congestion.repair with
    | Partial =>
      rw [partialAck fast mode]
      exact ⟨rfl, rfl, rfl, reason⟩
    | Sack =>
      obtain ⟨_, _, _, shape, _⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM
        staged repaired (sackAck fast mode)
      rw [shape]
      exact ⟨rfl, rfl, rfl, reason⟩
  · rw [slow fast]
    exact ⟨rfl, rfl, rfl, reason⟩

end Native
end TcpLayerTopRoundIngest
