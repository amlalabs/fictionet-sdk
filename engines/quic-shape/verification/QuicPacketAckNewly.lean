module

public import QuicPacketAckRecovery
public import QuicPacketAckSingleton
public import QuicRttAck

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_quic_shape QuicPacketAckRecovery
open QuicShapeProofs (Ring)

namespace QuicPacketAckNewly

/-- The engine's one-row update is RFC 9002 Appendix A.7 on the whole newly
acknowledged set (`QuicPacketAckSingleton.receive_singleton`): for any list
`newly` of the frame's newly acknowledged packets (distinct numbers, path 0,
none above Largest Acknowledged) that holds the row's number and send time,
whose largest is the row whenever Largest Acknowledged is in it, and whose
ack-eliciting members are exactly what `newly_eliciting` reports, the RTT
state after `ack_recovery` is core's spec receive on that list. -/
theorem ack_recovery_newly (recovery : Recovery) (space : PacketSpace) (read : AckRead)
    (before after : Summary) (timing : AckContext) (delay : U128)
    (fallback : after.acked ≠ before.acked → read.fresh_largest = none →
      Ring space ∧ QuicShapeProofs.tracked space after.newly.val)
    (changed : after.acked ≠ before.acked)
    (decoded : fictionet_core.rtt.quic.decode_ack_delay timing.ack_delay_exponent read.delay =
      ok (some delay))
    (newly : List RttSpec.Quic.Packet)
    (distinct : (newly.map (·.number)).Nodup)
    (onPath : ∀ p ∈ newly, p.path = 0)
    (below : ∀ p ∈ newly, p.number ≤ read.largest.val)
    (member : ∃ p ∈ newly, p.number = (recoveryNumber read after).val ∧
      p.sentAt = (recoverySentAt space read after).val)
    (top : (∃ p ∈ newly, p.number = read.largest.val) →
      (recoveryNumber read after).val = read.largest.val)
    (eliciting : newly.any (·.eliciting) = after.newly_eliciting) :
    ack_recovery recovery space read before after timing ⦃ r =>
      QuicRttProofs.state r.rtt =
        RttSpec.Quic.receive (QuicRttProofs.state recovery.rtt) (QuicRttProofs.choice ⟨false, false⟩)
          { QuicRttAck.observation (recoveryAck space read before after timing delay) with
              newly := newly } ∧
      r.timer_set = timing.now_ms ⦄ := by
  rw [ack_recovery_spec recovery space read before after timing fallback]
  simp only [changed, ↓reduceIte, decoded, bind_ok]
  obtain ⟨rtt, received, view⟩ := TableProofs.ok_of_spec
    (QuicRttAck.receive_spec recovery.rtt ⟨false, false⟩
      (recoveryAck space read before after timing delay))
  rw [received, bind_ok, WP.spec_ok]
  refine ⟨?_, rfl⟩
  rw [view]
  have single := QuicPacketAckSingleton.receive_singleton (QuicRttProofs.state recovery.rtt)
    (QuicRttProofs.choice ⟨false, false⟩)
    (QuicRttAck.observation (recoveryAck space read before after timing delay)) newly
    (recoveryNumber read after).val (recoverySentAt space read after).val distinct
    (by simpa [QuicRttAck.observation, recoveryAck] using onPath)
    (by simpa [QuicRttAck.observation, recoveryAck] using below)
    member
    (by simpa [QuicRttAck.observation, recoveryAck] using top)
  rw [single, eliciting]
  rfl

#print axioms ack_recovery_newly

end QuicPacketAckNewly
