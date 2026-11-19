import TcpEngineRefines.Serial

/-! # The acknowledgment check of RFC 9293 section 3.10.7.4, step five

`ack_action` is `TcpProtoSpec.ackAction`, for every setting of the RFC
5961 section 5.2 mitigation, every state (SYN-RECEIVED or synchronized),
every SND.UNA, SND.NXT, MAX.SND.WND and every received ACK. The engine
spec's `receiveAccepted` acts on exactly this result.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The engine's three outcomes as the protocol spec's actions. -/
def action : rules.AckAction → TcpProtoSpec.RxAction
  | .ReplyAck => .replyAck
  | .ReplyRst => .replyRst
  | .Process => .process

attribute [local step] lt32_spec le32_spec

/-- The mitigation's lower bound, `SND.UNA - MAX.SND.WND` in sequence
space, as the engine computes it on 64-bit words. -/
theorem low_seq (una : U32) (mw : U64) (low : U64)
    (h : low.val = (una.val + 4294967296 - mw.val % 4294967296) % 4294967296) :
    seq (UScalar.cast .U32 low) = seq una - UInt32.ofNat mw.val := by
  apply UInt32.toNat_inj.mp
  have hu : una.val < 2 ^ 32 := by scalar_tac
  have hl : low.val < 2 ^ 32 := by omega
  simp only [seq, UInt32.toNat_sub, UInt32.toNat_ofNat', UScalar.cast_val_eq, h]
  norm_num
  omega

/-- RFC 9293 section 3.10.7.4 and RFC 5961 section 5.2
(`TcpProtoSpec.ackAction`). -/
theorem ack_action_spec (mitigation synReceived : Bool) (una nxt : U32) (mw : U64) (ack : U32) :
    rules.ack_action mitigation synReceived una nxt mw ack ⦃ r =>
      action r = TcpProtoSpec.ackAction mitigation synReceived (seq una) (seq nxt) mw.val
        (seq ack) ⦄ := by
  unfold rules.ack_action control.CYCLE
  cases mitigation
  · cases synReceived <;> (step* by scalar_tac)
    all_goals simp_all [action, TcpProtoSpec.ackAction]
  · cases synReceived <;> (step* by scalar_tac)
    all_goals
      have hl : seq i5 = seq una - UInt32.ofNat mw.val := by
        rw [i5_post]
        apply low_seq
        rw [low_post, masked, i4_post, i2_post, i1_post, i_post, i3_post, masked]
        simp [U64.size, U64.numBits]
      simp_all [action, TcpProtoSpec.ackAction]

#print axioms ack_action_spec

end TcpEngineRefines
