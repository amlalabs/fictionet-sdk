import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Effect.Arrive.EnterSackRecovery

/-! # The Limited Transmit credit and its bit across the steps that count a duplicate ACK

`allow_limited_transmit` sets the bit with the credit, so the two stay in step (`LimitedMask`)
where `duplicate` and `enter_sack_recovery` count. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopAckStageGate

variable {B E : Type}

theorem limited_iw_apart : conn.COLD_LIMITED.val &&& conn.COLD_IW.val = 0 := by
  rw [conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
  decide

theorem LimitedMask.allow {x : conn.Conn B E} (h : LimitedMask x) (ece : Bool) :
    LimitedMask (TcpEffect.allowLimited x ece) := by
  unfold TcpEffect.allowLimited
  split
  · intro _ none
    change (x.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_LIMITED.val = 0 at none
    rw [UScalar.val_or, Nat.and_or_distrib_right, Nat.and_self, conn.COLD_LIMITED_val] at none
    exact absurd (Nat.or_eq_zero_iff.mp none).2 (by decide)
  · exact h

theorem LimitedMask.counted {x : conn.Conn B E} (h : LimitedMask x) (ece : Bool) :
    LimitedMask (TcpEffect.enterSackDupRow x ece) := by
  unfold TcpEffect.enterSackDupRow
  dsimp only
  split
  · refine .allow ?_ ece
    exact h.of_eq rfl rfl
  · exact .of_zero rfl

/-- What the Limited Transmit step of `duplicate` does to the credit and its bit. -/
theorem duplicateLimited_gate {x d : conn.Conn B E} {ece newSack : Bool}
    {c : congestion.Congestion} {cc : conn.Cc}
    (step : d = TcpEffect.duplicateLimited x ece newSack c cc) :
    (LimitedMask x → LimitedMask d) ∧
      (3 ≤ c.duplicate_acks.val → d.send_cold.limited_credit = 0#u8) ∧
      (x.congestion.recovery = .Fast → CB x d) ∧ iwBit d = iwBit x ∧
      (d.send_cold.limited_credit ≠ 0#u8 →
        c.duplicate_acks.val < 3 ∧ (x.agreed.sack = .Off ∨ newSack = true)) := by
  subst step
  unfold TcpEffect.duplicateLimited
  dsimp only
  split
  · exact ⟨fun _ => .of_zero rfl, fun _ => rfl, fun _ => .inr rfl, rfl, fun some => absurd rfl some⟩
  · rename_i few
    have small : c.duplicate_acks.val < 3 := Nat.lt_of_not_le few
    split
    · split
      · rename_i news
        exact ⟨fun h => h.of_eq rfl rfl, fun three => absurd three few, fun _ => .of_keep rfl rfl, rfl,
          fun _ => ⟨small, .inr news⟩⟩
      · exact ⟨fun _ => .of_zero rfl, fun _ => rfl, fun _ => .inr rfl, rfl,
          fun some => absurd rfl some⟩
    · rename_i off _
      exact ⟨fun h => h.of_eq rfl rfl, fun three => absurd three few, fun _ => .of_keep rfl rfl, rfl,
        fun _ => ⟨small, .inl off⟩⟩
    · rename_i off notFast
      split
      · exact ⟨fun h => .allow (by exact h.of_eq rfl rfl) ece, fun three => absurd three few,
          fun fast => absurd fast notFast, TcpEffect.allowLimited_mask _ ece limited_iw_apart,
          fun _ => ⟨small, .inl off⟩⟩
      · exact ⟨fun h => h.of_eq rfl rfl, fun three => absurd three few, fun _ => .of_keep rfl rfl,
          rfl, fun _ => ⟨small, .inl off⟩⟩

end TcpLayerTopAckStageGate
