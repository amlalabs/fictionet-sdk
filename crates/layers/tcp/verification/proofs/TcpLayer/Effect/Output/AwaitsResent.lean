import FictionetLayerTcp.Groups.output_Conn_awaits_resent
import Library
import TcpLayer.Effect.Seq.Max64

/-! # `Conn::awaits_resent`, the one place proofs read it

After a timeout the loss window goes with the timer's segment. The text past a
gap the peer reported waits for that segment's ACK (RFC 5681 section 3.1).
This is the only file that unfolds `output.Conn.awaits_resent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- SND.NXT has passed reported text since the timer's last segment. -/
def awaitsResent (self : conn.Conn B E) : Bool :=
  match self.incarnation.congestion.recovery with
  | .Timeout => decide (self.incarnation.send.next.val < self.incarnation.send.max.val ∧
      max (self.incarnation.send.una.val + 1) self.incarnation.send_cold.timer_resent.end.val <
        self.incarnation.send.next.val)
  | _ => false

theorem awaitsResent_iff {self : conn.Conn B E} : awaitsResent self = true ↔
    self.incarnation.congestion.recovery = .Timeout ∧
      self.incarnation.send.next.val < self.incarnation.send.max.val ∧
      max (self.incarnation.send.una.val + 1) self.incarnation.send_cold.timer_resent.end.val <
        self.incarnation.send.next.val := by
  unfold awaitsResent
  cases self.incarnation.congestion.recovery <;> simp

/-- The effect lemma of `awaits_resent`, the only proof that unfolds it. -/
theorem awaits_resent_effect (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) : output.Conn.awaits_resent iR iM eR eM self = ok (awaitsResent self) := by
  unfold output.Conn.awaits_resent awaitsResent
  cases self.incarnation.congestion.recovery <;> simp only [bind_ok, lift, max64_eq, Bool.false_and, Bool.true_and]
  refine congrArg ok ?_
  rw [Bool.decide_and]
  refine congrArg _ (decide_eq_decide.mpr ?_)
  change (greater _ _).val < _ ↔ _
  rw [greater_val, Library.u64_saturating_add_val]
  have := self.incarnation.send.next.hBounds
  scalar_tac

end TcpEffect
