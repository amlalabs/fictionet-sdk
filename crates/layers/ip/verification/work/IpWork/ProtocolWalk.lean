import IpWork.ProtocolStep
import IpWork.Loops.Walk

/-! # Composition of a step bound over the whole walk

Index progress is an explicit premise. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.walk.work
  {R : Type _} (RecognizesInst : ipv6.Recognizes R) (p : Slice Std.U8)
  (bounds : ipv6.Bounds)
    (hAdvance : ∀ n a f n' a' f' c,
      (ipv6.step RecognizesInst p bounds n a f false).run = ok (.Next n' a' f', c) →
      a.val < bounds.end.val ∧ a.val < a'.val) :
    Bounded (ipv6.walk RecognizesInst p bounds)
      (1 + (300 + 40 * bounds.end.val) +
        (bounds.end.val + 1) * (301 + 40 * bounds.end.val)) := by
  unfold ipv6.walk
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_lift
    intro next hNext
    apply Bounded.bind_sub (ipv6.step.work RecognizesInst p bounds next ipv6.HEADER 6#usize true)
    · intro going c hGoing
      apply Bounded.bind_sub (ipv6.walk_loop_rounds_le RecognizesInst going p bounds
        next ipv6.HEADER 6#usize true (300 + 40 * bounds.end.val)
        (fun n a f => ipv6.step.work RecognizesInst p bounds n a f false) hAdvance)
      · intro r c h
        bound_done
      · have hRounds : walkRounds bounds.end going ≤ bounds.end.val + 1 := by
          cases going <;> simp [walkRounds]
        have hm := Nat.mul_le_mul_right (301 + 40 * bounds.end.val) hRounds
        rw [show 300 + 40 * bounds.end.val + 1 = 301 + 40 * bounds.end.val by omega]
        omega
    · omega
  · omega

end fictionet_proto_ip.Counted
