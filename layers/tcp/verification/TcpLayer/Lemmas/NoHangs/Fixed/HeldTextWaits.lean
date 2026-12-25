import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.Frame

/-! # The walk of `Tcp::held_text_waits` keeps the arenas of the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}

private theorem Fixed.of_walk (laws : TcpStorageLaws mem) {clock : U64} {count start : Usize} {rows last : Rw}
    (walk : Loop.LoopFold count (TcpEffect.HeldTextStep mem clock) start rows last)
    (kept : Fixed mem s₁ { s with rows }) : Fixed mem s₁ { s with rows := last } := by
  induction walk with
  | done => exact kept
  | step _ turn _ _ ih =>
    obtain @⟨slot, back, read⟩ := turn
    refine ih ?_
    cases slot with
    | none => exact kept.of_frame (count_none laws read) rfl (ticks_none laws read)
    | some row =>
      obtain ⟨_, _, _, -, shape, -⟩ := TcpEffect.heldRow_shape clock row
      exact kept.of_frame (count_some laws read _) rfl (ticks_some laws read (by rw [shape]))

theorem Fixed.of_held_text_waits (laws : TcpStorageLaws mem) (kept : Fixed mem s₁ s)
    (run : Tcp.held_text_waits mem s now = ok s') : Fixed mem s₁ s' := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed => exact kept
  | walk _ _ walk => exact (kept.of_walk laws walk).of_frame rfl rfl rfl

end TcpLayerNoHangs
