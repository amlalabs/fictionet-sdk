import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.HostKept

/-! # The walk of `Tcp::held_text_waits` keeps the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}

private theorem TableKept.of_walk (laws : TcpStorageLaws mem) {clock : U64} {count start : Usize} {rows last : Rw}
    (walk : Loop.LoopFold count (TcpEffect.HeldTextStep mem clock) start rows last) : TableKept mem rows last := by
  induction walk with
  | done => exact .refl _
  | step _ turn _ _ ih =>
    obtain @⟨slot, back, read⟩ := turn
    refine .trans ?_ ih
    cases slot with
    | none => exact .none laws read
    | some row =>
      obtain ⟨_, _, _, -, shape, -⟩ := TcpEffect.heldRow_shape clock row
      exact .some laws read (by rw [shape]; exact .same rfl rfl rfl)

theorem held_text_waits_kept (laws : TcpStorageLaws mem) (run : Tcp.held_text_waits mem s now = ok s')
    (kept : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed => exact kept
  | walk _ _ walk => exact kept.of_frame (.of_walk laws walk)

end TcpLayerNoHangs
