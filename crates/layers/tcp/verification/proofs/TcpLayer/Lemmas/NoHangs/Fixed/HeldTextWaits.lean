import TcpLayer.Effect.RowKept.Lib.SeatSynIss
import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.HostKept

/-! # The walk of `Tcp::held_text_waits` keeps the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}

private theorem TableKept.of_walk (laws : TcpStorageLaws mem) {key : Array U8 32#usize} {micros clock : U64} {count from_ : Usize}
    {rows last : Rw} (walk : Loop.LoopFold count (TcpEffect.HeldTextStep mem key micros clock) from_ rows last) :
    TableKept mem (.clock key micros clock) rows last := by
  induction walk with
  | done => exact .refl _
  | step _ turn _ _ ih =>
    refine .trans ?_ ih
    cases turn with
    | vacant read => exact .none laws read
    | row read held =>
      refine .some laws read ?_
      cases held with
      | still => exact .same rfl rfl rfl
      | waits => obtain ⟨_, _, shape, _⟩ := TcpEffect.waitedRow_shape (TcpEffect.clockedRow clock _); exact shape ▸ .same rfl rfl rfl
      | opens _ due seat => exact (TcpRowKept.«fictionet_layer_tcp.seat_syn_iss» seat due .refl).trans (.same rfl rfl rfl)

theorem held_text_waits_kept (laws : TcpStorageLaws mem) (run : Tcp.held_text_waits mem s now = ok s')
    (from_ : scope.start ≤ Machines.callTime now) (kept : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed => exact kept
  | walk _ _ walk =>
    exact kept.of_frame ((TableKept.of_walk laws walk).mono (callSeat_clock kept.choice
      (from_.trans (by rw [TcpLayerStepClock.effNow_val]; omega)) le_rfl))

end TcpLayerNoHangs
