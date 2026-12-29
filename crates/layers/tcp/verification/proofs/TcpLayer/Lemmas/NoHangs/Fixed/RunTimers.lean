import TcpLayer.Effect.RowKept.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Lemmas.NoHangs.Fixed.Choose

/-! # `Tcp::run_timers` keeps the host -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}

private theorem timersAt_kept (laws : TcpStorageLaws mem) {at_ : Usize} (run : TcpEffect.timersAt mem s at_ now = ok s')
    (kept : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  unfold TcpEffect.timersAt at run
  obtain ⟨⟨slot, _⟩, read, run⟩ := Library.bind_ok_inv run
  cases slot with
  | none => cases Library.ok_inj run; exact kept.of_frame (.none laws read)
  | some row =>
    obtain ⟨⟨⟨_, _⟩, _⟩, timers, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    refine kept.of_frame (.some laws read ?_)
    unfold TcpEffect.rowTimers at timers
    obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, timers⟩ := Library.bind_ok_inv timers
    obtain ⟨⟨_, _⟩, finish, timers⟩ := Library.bind_ok_inv timers
    cases Library.ok_inj timers
    refine (TcpRowKept.«fictionet_layer_tcp.alive.Conn.end_half_open» finish).trans ?_
    split at tick
    · exact TcpRowKept.«fictionet_layer_tcp.tick_if_not_deferred» tick
    · cases Library.ok_inj tick; exact .same rfl rfl rfl

/-- The call puts off what TCP has to send, tells TCP to go on, and keeps the host from there. -/
theorem run_timers_kept (laws : TcpStorageLaws mem) (run : Tcp.run_timers mem s now = ok s') :
    ∃ drained ready, Tcp.put_off_firsts mem s now = ok drained ∧ (tcpTakes mem).LayerInst.unblocked drained = ok ready ∧
      HostKept mem ready s' := by
  obtain ⟨drained, ready, _, _, _, putOff, told, clock, -, walk⟩ := TcpEffect.run_timers_ran mem run
  exact ⟨drained, ready, putOff, told, walk (HostKept mem ready) (step_clock_kept clock (.refl _))
    fun _ _ _ _ => timersAt_kept laws⟩

end TcpLayerNoHangs
