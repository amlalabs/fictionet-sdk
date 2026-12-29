import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Lemmas.Timers.Settled.Tick

/-! # What `run_timers` does to a row keeps a settled connection settled

A tick keeps it, and a half-open connection that ends has all its timers stopped. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerLate

set_option autoImplicit false

namespace TcpLayerSettled

theorem Settled.of_row_timers {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row left : conn.Conn B E} {at_ : U64} {flags : Bool × Bool} (below : at_.val < seq.FAR.val)
    (run : TcpEffect.rowTimers iR iM eR eM row at_ = ok (flags, left)) (settled : Settled iR iM eR eM at_ row) :
    Settled iR iM eR eM at_ left := by
  unfold TcpEffect.rowTimers at run
  obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, finish, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have first : Settled iR iM eR eM at_ ticked := by
    split at tick
    · rw [TcpEffect.tick_if_not_deferred_eq] at tick
      split at tick
      · obtain ⟨_, ran, same⟩ := Library.bind_ok_inv tick
        cases Library.ok_inj same
        exact settled.of_tick below ran
      · cases Library.ok_inj tick; exact settled
    · cases Library.ok_inj tick; exact settled
  rw [TcpEffect.end_half_open_eq] at finish
  split at finish
  · obtain ⟨_, delete, same⟩ := Library.bind_ok_inv finish
    cases Library.ok_inj same
    obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    exact .inr (.of_ended (by rw [closed_row close]; rfl) below (closed_timers close))
  · cases Library.ok_inj finish; exact first

end TcpLayerSettled
