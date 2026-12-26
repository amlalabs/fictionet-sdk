import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Lemmas.Late.Rest.Tick

/-! # What `run_timers` does to a row keeps the time text waits from

A tick keeps it, and a half-open connection that ends has no text that rests. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerLate

theorem RestKept.of_row_timers {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row left : conn.Conn B E} {now : U64} {flags : Bool × Bool}
    (run : TcpEffect.rowTimers iR iM eR eM row now = ok (flags, left)) : RestKept law row left := by
  unfold TcpEffect.rowTimers at run
  obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, finish, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have first : RestKept law row ticked := by
    split at tick
    · rw [TcpEffect.tick_if_not_deferred_eq] at tick
      split at tick
      · obtain ⟨_, ran, same⟩ := Library.bind_ok_inv tick
        cases Library.ok_inj same
        exact .of_tick ran
      · cases Library.ok_inj tick; exact .refl row
    · cases Library.ok_inj tick; exact .refl row
  refine first.trans ?_
  rw [TcpEffect.end_half_open_eq] at finish
  split at finish
  · obtain ⟨_, delete, same⟩ := Library.bind_ok_inv finish
    cases Library.ok_inj same
    obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    exact .of_ended (by simp [TcpEffect.Opened, closed_row close])
  · cases Library.ok_inj finish; exact .refl _

end TcpLayerLate
