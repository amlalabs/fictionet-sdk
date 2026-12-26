import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.TickIfNotDeferredWaiter

/-! # Who holds a row after `run_timers` -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The row is held as before the pass. -/
theorem row_timers_waiter {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row left : conn.Conn B E} {now : U64} {flags : Bool × Bool}
    (run : rowTimers iR iM eR eM row now = ok (flags, left)) : Keeps left row := by
  unfold rowTimers at run
  obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, finish, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have first : Keeps ticked row := by
    split at tick
    · exact tick_if_not_deferred_waiter tick
    · cases Library.ok_inj tick; keeps_row
  refine HolderKept.trans ?_ first
  rw [end_half_open_eq] at finish
  split at finish
  · obtain ⟨_, delete, finish⟩ := Library.bind_ok_inv finish
    cases Library.ok_inj finish
    obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    exact close_row_of close rfl rfl rfl
  · cases Library.ok_inj finish; keeps_row

end TcpEffect
