import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Tcp.TickIfNotDeferred

/-! # Who holds a row after `tick_if_not_deferred` -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The row is held as before, ticked or not. -/
theorem tick_if_not_deferred_waiter {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row ticked : conn.Conn B E} {now : U64} {flags : Bool × Bool}
    (run : tick_if_not_deferred iR iM eR eM row now = ok (flags, ticked)) : Keeps ticked row := by
  rw [tick_if_not_deferred_eq] at run
  split at run
  · obtain ⟨_, step, result⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
    exact tick_waiter step
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    keeps_row

end TcpEffect
