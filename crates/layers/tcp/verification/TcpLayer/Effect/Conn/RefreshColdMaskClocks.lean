import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `Conn::refresh_cold_mask` does not read the timers or `una_since` -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpEffect

open fictionet_layer_tcp

/-- `refresh_cold_mask` does not read the timers or `una_since`. -/
theorem refresh_cold_mask_clocks {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c d : conn.Conn B E} (timers : conn.Timers) (since : U64)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok d) :
    conn.Conn.refresh_cold_mask iR iM eR eM { c with incarnation.timers := timers, incarnation.retrans.una_since := since } =
      ok { d with incarnation.timers := timers, incarnation.retrans.una_since := since } := by
  have step {α : Type} {m : Result α} {f g : α → Result (conn.Conn B E)}
      (next : ∀ a, f a = ok d → g a = ok { d with incarnation.timers := timers, incarnation.retrans.una_since := since }) (ran : (do let a ← m; f a) = ok d) :
      (do let a ← m; g a) = ok { d with incarnation.timers := timers, incarnation.retrans.una_since := since } := by
    obtain ⟨a, first, rest⟩ := Library.bind_ok_inv ran
    rw [first, bind_ok]
    exact next a rest
  rw [conn.Conn.refresh_cold_mask_eq] at h ⊢
  revert h
  repeat' refine step fun _ => ?_
  intro h
  rw [← Library.ok_inj h]

end TcpEffect
