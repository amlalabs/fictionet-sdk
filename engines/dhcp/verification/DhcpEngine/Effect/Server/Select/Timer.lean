import DhcpEngine.Effect.Server.Lib

/-! # `select::timer`, the one place proofs read it

`timer ctx code computed`: the candidate of timer option `code`. With no
value chosen (`choice` answers `Nothing`): none when the client requested
the option (`Request::requests`), else the server's `computed` timer, not
selected. With a value: the duration (`duration_of`) of the word it holds
(`pick_word`), selected; none, not selected, when it holds no word. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

/-- `timer` when no rule chooses a value. -/
theorem timer_nothing (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (q : Bool) (hr : server.request.Request.requests ctx.request ctx.joined code = ok q)
    (hc : server.select.choice ctx code = ok .Nothing) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      a.value = (if q then none else computed) ∧ a.selected = false ∧ a.requested = q := by
  unfold server.select.timer
  rw [hr, bind_ok, hc, bind_ok]
  cases q <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- `timer` when the chosen value holds a word. -/
theorem timer_some (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (q : Bool) (pk : server.select.Pick) (w : U32) (d : Duration)
    (hr : server.request.Request.requests ctx.request ctx.joined code = ok q)
    (hc : server.select.choice ctx code = ok pk) (hn : pk ≠ .Nothing)
    (hw : server.select.pick_word ctx pk = ok (some w)) (hd : duration_of w = ok d) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      a.value = some d ∧ a.selected = true ∧ a.requested = q := by
  unfold server.select.timer
  rw [hr, bind_ok, hc, bind_ok]
  cases pk with
  | Nothing => exact absurd rfl hn
  | _ => simp only [hw, bind_ok, hd]; exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- `timer` when the chosen value holds no word. -/
theorem timer_none (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (q : Bool) (pk : server.select.Pick)
    (hr : server.request.Request.requests ctx.request ctx.joined code = ok q)
    (hc : server.select.choice ctx code = ok pk) (hn : pk ≠ .Nothing)
    (hw : server.select.pick_word ctx pk = ok none) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      a.value = none ∧ a.selected = false ∧ a.requested = q := by
  unfold server.select.timer
  rw [hr, bind_ok, hc, bind_ok]
  cases pk with
  | Nothing => exact absurd rfl hn
  | _ => simp only [hw, bind_ok]; exact ⟨_, rfl, rfl, rfl, rfl⟩

end DhcpServerSelect
