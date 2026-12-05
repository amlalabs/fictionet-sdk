import DhcpEngine.Lemmas.Server.Lib

/-! # `select::timer`, the one place proofs read it

`timer ctx code computed`: the candidate of timer option `code`. With no
value chosen (`choice` answers `Nothing`): none when the client requested
the option (`Request::requests`), else the server's `computed` timer, not
selected. With a value: the duration (`duration_of`) of the word it holds
(`pick_word`), selected; none, not selected, when it holds no word.

Form: branching (three outcomes). `TimerRun` has one constructor per
outcome and `timer_effect` is the iff; `timer_nothing`, `timer_some` and
`timer_none` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

/-- A run of `timer`, one constructor per outcome. -/
inductive TimerRun (ctx : server.select.Context) (code : U8) (computed : Option Duration) :
    server.select.Timer → Prop
  /-- No value chosen: none when requested, else `computed`; not selected. -/
  | nothing {q : Bool}
      (requested : server.request.Request.requests ctx.request ctx.joined code = ok q)
      (choice : server.select.choice ctx code = ok .Nothing) :
      TimerRun ctx code computed
        { value := if q then none else computed, selected := false, requested := q }
  /-- The chosen value holds a word: its duration, selected. -/
  | word {q : Bool} {pk : server.select.Pick} {w : U32} {d : Duration}
      (requested : server.request.Request.requests ctx.request ctx.joined code = ok q)
      (choice : server.select.choice ctx code = ok pk) (chosen : pk ≠ .Nothing)
      (pickWord : server.select.pick_word ctx pk = ok (some w))
      (dur : duration_of w = ok d) :
      TimerRun ctx code computed { value := some d, selected := true, requested := q }
  /-- The chosen value holds no word: none, not selected. -/
  | no_word {q : Bool} {pk : server.select.Pick}
      (requested : server.request.Request.requests ctx.request ctx.joined code = ok q)
      (choice : server.select.choice ctx code = ok pk) (chosen : pk ≠ .Nothing)
      (pickWord : server.select.pick_word ctx pk = ok none) :
      TimerRun ctx code computed { value := none, selected := false, requested := q }

/-- The effect lemma of `select::timer`. -/
theorem timer_effect (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (t : server.select.Timer) :
    server.select.timer ctx code computed = ok t ↔ TimerRun ctx code computed t := by
  unfold server.select.timer
  constructor
  · intro h
    obtain ⟨q, hr, h⟩ := bind_ok_iff.1 h
    obtain ⟨pk, hc, h⟩ := bind_ok_iff.1 h
    cases pk with
    | Nothing =>
      cases q <;> (try simp only [Bool.false_eq_true, ↓reduceIte] at h) <;>
        (cases ok_inj h; exact .nothing hr hc)
    | _ =>
      all_goals
        obtain ⟨o, hw, h⟩ := bind_ok_iff.1 h
        cases o with
        | none => cases ok_inj h; exact .no_word hr hc (by intro h'; cases h') hw
        | some w =>
          obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
          cases ok_inj h; exact .word hr hc (by intro h'; cases h') hw hd
  · intro hr
    cases hr with
    | nothing hr hc => rw [hr, bind_ok, hc, bind_ok]; cases ‹Bool› <;> rfl
    | word hr hc hn hw hd =>
      rw [hr, bind_ok, hc, bind_ok]
      cases ‹server.select.Pick› with
      | Nothing => exact absurd rfl hn
      | _ => simp only [hw, bind_ok, hd]
    | no_word hr hc hn hw =>
      rw [hr, bind_ok, hc, bind_ok]
      cases ‹server.select.Pick› with
      | Nothing => exact absurd rfl hn
      | _ => simp only [hw, bind_ok]

/-- `timer` when no rule chooses a value. -/
theorem timer_nothing (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (q : Bool) (hr : server.request.Request.requests ctx.request ctx.joined code = ok q)
    (hc : server.select.choice ctx code = ok .Nothing) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      a.value = (if q then none else computed) ∧ a.selected = false ∧ a.requested = q :=
  ⟨_, (timer_effect ctx code computed _).mpr (.nothing hr hc), rfl, rfl, rfl⟩

/-- `timer` when the chosen value holds a word. -/
theorem timer_some (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (q : Bool) (pk : server.select.Pick) (w : U32) (d : Duration)
    (hr : server.request.Request.requests ctx.request ctx.joined code = ok q)
    (hc : server.select.choice ctx code = ok pk) (hn : pk ≠ .Nothing)
    (hw : server.select.pick_word ctx pk = ok (some w)) (hd : duration_of w = ok d) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      a.value = some d ∧ a.selected = true ∧ a.requested = q :=
  ⟨_, (timer_effect ctx code computed _).mpr (.word hr hc hn hw hd), rfl, rfl, rfl⟩

/-- `timer` when the chosen value holds no word. -/
theorem timer_none (ctx : server.select.Context) (code : U8) (computed : Option Duration)
    (q : Bool) (pk : server.select.Pick)
    (hr : server.request.Request.requests ctx.request ctx.joined code = ok q)
    (hc : server.select.choice ctx code = ok pk) (hn : pk ≠ .Nothing)
    (hw : server.select.pick_word ctx pk = ok none) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      a.value = none ∧ a.selected = false ∧ a.requested = q :=
  ⟨_, (timer_effect ctx code computed _).mpr (.no_word hr hc hn hw), rfl, rfl, rfl⟩

end DhcpServerSelect
