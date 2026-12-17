import FictionetLayerTcp
import Library

/-! # The row's binding through a run

A row's outer binding is its bound address (`bound`) and its listener port
(`listener_port`). Only OPEN, the SYN-cookie seat and `reset_closed_in_place`
write them; every arrival path keeps them. `Has b l c` says the row `c` has the
binding `(b, l)`; `Out b l m proj` says every value a successful run of `m`
answers has it, read through `proj` (`id` for a run that answers the row,
`Prod.snd` for one that answers a pair ending in the row).

`outer_run [lemmas]` proves `Out b l (f …) proj` from the unfolded body of `f`,
given `h : Has b l self` and the `Out` lemmas of the row-answering functions
`f` calls: each bind that answers a row is closed by its callee's lemma (or by
the body, when it is a value or a branch), and every other bind is passed over.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

variable {B E : Type}

/-- The row `c` is bound to `b` and listens on `l`, and with `m = some o` no end is recorded on
it (`ended`, written when the row closes) and it is released exactly with `o`. -/
def Has (b : conn.Bound) (l : Option Std.U16) (m : Option Bool) (c : conn.Conn B E) : Prop :=
  c.bound = b ∧ c.listener_port = l ∧
    ∀ o, m = some o → c.incarnation.ended = none ∧ c.orphaned = o

/-- Every value a successful run of `m` answers carries the binding `(b, l)` on the row
`proj` reads from it. -/
structure Out (b : conn.Bound) (l : Option Std.U16) (m' : Option Bool) {α : Type} (m : Result α)
    (proj : α → conn.Conn B E) : Prop where
  run : ∀ a, m = ok a → Has b l m' (proj a)

theorem Out.of_ok {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {α : Type} {proj : α → conn.Conn B E}
    {a : α} (h : Has b l m' (proj a)) : Out b l m' (ok a) proj :=
  ⟨fun x hx => by rw [← Library.ok_inj hx]; exact h⟩

theorem Out.of_fail {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {α : Type} {proj : α → conn.Conn B E}
    (e : Error) : Out b l m' (fail e : Result α) proj :=
  ⟨fun x hx => by simp at hx⟩

theorem Out.of_div {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {α : Type} {proj : α → conn.Conn B E} :
    Out b l m' (div : Result α) proj :=
  ⟨fun x hx => by simp at hx⟩

/-- A bind whose first step answers a row: that row has the binding, then the rest. -/
theorem Out.bind_conn {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {β : Type}
    {proj : β → conn.Conn B E} {m : Result (conn.Conn B E)} {f : conn.Conn B E → Result β}
    (hm : Out b l m' m id) (hf : ∀ a, Has b l m' a → Out b l m' (f a) proj) :
    Out b l m' (do let a ← m; f a) proj :=
  ⟨fun x hx => by
    obtain ⟨a, ha, hfa⟩ := Library.bind_ok_inv hx
    exact (hf a (hm.run a ha)).run x hfa⟩

/-- A bind whose first step answers a pair ending in a row. -/
theorem Out.bind_pair {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {γ β : Type}
    {proj : β → conn.Conn B E} {m : Result (γ × conn.Conn B E)}
    {f : γ × conn.Conn B E → Result β}
    (hm : Out b l m' m Prod.snd) (hf : ∀ a, Has b l m' a.2 → Out b l m' (f a) proj) :
    Out b l m' (do let a ← m; f a) proj :=
  ⟨fun x hx => by
    obtain ⟨a, ha, hfa⟩ := Library.bind_ok_inv hx
    exact (hf a (hm.run a ha)).run x hfa⟩

/-- A bind whose first step answers a pair starting with a row. -/
theorem Out.bind_pair_fst {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {γ β : Type}
    {proj : β → conn.Conn B E} {m : Result (conn.Conn B E × γ)}
    {f : conn.Conn B E × γ → Result β}
    (hm : Out b l m' m Prod.fst) (hf : ∀ a, Has b l m' a.1 → Out b l m' (f a) proj) :
    Out b l m' (do let a ← m; f a) proj :=
  ⟨fun x hx => by
    obtain ⟨a, ha, hfa⟩ := Library.bind_ok_inv hx
    exact (hf a (hm.run a ha)).run x hfa⟩

/-- A branch: each arm. -/
theorem Out.of_ite {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {α : Type} {proj : α → conn.Conn B E}
    {c : Prop} [Decidable c] {x y : Result α} (hx : c → Out b l m' x proj)
    (hy : ¬ c → Out b l m' y proj) : Out b l m' (if c then x else y) proj := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hx hc
  · rw [ite_eq_right hc]; exact hy hc

/-- Any other bind: the rest, whatever the first step answered. -/
theorem Out.bind_any {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {γ β : Type}
    {proj : β → conn.Conn B E} {m : Result γ} {f : γ → Result β}
    (hf : ∀ a, Out b l m' (f a) proj) :
    Out b l m' (do let a ← m; f a) proj :=
  ⟨fun x hx => by
    obtain ⟨a, -, hfa⟩ := Library.bind_ok_inv hx
    exact (hf a).run x hfa⟩

/-- The binding the row had before a successful run, read from an `Out` lemma. -/
theorem Out.kept {α : Type} {proj : α → conn.Conn B E} {c : conn.Conn B E} {m : Result α}
    {r : α} (out : Has c.bound c.listener_port none c → Out c.bound c.listener_port none m proj)
    (run : m = ok r) : (proj r).bound = c.bound ∧ (proj r).listener_port = c.listener_port :=
  let has := (out ⟨rfl, rfl, fun _ h => nomatch h⟩).run r run
  ⟨has.1, has.2.1⟩

/-- A successful run that cannot reset the row records no end on it and keeps the released
flag. -/
theorem Out.no_end {α : Type} {proj : α → conn.Conn B E} {c : conn.Conn B E} {m : Result α}
    {r : α}
    (out : Has c.bound c.listener_port (some c.orphaned) c →
      Out c.bound c.listener_port (some c.orphaned) m proj)
    (quiet : c.incarnation.ended = none) (run : m = ok r) :
    (proj r).incarnation.ended = none ∧ (proj r).orphaned = c.orphaned :=
  ((out ⟨rfl, rfl, fun _ same => ⟨quiet, Option.some.inj same⟩⟩).run r run).2.2 _ rfl

open Lean Elab Tactic Meta in
/-- Split the first pair the goal reads into its two parts, so a `let (x, y) := p` in it
reduces. -/
elab "outer_cases_pair" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Prod 2 && tgt.containsFVar d.fvarId then
      let gs ← goal.cases d.fvarId
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
  throwError "outer_cases_pair: no pair to split"

/-- Try each lemma in turn. -/
syntax (name := outerCallee) "outer_callee" "[" term,* "]" : tactic

macro_rules
  | `(tactic| outer_callee []) => `(tactic| fail "outer_run: no callee lemma applies")
  | `(tactic| outer_callee [$lem]) => `(tactic| with_reducible apply $lem)
  | `(tactic| outer_callee [$lem, $ls,*]) => `(tactic| first | with_reducible apply $lem | outer_callee [$ls,*])

/-- Prove `Out b l body proj` for an unfolded body, from `Has b l self` and the callees'
`Out` lemmas. -/
syntax (name := outerRun) "outer_run" "[" term,* "]" : tactic

macro_rules
  | `(tactic| outer_run [$ls,*]) =>
    `(tactic| repeat' (first
      | (show Has _ _ _ _; simp_all [Has]; done)
      | (with_reducible apply Out.of_ok)
      | (with_reducible exact Out.of_fail _)
      | (with_reducible exact Out.of_div)
      | (with_reducible apply Out.bind_conn)
      | (with_reducible apply Out.bind_pair)
      | (with_reducible apply Out.bind_pair_fst)
      | (with_reducible apply Out.bind_any)
      | (with_reducible apply Out.of_ite)
      | outer_callee [$ls,*]
      | (intro _ _)
      | (intro _)
      | (simp only [Aeneas.Std.uncurry_apply_pair])
      | outer_cases_pair
      | split
      | dsimp only))

end TcpLayerOuter
