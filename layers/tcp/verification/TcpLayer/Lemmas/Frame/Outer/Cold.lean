import TcpLayer.Lemmas.Frame.Outer.Run

/-! # Steps that answer a send record of the row

`arrive.Conn.duplicate` reads the row's cold send record into a pair and writes it back. `outer_cold_run` is
`outer_run` that keeps the initial window count of such a record. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

variable {B E : Type} {n : Std.U64} {γ β : Type}

/-- Every record a successful run answers counts `n` segments of the initial window, or none. -/
structure Counts (n : Std.U64) (m : Result (conn.SendCold × γ)) : Prop where
  run : ∀ a, m = ok a → a.1.iw_sent = n ∨ a.1.iw_sent = 0#u64

theorem Counts.of_ok {a : conn.SendCold × γ} (h : a.1.iw_sent = n ∨ a.1.iw_sent = 0#u64) :
    Counts n (ok a) :=
  ⟨fun x hx => by rw [← Library.ok_inj hx]; exact h⟩

theorem Counts.of_ite {c : Prop} [Decidable c] {x y : Result (conn.SendCold × γ)} (hx : Counts n x)
    (hy : Counts n y) : Counts n (if c then x else y) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hx
  · rw [ite_eq_right hc]; exact hy

theorem Counts.bind_any {m : Result β} {f : β → Result (conn.SendCold × γ)} (hf : ∀ a, Counts n (f a)) :
    Counts n (do let a ← m; f a) :=
  ⟨fun x hx => by
    obtain ⟨a, -, hfa⟩ := Library.bind_ok_inv hx
    exact (hf a).run x hfa⟩

/-- A bind whose first step answers a send record: that record has the count, then the rest. -/
theorem Out.bind_counts {b : conn.Bound} {l : Option Std.U16} {m' : Option Bool} {proj : β → conn.Conn B E}
    {m : Result (conn.SendCold × γ)} {f : conn.SendCold × γ → Result β} (hm : Counts n m)
    (hf : ∀ a, (a.1.iw_sent = n ∨ a.1.iw_sent = 0#u64) → Out b l m' n (f a) proj) :
    Out b l m' n (do let a ← m; f a) proj :=
  ⟨fun x hx => by
    obtain ⟨a, ha, hfa⟩ := Library.bind_ok_inv hx
    exact (hf a (hm.run a ha)).run x hfa⟩

/-- `outer_run`, with the count of a send record that a step answers. -/
syntax (name := outerColdRun) "outer_cold_run" "[" term,* "]" : tactic

macro_rules
  | `(tactic| outer_cold_run [$ls,*]) =>
    `(tactic| repeat' (first
      | (show Has _ _ _ _ _; simp_all [Has]; done)
      | (with_reducible apply Counts.of_ok; simp_all [Has]; done)
      | (with_reducible apply Counts.of_ite)
      | (with_reducible apply Counts.bind_any)
      | (with_reducible apply Out.of_ok)
      | (with_reducible exact Out.of_fail _)
      | (with_reducible exact Out.of_div)
      | (with_reducible apply Out.bind_conn)
      | (with_reducible apply Out.bind_pair)
      | (with_reducible apply Out.bind_pair_fst)
      | (with_reducible apply Out.bind_counts)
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
