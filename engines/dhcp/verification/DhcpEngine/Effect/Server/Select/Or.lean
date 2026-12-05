import DhcpEngine.Lemmas.Server.Select.Pick

/-! # `select::or`, the one place proofs read it

`or pick next`: `pick` when it holds a value, else `next` (`orPick`).

Form: straight-line (one outcome). `or_spec` is its equation lemma
(`orPick`); `orPick_ok` and `orPick_bytes` read `orPick`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerPicks

set_option autoImplicit false

namespace DhcpServerChoice

/-- `or`: the first pick that holds a value. -/
def orPick (a b : server.select.Pick) : server.select.Pick :=
  match a with
  | .Nothing => b
  | _ => a

/-- The effect lemma of `select::or`. -/
theorem or_spec (a b : server.select.Pick) : server.select.or a b = ok (orPick a b) := by
  cases a <;> rfl

theorem orPick_ok (c : server.config.Config) (a b : server.select.Pick) (ha : PickOk c a)
    (hb : PickOk c b) : PickOk c (orPick a b) := by
  cases a <;> simp_all [orPick]

theorem orPick_bytes {β : Type} (f : List U8 → β) (c : server.config.Config) (prm : server.Params)
    (a b : server.select.Pick) :
    (pickBytes c prm (orPick a b)).map f =
      ((pickBytes c prm a).map f <|> (pickBytes c prm b).map f) := by
  cases a <;> rfl

end DhcpServerChoice
