import DhcpEngine.Effect.Server.Budget.Longer

/-! # `budget::code_cost`, the one place proofs read it

`code_cost config code`: the octets the longest value any rule can select
for `code` takes in a reply: the longest of the four tables' longest values
and the default (`explicit_longest`, `clients_longest`, `classes_longest`,
`subnets_longest`, `default_longest`, each one more than a length), plus
the code octet; 0 when none has one.

Form: straight-line (one outcome). `code_cost_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The cost `code_cost` answers from its scans' answers. -/
def costFrom (e cl cs sn d : Nat) : Nat :=
  let best := max (max (max (max e cl) cs) sn) d
  if best = 0 then 0 else best + 1

/-- The effect lemma of `budget::code_cost`, read through the answers of the
scans it calls, each at most 256. -/
theorem code_cost_eq (c : server.config.Config) (code : U8) (e cl cs sn d : Usize)
    (he : server.budget.explicit_longest c code = ok e)
    (hcl : server.budget.clients_longest c code = ok cl)
    (hcs : server.budget.classes_longest c code = ok cs)
    (hsn : server.budget.subnets_longest c code = ok sn)
    (hd : server.budget.default_longest c code = ok d)
    (h1 : e.val ≤ 256) (h2 : cl.val ≤ 256) (h3 : cs.val ≤ 256) (h4 : sn.val ≤ 256)
    (h5 : d.val ≤ 256) :
    ∃ x, server.budget.code_cost c code = ok x ∧ x.val = costFrom e.val cl.val cs.val sn.val d.val
        := by
  unfold server.budget.code_cost
  rw [he, bind_ok, hcl, bind_ok, longer_eq, bind_ok, hcs, bind_ok, longer_eq, bind_ok,
    hsn, bind_ok, longer_eq, bind_ok, hd, bind_ok, longer_eq, bind_ok]
  set best := (if (if (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs).val > sn.val then
      (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs) else sn).val > d.val then
      (if (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs).val > sn.val then
      (if (if e.val > cl.val then e else cl).val > cs.val then
      (if e.val > cl.val then e else cl) else cs) else sn) else d) with hbest
  have hbv : best.val = max (max (max (max e.val cl.val) cs.val) sn.val) d.val := by
    rw [hbest, longer_val, longer_val, longer_val, longer_val]
  have hb256 : best.val ≤ 256 := by omega
  unfold costFrom
  rw [← hbv]
  by_cases h0 : best = 0#usize
  · simp only [h0, ↓reduceIte]
    exact ⟨_, rfl, by simp⟩
  · have h0' : best.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [h0, ↓reduceIte, h0']
    obtain ⟨x, hx, hxv⟩ := next best (by scalar_tac)
    exact ⟨x, hx, hxv⟩

end DhcpServerBudget
