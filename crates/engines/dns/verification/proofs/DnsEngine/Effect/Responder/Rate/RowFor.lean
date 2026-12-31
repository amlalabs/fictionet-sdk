import CoreProofs.Lemmas.AddressSame
import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `responder::rate::row_for`, the one place proofs read it

`row_for rows prefix` is the place of `prefix`'s account, or else of the row that was used least recently. A free row counts as used at turn 0. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address)
open responder.rate (Account)

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The row holds the account of this prefix. -/
def Holds (at_ : Address) (row : Account) : Prop := row.turn.val ≠ 0 ∧ row.prefix = at_

/-- The row to take for a prefix that has no account among `rows`. -/
def Oldest (rows : List Account) (old : Account) : Prop := ∀ row ∈ rows, old.turn.val ≤ row.turn.val

/-- What `row_for` finds for a prefix: its account; or the row to take; or no row, when all were used at the last turn there is. -/
def Found (rows : List Account) (at_ : Address) (place : Nat) : Prop :=
  (∃ old, rows[place]? = some old ∧ Holds at_ old) ∨ (∀ row ∈ rows, ¬ Holds at_ row) ∧
    ((rows.length ≤ place ∧ ∀ row ∈ rows, row.turn.val = U64.max) ∨ ∃ old, rows[place]? = some old ∧ Oldest rows old)

private theorem row_for_loop_spec (rows : Slice Account) (at_ : Address) (oldest : Usize) (turn : U64) («at» : Usize)
    (none : ∀ i < «at».val, ∀ row, rows.val[i]? = some row → ¬ Holds at_ row ∧ turn.val ≤ row.turn.val)
    (is : oldest.val = rows.val.length ∧ turn = core.num.U64.MAX ∨ ∃ old, rows.val[oldest.val]? = some old ∧ old.turn = turn) :
    responder.rate.row_for_loop rows at_ oldest turn «at» ⦃ place => Found rows.val at_ place.val ⦄ := by
  rw [responder.rate.row_for_loop]
  split
  · step
    have on : ¬ Holds at_ row → (do
        let (oldest1, turn1) ← if row.turn < turn then ok («at», row.turn) else ok (oldest, turn)
        let next ← «at» + 1#usize
        responder.rate.row_for_loop rows at_ oldest1 turn1 next) ⦃ place => Found rows.val at_ place.val ⦄ := fun other => by
      split <;> step* <;> grind
    split
    · simp only [AddressSame.address_eq, bind_ok, decide_eq_true_eq]
      split
      · exact (WP.spec_ok _).mpr (.inl ⟨row, by grind, by simp_all [Holds]⟩)
      · exact on (by simp_all [Holds])
    · exact on (by simp_all [Holds])
  · refine (WP.spec_ok _).mpr (.inr ?_)
    have all : ∀ row ∈ rows.val, ¬ Holds at_ row ∧ turn.val ≤ row.turn.val := fun row member => by
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
      exact none i (by grind) row at_
    refine ⟨fun row member => (all row member).1, is.imp (fun ⟨past, last⟩ => ⟨past.ge, fun row member => ?_⟩)
      fun ⟨old, there, same⟩ => ⟨old, there, fun row member => ?_⟩⟩
    · have := (all row member).2
      simp [last, core.num.U64.MAX, U64.rMax] at this
      scalar_tac
    · exact same ▸ (all row member).2
termination_by rows.val.length - «at».val
decreasing_by all_goals scalar_tac

theorem row_for_ok (rows : Slice Account) (at_ : Address) : ∃ place, responder.rate.row_for rows at_ = ok place ∧ Found rows.val at_ place.val :=
  Lib.ok_of_spec (row_for_loop_spec rows at_ (Slice.len rows) core.num.U64.MAX 0#usize (by simp) (.inl (by simp)))

end DnsEffect.Responder.Rate
