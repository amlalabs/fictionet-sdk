import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakePredictedStateAck

/-! # A declined `Tcp::take_predicted_state_ack` writes its row back as it was

`take_predicted_state_ack` declines a segment (`none`) before it reads a row when
the octets are shorter than the fixed header, and otherwise takes the row at
`at` out with `row_mut` and puts it back on every exit. When it declines, the
row it puts back is the row it took out: the state, the idle mark and the
agreed options it rebuilt on the way are the ones it read.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakePredictedStateAckDeclined

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A conditional that answered `r` took one of its branches. -/
private theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

open Lean Elab Tactic Meta in
/-- Split every pair in the context into its two parts. -/
elab "split_pairs'" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let g ← getMainGoal
      let found ← g.withContext do
        for ldecl in (← getLCtx) do
          if ldecl.isImplementationDetail then continue
          let ty ← instantiateMVars ldecl.type
          if ty.isAppOfArity ``Prod 2 then return some ldecl.fvarId
        return none
      match found with
      | none => pure ()
      | some fv =>
        let subgoals ← g.cases fv
        replaceMainGoal (subgoals.toList.map (·.mvarId))
        loop fuel
  loop 16

set_option hygiene false in
/-- Walk `h : <do block> = ok (none, s2)` down to its exits: an exit answering
`some` contradicts it, an exit answering `none` puts back the row as it was. -/
local macro "walk" : tactic => `(tactic| (
  repeat' (first
    | with_reducible (have hp := (Library.ok_pair_inj h).1; contradiction)
    | with_reducible (have hp := Library.ok_pair_inj h; obtain ⟨-, rfl⟩ := hp); rfl
    | with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs'
    | with_reducible (have hi := ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hi := ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs'
    | (split at h))))

/-- A declined `take_predicted_state_ack` leaves the host as it was, or puts back
the row it took out. -/
theorem take_predicted_state_ack_declined (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8)
    (now : U64) (s2 : Tcp M Bf Rn Rw Ow)
    (h : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (none, s2)) :
    s2 = s ∨ ∃ o back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (o, back) ∧ s2 = { s with rows := back o } := by
  rw [TcpEffect.Tcp.take_predicted_state_ack_eq] at h
  rcases ite_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl (Library.ok_pair_inj h).2.symm
  right
  iterate 12 (obtain ⟨_, _, h⟩ := Library.bind_ok_inv h)
  obtain ⟨⟨o, back⟩, hmut, -⟩ := Library.bind_ok_inv h
  refine ⟨o, back, hmut, ?_⟩
  rw [hmut, bind_ok] at h
  cases o with
  | none =>
    exact (Library.ok_pair_inj h).2.symm
  | some row =>
    obtain ⟨⟨st, b⟩, hst, h⟩ := Library.bind_ok_inv h
    have hs : st = row.incarnation.state := by
      clear h; cases hx : row.incarnation.state <;> simp only [hx] at hst <;>
        exact (Library.ok_pair_inj hst).1.symm
    subst hs
    iterate 8 (obtain ⟨_, _, h⟩ := Library.bind_ok_inv h)
    obtain ⟨⟨i15, b1⟩, hidle, h⟩ := Library.bind_ok_inv h
    have hi : i15 = row.incarnation.idle := by
      clear h; cases hx : row.incarnation.idle <;> simp only [hx] at hidle <;>
        exact (Library.ok_pair_inj hidle).1.symm
    subst hi
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    rcases ite_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨⟨a, opt_ok, opt_sum, stamps⟩, hopts, h⟩ := Library.bind_ok_inv h
      have ha : a = row.incarnation.agreed := by
        clear h
        rcases ite_cases hopts with ⟨-, hopts⟩ | ⟨-, hopts⟩
        · iterate 8 (obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts)
          obtain ⟨⟨ok_ts, ts⟩, -, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨⟨b5, i7, o3⟩, -, hopts⟩ := Library.bind_ok_inv hopts
          exact (Library.ok_pair_inj hopts).1.symm
        · obtain ⟨⟨s1, b4⟩, hstamps, hopts⟩ := Library.bind_ok_inv hopts
          have hs1 : s1 = row.incarnation.agreed.stamps := by
            clear hopts; cases hx : row.incarnation.agreed.stamps <;> simp only [hx] at hstamps <;>
              exact (Library.ok_pair_inj hstamps).1.symm
          subst hs1
          exact (Library.ok_pair_inj hopts).1.symm
      subst ha
      walk
    · exact (Library.ok_pair_inj h).2.symm

end TcpLayerTakePredictedStateAckDeclined
