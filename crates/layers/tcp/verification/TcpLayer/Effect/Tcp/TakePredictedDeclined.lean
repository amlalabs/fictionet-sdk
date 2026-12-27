import Library
import FictionetLayerTcp
import StorageLaws
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAckDeclined

/-! # A declined `Tcp::take_predicted` writes its row back as it was

`take_predicted` takes the row at `at` out with `row_mut` and puts it back on every
exit. When it declines the segment (`none`), the row it puts back is the row
it took out: every field it rebuilt on the way (the state, the FIN, the idle
mark, the agreed options) is the one it read. On a row in SYN-RECEIVED,
FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK whose guard it turns away, it
then hands the host to `take_predicted_state_ack`, which may take the row out and
put it back a second time (`TcpLayerTakePredictedStateAckDeclined`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakePredictedDeclined

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A conditional that answered `r` took one of its branches. -/
private theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

open Lean Elab Tactic Meta in
/-- Split every pair in the context into its two parts, so a `let (a, b) := p`
in a hypothesis reads its parts. -/
elab "split_pairs" : tactic => do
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
/-- Walk a hypothesis `h : <do block> = ok (none, s2)` down to its exits: an
exit answering `some` contradicts it, an exit answering `none` must put back
the row as it was. -/
local macro "walk" : tactic => `(tactic| (
  repeat' (first
    | with_reducible (have hp := (Library.ok_pair_inj h).1; contradiction)
    | with_reducible (have hp := Library.ok_pair_inj h; obtain ⟨-, rfl⟩ := hp); exact Or.inl rfl
    | with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs
    | with_reducible (have hi := ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hi := ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs
    | (split at h))))

/-- A declined `take_predicted` puts back the row it took out, or, on a row whose
guard it turned away in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or
LAST-ACK, puts it back and then puts back what a second `row_mut` read. -/
theorem take_predicted_declined (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8)
    (seq_wire ack_wire w3 w4 : U32) (data_offset header_len : Usize) (flags : U8)
    (window : U16) (now : U64) (s2 : Tcp M Bf Rn Rw Ow)
    (h : Tcp.take_predicted mem s at_ bytes seq_wire ack_wire w3 w4 data_offset header_len flags window
      now = ok (none, s2)) :
    ∃ o back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (o, back) ∧ (s2 = { s with rows := back o } ∨
        ∃ row o' back', o = some row ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some row)) at_ =
            ok (o', back') ∧ s2 = { s with rows := back' o' }) := by
  rw [TcpEffect.Tcp.take_predicted_eq] at h
  obtain ⟨⟨o, back⟩, hmut, -⟩ := Library.bind_ok_inv h
  refine ⟨o, back, hmut, ?_⟩
  rw [hmut, bind_ok] at h
  cases o with
  | none =>
    exact Or.inl (Library.ok_pair_inj h).2.symm
  | some row =>
    obtain ⟨⟨st, b⟩, hst, h⟩ := Library.bind_ok_inv h
    have hs : st = row.incarnation.state := by
      clear h; cases hx : row.incarnation.state <;> simp only [hx] at hst <;>
        exact (Library.ok_pair_inj hst).1.symm
    subst hs
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨f, b1⟩, hfin, h⟩ := Library.bind_ok_inv h
    have hf : f = row.incarnation.send.fin := by
      clear h; cases hx : row.incarnation.send.fin <;> simp only [hx] at hfin <;>
        exact (Library.ok_pair_inj hfin).1.symm
    subst hf
    obtain ⟨⟨i2, b2⟩, hidle, h⟩ := Library.bind_ok_inv h
    have hi : i2 = row.incarnation.idle := by
      clear h; cases hx : row.incarnation.idle <;> simp only [hx] at hidle <;>
        exact (Library.ok_pair_inj hidle).1.symm
    subst hi
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    rcases ite_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨⟨a, opt_ok, opt_sum, stamps⟩, hopts, h⟩ := Library.bind_ok_inv h
      have ha : a = row.incarnation.agreed := by
        clear h
        rcases ite_cases hopts with ⟨-, hopts⟩ | ⟨-, hopts⟩
        · obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨⟨ok_ts, ts⟩, -, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨_, _, hopts⟩ := Library.bind_ok_inv hopts
          obtain ⟨⟨b5, i7, o3⟩, -, hopts⟩ := Library.bind_ok_inv hopts
          all_goals exact (Library.ok_pair_inj hopts).1.symm
        · obtain ⟨⟨s1, b4⟩, hstamps, hopts⟩ := Library.bind_ok_inv hopts
          have hs1 : s1 = row.incarnation.agreed.stamps := by
            clear hopts; cases hx : row.incarnation.agreed.stamps <;> simp only [hx] at hstamps <;>
              exact (Library.ok_pair_inj hstamps).1.symm
          subst hs1
          exact (Library.ok_pair_inj hopts).1.symm
      subst ha
      walk
    · obtain ⟨b4, -, h⟩ := Library.bind_ok_inv h
      rcases ite_cases h with ⟨-, h⟩ | ⟨-, h⟩
      · rcases TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_declined mem _ at_ bytes now s2 h
          with e | ⟨o', back', hmut', e⟩
        · exact Or.inl e
        · exact Or.inr ⟨row, o', back', rfl, hmut', e⟩
      · exact Or.inl (Library.ok_pair_inj h).2.symm

/-- After a declined `take_predicted`, over lawful rows, the host reads as it did:
the same count and the same row in every place. -/
theorem take_predicted_declined_rows
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8)
    (seq_wire ack_wire w3 w4 : U32) (data_offset header_len : Usize) (flags : U8)
    (window : U16) (now : U64) (s2 : Tcp M Bf Rn Rw Ow)
    (h : Tcp.take_predicted mem s at_ bytes seq_wire ack_wire w3 w4 data_offset header_len flags window
      now = ok (none, s2)) :
    { s2 with rows := s.rows } = s ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨o, back, hmut, e | ⟨row, o', back', rfl, hmut', rfl⟩⟩ := take_predicted_declined mem s at_ bytes
    seq_wire ack_wire w3 w4 data_offset header_len flags window now s2 h
  swap
  · refine ⟨rfl, ?_⟩
    obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.1 s.rows at_
    rw [hmut] at hmut0
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj hmut0
    obtain ⟨hcnt, hread⟩ := laws.2.1 s.rows at_ row back hmut row
    have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) at_ =
        ok (some row) := by rw [hread at_]; simp
    obtain ⟨o1, back1, hrow1', hmut1⟩ := laws.1 (back (some row)) at_
    rw [hmut'] at hmut1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut1
    rw [hrow1] at hrow1'
    obtain rfl := Library.ok_inj hrow1'
    obtain ⟨hcnt', hread'⟩ := laws.2.1 (back (some row)) at_ row back' hmut' row
    refine ⟨hcnt'.trans hcnt, fun j => ?_⟩
    rw [hread' j]
    by_cases hj : j = at_
    · subst hj; simp [hrow0]
    · simp only [hj, ↓reduceIte]; rw [hread j]; simp [hj]
  subst e
  refine ⟨rfl, ?_⟩
  cases o with
  | none =>
    have same := laws.2.2.2 s.rows at_ back hmut
    rw [same]
    exact ⟨rfl, fun _ => rfl⟩
  | some row =>
    obtain ⟨o', back', hrow, hmut'⟩ := laws.1 s.rows at_
    rw [hmut] at hmut'
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj hmut'
    obtain ⟨hcnt, hread⟩ := laws.2.1 s.rows at_ row back hmut row
    refine ⟨hcnt, fun j => ?_⟩
    rw [hread j]
    by_cases hj : j = at_
    · subst hj; simp [hrow]
    · simp [hj]

end TcpLayerTakePredictedDeclined
