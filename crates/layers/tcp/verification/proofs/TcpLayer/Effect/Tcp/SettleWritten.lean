import Library
import TcpLayer.Effect.Tcp.Settle

/-! # What `Tcp::settle` writes -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- It writes one row, which it resets, after the reset the row owed moved to the host's ring; or nothing. -/
theorem Tcp.settle_written {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {did : Bool} (run : Tcp.settle mem before at_ = ok (did, after)) :
    after = before ∨ ∃ mid found back, (mid = before ∨ Tcp.flush_row_reset mem before at_ = ok mid) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (found, back) ∧
      (found = none ∧ after.rows = back none ∨
        ∃ old row, found = some old ∧ conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst old = ok row ∧ after.rows = back (some row)) := by
  rw [Tcp.settle_eq] at run
  obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => exact .inl (Library.ok_pair_inj run).2.symm
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact .inl (Library.ok_pair_inj run).2.symm
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        refine .inr ⟨_, _, _, .inl rfl, select, ?_⟩
        cases o1 with
        | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨rfl, rfl⟩
        | some old =>
          obtain ⟨_, reset, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact .inr ⟨_, _, rfl, reset, rfl⟩
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · exact .inl (Library.ok_pair_inj run).2.symm
        · obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          refine .inr ⟨_, _, _, .inr flush, select, ?_⟩
          cases o1 with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨rfl, rfl⟩
          | some old =>
            obtain ⟨_, reset, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact .inr ⟨_, _, rfl, reset, rfl⟩

end TcpEffect
