import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Top.Join.ResolutionHost.HostOpen

/-! # A settlement keeps the number of rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

/-- A settlement keeps the number of rows. -/
theorem settle_keeps_count (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact congrArg _ (laws.rows.2.2.2 _ _ _ select)
        | some old =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact (laws.rows.2.1 _ _ _ _ select _).1
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
        · obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          have same := (rowsKept_flush_row_reset laws flush).2.2
          cases o1 with
          | none =>
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact (congrArg _ (laws.rows.2.2.2 _ _ _ select)).trans same
          | some old =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact (laws.rows.2.1 _ _ _ _ select _).1.trans same

#print axioms settle_keeps_count

end TcpTop
