import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Top.Join.SettleWith

/-! # A settlement leaves every other row as it was -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- Every row but the one at `at_` is the row it was, and the table has as many places. -/
abbrev OthersSame (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun i old row => i ≠ at_ → row = old

theorem same_rows (same : after.rows = before.rows) : OthersSame mem at_ before after :=
  RowsRel.of_rows (fun _ _ _ => rfl) same

theorem OthersSame.trans {mid : Tcp M Bf Rn Rw Ow} (first : OthersSame mem at_ before mid)
    (second : OthersSame mem at_ mid after) : OthersSame mem at_ before after :=
  first.comp second fun _ _ _ _ early late other => (late other).trans (early other)

theorem written_back (laws : TcpStorageLaws mem) {old : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw} {row : conn.Conn Bf Rn}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (old, back))
    (wrote : after.rows = back (old.map fun _ => row)) : OthersSame mem at_ before after := by
  cases old with
  | none => exact same_rows (wrote.trans (laws.rows.2.2.2 _ _ _ select))
  | some => exact RowsRel.of_write laws select wrote (fun _ _ _ => rfl) fun other => absurd rfl other

theorem flush_others (laws : TcpStorageLaws mem) (flush : Tcp.flush_row_reset mem before at_ = ok after) :
    OthersSame mem at_ before after := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem before at_ after).mp flush with
  | vacant slot => exact same_rows (laws.rows.2.2.2 _ _ _ slot)
  | quiet slot _ => exact written_back laws slot rfl
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact written_back laws slot rfl

private theorem settle_alone_others (laws : TcpStorageLaws mem) {did : Bool} (run : Tcp.settle mem before at_ = ok (did, after)) :
    OthersSame mem at_ before after := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact same_rows rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact same_rows rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact written_back laws select (row := row) rfl
        | some old =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact written_back laws select rfl
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact same_rows rfl
        · obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          refine (flush_others laws flush).trans ?_
          cases o1 with
          | none =>
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact written_back laws select (row := row) rfl
          | some old =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact written_back laws select rfl

theorem settle_others (laws : TcpStorageLaws mem) {did : Bool}
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) : OthersSame mem at_ before after := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, -, rows⟩⟩
  · exact same_rows rfl
  · exact settle_alone_others laws settle
  · exact (settle_alone_others laws settle).comp rows fun _ _ _ _ first same other =>
      (same.resolve_right fun here => other here.1).trans (first other)

/-- `Tcp::refit` alone, whatever memory it brings. -/
theorem refit_others (laws : TcpStorageLaws mem) {replacement : memory.RowMemory Bf Rn} {did : Bool}
    (run : Tcp.refit mem before at_ replacement = ok (did, after)) : OthersSame mem at_ before after :=
  settle_others (memoryOf := fun _ => some replacement) (sizes := some ⟨0#usize, 0#usize, 0#usize, 0#usize⟩) laws run

#print axioms settle_others

end TcpTop
