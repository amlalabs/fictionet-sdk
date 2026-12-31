import TcpLayer.Effect.Tcp.SettleRefused
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Top.Join.SettleOthers

/-! # The memory of the rows after a settlement

One that was done leaves the row with the memory it came with (`row_places_fitted`), and every other row as it was. One
that was refused changes nothing. So a settlement that comes with no place gives no row memory (`settle_empties`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopStart (rowPlaces_of_none rowPlaces_of_read)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {at_ : Usize} {memory : RowPlaces}

variable (laws : TcpStorageLaws mem)
include laws

/-- A settlement that was done and came with memory leaves the row with it. -/
theorem row_places_fitted (sized : SettleSized mem memoryOf (some memory))
    (run : settleWith mem memoryOf before at_ (some memory) = ok (true, after)) {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some row)) :
    rowPlaces mem after.rows at_.val = memory := by
  obtain ⟨given, brought, has⟩ := sized
  rw [settleWith, brought] at run
  rw [rowPlaces_of_read laws read]
  cases TcpEffect.Tcp.refit_cases run with
  | fitted _ select =>
    rw [(laws.rows.2.1 _ _ _ _ select _).2, ite_eq_left rfl] at read
    cases Library.ok_inj read
    exact (MemoryHas.eq_placesOf laws has).symm
  | empty _ select =>
    obtain ⟨_, _, none_, lent⟩ := laws.rows.1 _ _
    cases (Library.ok_pair_inj (lent.symm.trans select)).1
    rw [laws.rows.2.2.2 _ _ _ select] at read
    exact nomatch Library.ok_inj (none_.symm.trans read)

/-- After a settlement that came with no place, the row it settled has no memory, nor has one that had none. -/
theorem settle_empties {did : Bool}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (sized : SettleSized mem memoryOf (some memory)) (none_ : ¬ memory.HasMemory)
    (run : settleWith mem memoryOf before at_ (some memory) = ok (did, after)) {i : Usize}
    (was : did = true ∧ i = at_ ∨ ¬ (rowPlaces mem before.rows i.val).HasMemory) :
    ¬ (rowPlaces mem after.rows i.val).HasMemory := by
  obtain ⟨found, _, read, _⟩ := laws.rows.1 after.rows i
  cases found with
  | none => rw [rowPlaces_of_none read]; simp [RowPlaces.HasMemory]
  | some row =>
    by_cases own : did = true ∧ i = at_
    · obtain ⟨rfl, rfl⟩ := own
      rw [row_places_fitted laws sized run read]
      exact none_
    cases did with
    | false =>
      rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨no, _⟩⟩
      · exact was.resolve_left own
      · cases TcpEffect.Tcp.settle_refused settle
        exact was.resolve_left own
      · cases no
    | true =>
      have others := settle_others laws run
      obtain ⟨old, held, same⟩ := others.back i row (slotSome_of_read laws (others.count ▸ counted) read)
      cases same fun is => own ⟨rfl, is⟩
      rw [rowPlaces_of_read laws read, ← rowPlaces_of_read laws held.choose_spec.2.2]
      exact was.resolve_left own

end TcpTop
