import TcpLayer.Effect.Tcp.SettleRefused
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Top.Join.SettleOthers

/-! # The memory of the rows after a settlement

One that was done leaves the row with the memory it came with (`row_places_fitted`), and every other row as it was. One
that was refused changes nothing. So a settlement that comes with no place gives no row memory (`settle_empties`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopStart (placesOf rowPlaces_of_none rowPlaces_of_read)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {at_ : Usize} {memory : RowPlaces}
  {sizes : Option RowPlaces}

variable (laws : TcpStorageLaws mem)
include laws

/-- Where two hosts have the same row, it has the same memory. -/
theorem row_places_same {one two : Rw} {row : conn.Conn Bf Rn}
    (here : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row one at_ = ok (some row))
    (there : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row two at_ = ok (some row)) :
    rowPlaces mem one at_.val = rowPlaces mem two at_.val := by
  rw [rowPlaces_of_read laws here, rowPlaces_of_read laws there]

/-- A settlement that was done and came with memory leaves the row with it. -/
theorem row_places_fitted (sized : SettleSized mem memoryOf (some memory))
    (run : settleWith mem memoryOf before at_ (some memory) = ok (true, after)) {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some row)) :
    rowPlaces mem after.rows at_.val = memory := by
  obtain ⟨given, brought, has⟩ := sized
  rw [settleWith, brought] at run
  rw [rowPlaces_of_read laws read]
  have fitted {mid : Tcp M Bf Rn Rw Ow} {receive send : Usize}
      (placed : TcpEffect.Tcp.Placed mem at_ given receive send mid after) : placesOf laws row = memory := by
    cases placed with
    | fitted select =>
      rw [(laws.rows.2.1 _ _ _ _ select _).2, ite_eq_left rfl] at read
      cases Library.ok_inj read
      exact (MemoryHas.eq_placesOf laws (by simpa only [TcpEffect.withMemory, TcpEffect.onStorage_storage] using has)).symm
    | empty select =>
      obtain ⟨_, _, none_, lent⟩ := laws.rows.1 _ _
      cases (Library.ok_pair_inj (lent.symm.trans select)).1
      rw [laws.rows.2.2.2 _ _ _ select] at read
      exact nomatch Library.ok_inj (none_.symm.trans read)
  cases TcpEffect.Tcp.refit_cases ((bufLaw laws).as_ref _) ((bufLaw laws).as_ref _) run with
  | settled _ _ placed | rested _ _ _ placed => exact fitted placed

private theorem settle_refused (run : settleWith mem memoryOf before at_ sizes = ok (false, after)) : after = before := by
  rcases settleWith_cases laws run with ⟨-, same, -⟩ | ⟨_, settle, rfl | ⟨no, _⟩⟩ | ⟨no, -⟩
  · exact same
  · exact TcpEffect.Tcp.settle_refused settle
  all_goals cases no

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
    | false => exact settle_refused laws run ▸ was.resolve_left own
    | true =>
      have others := settle_others laws run
      obtain ⟨old, held, same⟩ := others.back i row (slotSome_of_read laws (others.count ▸ counted) read)
      cases same fun is => own ⟨rfl, is⟩
      rw [rowPlaces_of_read laws read, ← rowPlaces_of_read laws held.choose_spec.2.2]
      exact was.resolve_left own

/-- After such a settlement, if it fits, a row that the program let go in TIME-WAIT has no memory. -/
theorem settle_rests_bare {did : Bool}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (sized : SettleSized mem memoryOf (some memory)) (fits : LengthsFit (some memory)) (none_ : ¬ memory.HasMemory)
    (run : settleWith mem memoryOf before at_ (some memory) = ok (did, after)) (rests : PlaceRests mem after at_) :
    ¬ (rowPlaces mem after.rows at_.val).HasMemory := by
  cases did with
  | true => exact settle_empties laws counted sized none_ run (.inl ⟨rfl, rfl⟩)
  | false =>
    exact (settleWith_busy sized run fits ⟨rfl, settle_refused laws run ▸ rests⟩).elim

end TcpTop
