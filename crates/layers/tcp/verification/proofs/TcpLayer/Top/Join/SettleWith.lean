import RfcFormTcpRowPlaces
import TcpLayer.Effect.Tcp.Refit
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Top.Join.RowsKept

/-! # A settlement with or without other memory

`net` settles the place of a closed connection with `Tcp::settle`, or with `Tcp::refit` when it puts other memory in
the place. `settleWith_cases` takes the second apart: what `Tcp::settle` does, then other memory in the row. A row that
`Rests` gets the memory with no settlement. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize} {did : Bool} {sizes : Option RowPlaces}

/-- A settlement of the place `at_`: `Tcp::settle`, or `Tcp::refit` with the memory that has the size asked for, when
there is some. -/
def settleWith (mem : memory.Memory M Bf Rn Rw Ow) (memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn))
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) : Option RowPlaces → Result (Bool × Tcp M Bf Rn Rw Ow)
  | none => Tcp.settle mem s at_
  | some sizes => match memoryOf sizes with
    | none => Tcp.settle mem s at_
    | some replacement => Tcp.refit mem s at_ replacement

/-- Memory comes with a settlement that names a size, and has that size. -/
def SettleSized (mem : memory.Memory M Bf Rn Rw Ow) (memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)) :
    Option RowPlaces → Prop
  | none => True
  | some sizes => ∃ replacement, memoryOf sizes = some replacement ∧
      MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes

/-- Neither buffer asked for is too long. -/
def LengthsFit : Option RowPlaces → Prop
  | none => True
  | some sizes => memory.lengths_fit sizes.receive_bytes sizes.send_bytes = ok true

theorem lengthsFit_some {sizes : RowPlaces} : LengthsFit (some sizes) ↔
    sizes.receive_bytes.val ≤ Usize.max / 2 ∧ sizes.send_bytes.val ≤ Usize.max / 2 := by
  rw [LengthsFit, TcpEffect.lengths_fit_effect, ← TcpEffect.maxHalf_val]
  exact ⟨fun fit => fit.mp rfl, iff_of_true rfl⟩

/-- The row at `at_` got other memory, and nothing else changed. -/
structure Refitted (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (before after : Tcp M Bf Rn Rw Ow) : Prop where
  host : ∃ rows, after = { before with rows }
  rows : RowsRel mem (fun i old row => row = old ∨
    i = at_ ∧ ∃ memory receive send, row = TcpEffect.withMemory old memory receive send) before after

/-- The program let the connection of the place `at_` go, and it is in TIME-WAIT. -/
def PlaceRests (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) : Prop :=
  ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧ TcpEffect.Rests row

/-- The holders of the rows stay. -/
theorem Refitted.kept (step : Refitted mem at_ before after) : RowsKept mem before after :=
  step.rows.mono fun _ old _ same => by
    obtain rfl | ⟨-, _, _, _, rfl⟩ := same
    · exact .refl _
    · unfold TcpEffect.withMemory TcpEffect.onStorage
      split
      · exact ⟨⟨.of_eq rfl, .refl _, .inr rfl, fun _ _ => rfl⟩, le_rfl⟩
      · exact ⟨⟨⟨rfl, rfl, id, id, fun _ _ => rfl, fun _ _ => rfl, fun past => .inr ⟨past, le_rfl⟩, .refl _⟩, .refl _, .inr rfl,
          fun _ _ => rfl⟩, Nat.zero_le _⟩

private theorem placed_cases (laws : TcpStorageLaws mem) {replacement : memory.RowMemory Bf Rn} {receive send : Usize}
    (placed : TcpEffect.Tcp.Placed mem at_ replacement receive send before after) :
    after = before ∨ Refitted mem at_ before after := by
  cases placed with
  | fitted select =>
    exact .inr ⟨⟨_, rfl⟩, .of_write laws select rfl (fun _ _ => .inl rfl) (.inr ⟨rfl, _, _, _, rfl⟩)⟩
  | empty select => exact .inl (by rw [laws.rows.2.2.2 _ _ _ select])

theorem settleWith_cases (laws : TcpStorageLaws mem)
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    (did = false ∧ after = before ∧ (SettleSized mem memoryOf sizes → ¬ LengthsFit sizes)) ∨
      (∃ mid, Tcp.settle mem before at_ = ok (did, mid) ∧ (after = mid ∨ did = true ∧ Refitted mem at_ mid after)) ∨
      did = true ∧ sizes.isSome ∧ PlaceRests mem before at_ ∧ Refitted mem at_ before after := by
  cases sizes with
  | none => exact .inr (.inl ⟨after, run, .inl rfl⟩)
  | some sizes =>
    rw [settleWith] at run
    cases brought : memoryOf sizes with
    | none => rw [brought] at run; exact .inr (.inl ⟨after, run, .inl rfl⟩)
    | some replacement =>
      rw [brought] at run
      have readReceive := (bufLaw laws).as_ref replacement.receive
      have readSend := (bufLaw laws).as_ref replacement.send
      cases TcpEffect.Tcp.refit_cases readReceive readSend run with
      | long long =>
        refine .inl ⟨rfl, rfl, fun ⟨_, is, ⟨_, receive, receives⟩, ⟨_, send, sends⟩, _⟩ fits => ?_⟩
        cases brought.symm.trans is
        cases Library.ok_inj (readReceive.symm.trans receive)
        cases Library.ok_inj (readSend.symm.trans send)
        rw [receives, sends, show memory.lengths_fit _ _ = ok true from fits] at long
        cases Library.ok_inj long
      | kept settle => exact .inr (.inl ⟨_, settle, .inl rfl⟩)
      | settled _ settle placed =>
        exact .inr (.inl ⟨_, settle, (placed_cases laws placed).imp_right fun step => ⟨rfl, step⟩⟩)
      | rested _ slot rests placed =>
        refine .inr (.inr ⟨rfl, rfl, ⟨_, slot, rests⟩, (placed_cases laws placed).elim (fun same => ?_) id⟩)
        exact same ▸ ⟨⟨_, rfl⟩, .of_rows (fun _ _ => .inl rfl) rfl⟩

/-- `Tcp::refit` settles the row or does nothing, and no other row is read otherwise than after the settlement. -/
theorem refit_elsewhere (laws : TcpStorageLaws mem) {replacement : memory.RowMemory Bf Rn}
    (run : Tcp.refit mem before at_ replacement = ok (did, after)) :
    ∃ mid, (mid = before ∨ Tcp.settle mem before at_ = ok (did, mid)) ∧ ∀ slot, slot ≠ at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row mid.rows slot := by
  have elsewhere {mid receive send} (placed : TcpEffect.Tcp.Placed mem at_ replacement receive send mid after) (slot : Usize)
      (other : slot ≠ at_) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row mid.rows slot := by
    cases placed with
    | fitted select => rw [(laws.rows.2.1 _ _ _ _ select _).2, ite_eq_right other]
    | empty select => rw [laws.rows.2.2.2 _ _ _ select]
  cases TcpEffect.Tcp.refit_cases ((bufLaw laws).as_ref _) ((bufLaw laws).as_ref _) run with
  | long => exact ⟨_, .inl rfl, fun _ _ => rfl⟩
  | kept settle => exact ⟨_, .inr settle, fun _ _ => rfl⟩
  | settled _ settle placed => exact ⟨_, .inr settle, elsewhere placed⟩
  | rested _ _ _ placed => exact ⟨_, .inl rfl, elsewhere placed⟩

/-- A settlement that answers `true` was asked for buffers that are not too long. -/
theorem settleWith_fits (sized : SettleSized mem memoryOf sizes)
    (run : settleWith mem memoryOf before at_ sizes = ok (true, after)) : LengthsFit sizes := by
  cases sizes with
  | none => trivial
  | some sizes =>
    obtain ⟨_, brought, ⟨_, receive, receives⟩, ⟨_, send, sends⟩, -⟩ := sized
    rw [settleWith, brought] at run
    cases TcpEffect.Tcp.refit_cases receive send run with
    | settled fits | rested fits => rwa [receives, sends] at fits

/-- A settlement that answers `false` came with no memory, or with buffers that are too long, or the row does not rest. -/
theorem settleWith_busy (sized : SettleSized mem memoryOf sizes)
    (run : settleWith mem memoryOf before at_ sizes = ok (false, after)) (fits : LengthsFit sizes) :
    ¬ (sizes.isSome ∧ PlaceRests mem before at_) := by
  rintro ⟨given, row, read, rests⟩
  obtain ⟨asked, rfl⟩ := Option.isSome_iff_exists.mp given
  obtain ⟨_, brought, ⟨_, receive, receives⟩, ⟨_, send, sends⟩, -⟩ := sized
  rw [settleWith, brought] at run
  cases TcpEffect.Tcp.refit_cases receive send run with
  | long long =>
    rw [receives, sends, show memory.lengths_fit _ _ = ok true from fits] at long
    cases Library.ok_inj long
  | kept _ busy => exact busy row read rests

end TcpLayerTopJoin
