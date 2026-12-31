import RfcFormTcpRowPlaces
import TcpLayer.Effect.Tcp.Refit
import TcpLayer.Top.Join.RowsKept

/-! # A settlement with or without other memory

`net` settles the place of a closed connection with `Tcp::settle`, or with `Tcp::refit` when it puts other memory in
the place. `settleWith_cases` takes the second apart: what `Tcp::settle` does, then other memory in the row. -/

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
  rows : RowsRel mem (fun i old row => row = old ∨ i = at_ ∧ ∃ memory, row = TcpEffect.withMemory old memory) before after

theorem settleWith_cases (laws : TcpStorageLaws mem)
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    (did = false ∧ after = before ∧ (SettleSized mem memoryOf sizes → ¬ LengthsFit sizes)) ∨
      ∃ mid, Tcp.settle mem before at_ = ok (did, mid) ∧ (after = mid ∨ did = true ∧ Refitted mem at_ mid after) := by
  cases sizes with
  | none => exact .inr ⟨after, run, .inl rfl⟩
  | some sizes =>
    rw [settleWith] at run
    cases brought : memoryOf sizes with
    | none => rw [brought] at run; exact .inr ⟨after, run, .inl rfl⟩
    | some replacement =>
      rw [brought] at run
      cases TcpEffect.Tcp.refit_cases run with
      | long readReceive readSend long =>
        refine .inl ⟨rfl, rfl, fun ⟨_, is, ⟨_, receive, receives⟩, ⟨_, send, sends⟩, _⟩ fits => ?_⟩
        cases brought.symm.trans is
        cases Library.ok_inj (readReceive.symm.trans receive)
        cases Library.ok_inj (readSend.symm.trans send)
        rw [receives, sends, show memory.lengths_fit _ _ = ok true from fits] at long
        cases Library.ok_inj long
      | kept settle => exact .inr ⟨_, settle, .inl rfl⟩
      | fitted settle select =>
        exact .inr ⟨_, settle, .inr ⟨rfl, ⟨_, rfl⟩, .of_write laws select rfl (fun _ _ => .inl rfl) (.inr ⟨rfl, _, rfl⟩)⟩⟩
      | empty settle select => exact .inr ⟨_, settle, .inl (by rw [laws.rows.2.2.2 _ _ _ select])⟩

/-- `Tcp::refit` settles the row or does nothing, and no other row is read otherwise than after the settlement. -/
theorem refit_elsewhere (laws : TcpStorageLaws mem) {replacement : memory.RowMemory Bf Rn}
    (run : Tcp.refit mem before at_ replacement = ok (did, after)) :
    after = before ∨ ∃ mid, Tcp.settle mem before at_ = ok (did, mid) ∧ ∀ slot, slot ≠ at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row mid.rows slot := by
  cases TcpEffect.Tcp.refit_cases run with
  | long => exact .inl rfl
  | kept settle => exact .inr ⟨_, settle, fun _ _ => rfl⟩
  | fitted settle select =>
    exact .inr ⟨_, settle, fun slot other => by rw [(laws.rows.2.1 _ _ _ _ select _).2, ite_eq_right other]⟩
  | empty settle select => exact .inr ⟨_, settle, fun _ _ => by rw [laws.rows.2.2.2 _ _ _ select]⟩

/-- A settlement that answers `true` was asked for buffers that are not too long. -/
theorem settleWith_fits (sized : SettleSized mem memoryOf sizes)
    (run : settleWith mem memoryOf before at_ sizes = ok (true, after)) : LengthsFit sizes := by
  cases sizes with
  | none => trivial
  | some sizes =>
    obtain ⟨_, brought, ⟨_, receive, receives⟩, ⟨_, send, sends⟩, -⟩ := sized
    rw [settleWith, brought] at run
    cases TcpEffect.Tcp.refit_cases run with
    | fitted _ _ readReceive readSend fits | empty _ _ readReceive readSend fits =>
      cases Library.ok_inj (readReceive.symm.trans receive)
      cases Library.ok_inj (readSend.symm.trans send)
      rwa [receives, sends] at fits

end TcpLayerTopJoin
