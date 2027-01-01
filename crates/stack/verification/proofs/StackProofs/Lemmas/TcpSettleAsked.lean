import StackProofs.Acceptance.TcpTableMemory
import StackProofs.Effect.Sockets.TcpSettle
import TcpLayer.Top.Calls.RowMemory
import TcpLayer.Top.Join.SettleOthers

/-! # A settlement of the table is one or two of TCP

The row first gives back the memory it needs no more: TCP is asked to put memory that has no place in the row
(`TcpGaveBack.asked`). Then it is settled. So what both settlements of TCP keep, the table's keeps (`TcpSettled.keep`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LengthsFit SettleSized settleWith)
open TcpProtoSpec.HostCalls (RowPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws memoryPlaces)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {did : Bool}

local notation "Host" => fictionet_layer_tcp.Tcp TM B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The size of memory that has no place. -/
abbrev noPlaces : RowPlaces := memoryPlaces .NONE

theorem noPlaces_fit : LengthsFit (some noPlaces) := by
  rw [TcpLayerTopJoin.lengthsFit_some, noPlaces, sockets.layout.TcpPlaces.NONE]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem noPlaces_bare : ¬ noPlaces.HasMemory := by
  rw [noPlaces, sockets.layout.TcpPlaces.NONE]
  simp [RowPlaces.HasMemory]

/-- A row with no memory to give back is as it was. Else TCP was asked to put memory that has no place in it. -/
theorem TcpGaveBack.asked (memory : TcpMemoryLaws tcp) (back : TcpGaveBack tcp host at_ next) :
    (next = host ∧ (tcp.AT_OPEN = ok true → fictionet_layer_tcp.Tcp.has_memory Mem host at_ = ok false)) ∨
      tcp.AT_OPEN = ok true ∧ ∃ memoryOf did, SettleSized Mem memoryOf (some noPlaces) ∧
        settleWith Mem memoryOf host at_ (some noPlaces) = ok (did, next) := by
  cases back with
  | keeps keeps => exact .inl ⟨rfl, fun gives => nomatch Library.ok_inj (keeps.symm.trans gives)⟩
  | bare _ none_ => exact .inl ⟨rfl, fun _ => none_⟩
  | offers gives _ fitted =>
    obtain ⟨_, _, run, -, has, none_⟩ := memory.rowMemory host.rows .NONE
    obtain ⟨some_, rfl⟩ := none_ gives rfl
    cases fitted with
    | refused refused => cases Library.ok_pair_inj (run.symm.trans refused) |>.1; cases some_
    | @fits new _ did _ given refit =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans given)
      exact .inr ⟨gives, fun _ => some new, did, ⟨_, rfl, has _ rfl⟩, refit⟩

/-- What a settlement of TCP keeps, a row that gives its memory back keeps. -/
theorem TcpGaveBack.keep {I : Host → Prop} (memory : TcpMemoryLaws tcp)
    (settle : ∀ {a b did memoryOf sizes}, I a → SettleSized Mem memoryOf sizes →
      settleWith Mem memoryOf a at_ sizes = ok (did, b) → I b)
    (back : TcpGaveBack tcp host at_ next) (held : I host) : I next := by
  obtain ⟨rfl, -⟩ | ⟨-, _, _, sized, run⟩ := back.asked memory
  · exact held
  · exact settle held sized run

theorem TcpSettled.keep {I : Host → Prop} (memory : TcpMemoryLaws tcp)
    (settle : ∀ {a b did memoryOf sizes}, I a → SettleSized Mem memoryOf sizes →
      settleWith Mem memoryOf a at_ sizes = ok (did, b) → I b)
    (settled : TcpSettled tcp host at_ did next) (held : I host) : I next := by
  obtain ⟨back, run⟩ := settled
  exact settle (memoryOf := fun _ => none) (sizes := none) (back.keep memory settle held) trivial run

variable (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

/-- Every other row stays. -/
theorem TcpSettled.others (memory : TcpMemoryLaws tcp) (settled : TcpSettled tcp host at_ did next) :
    TcpTop.OthersSame Mem at_ host next :=
  settled.keep memory (fun held _ run => held.trans (TcpTop.settle_others laws run)) (TcpTop.same_rows rfl)

end StackEffect
