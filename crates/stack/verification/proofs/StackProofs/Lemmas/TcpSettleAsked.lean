import StackProofs.Acceptance.TcpTableMemory
import StackProofs.Effect.Sockets.TcpSettle
import TcpLayer.Top.Join.SettleWith

/-! # A settlement of the table is one of TCP

`tcpSettled_iff`: what the table does to a row is the settlement that TCP's theorem speaks of. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (SettleSized settleWith)
open TcpProtoSpec.HostCalls (RowPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws memoryPlaces)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {did : Bool}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The size of the memory a settlement of the table brings: none, or where a row takes its memory at an open, one that
has no place. -/
def settleSizes (atOpen : Bool) : Option RowPlaces := if atOpen then some (memoryPlaces .NONE) else none

theorem settleSizes_fit (atOpen : Bool) : TcpLayerTopJoin.LengthsFit (settleSizes atOpen) := by
  cases atOpen with
  | false => trivial
  | true =>
    rw [settleSizes, ite_eq_left rfl, TcpLayerTopJoin.lengthsFit_some, sockets.layout.TcpPlaces.NONE]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The memory a settlement brings has the size it names, and the settlement is the one TCP's theorem speaks of. -/
theorem tcpSettled_iff (memory : TcpMemoryLaws tcp) (host : fictionet_layer_tcp.Tcp TM B G C O) :
    ∃ atOpen memoryOf, tcp.AT_OPEN = ok atOpen ∧ SettleSized Mem memoryOf (settleSizes atOpen) ∧
      ∀ {at_ did next}, TcpSettled tcp host at_ did next ↔
        settleWith Mem memoryOf host at_ (settleSizes atOpen) = ok (did, next) := by
  obtain ⟨atOpen, whether⟩ := memory.atOpen
  cases atOpen with
  | false =>
    refine ⟨false, fun _ => none, whether, trivial, fun settled => ?_, .keeps whether⟩
    cases settled with
    | keeps _ settle => exact settle
    | refused gives | gives gives => exact nomatch Library.ok_inj (whether.symm.trans gives)
  | true =>
    obtain ⟨given, _, run, -, has, none_⟩ := memory.rowMemory host.rows .NONE
    obtain ⟨some_, rfl⟩ := none_ whether rfl
    obtain ⟨given, rfl⟩ := Option.isSome_iff_exists.mp some_
    refine ⟨true, fun _ => some given, whether, ⟨_, rfl, has _ rfl⟩, fun settled => ?_, .gives whether run⟩
    cases settled with
    | keeps keeps => exact nomatch Library.ok_inj (whether.symm.trans keeps)
    | refused _ brought => cases (Library.ok_pair_inj (run.symm.trans brought)).1
    | gives _ brought refit =>
      obtain ⟨is, rfl⟩ := Library.ok_pair_inj (run.symm.trans brought)
      cases is
      exact refit

theorem TcpSettled.asked (memory : TcpMemoryLaws tcp) (settled : TcpSettled tcp host at_ did next) :
    ∃ atOpen memoryOf, tcp.AT_OPEN = ok atOpen ∧ SettleSized Mem memoryOf (settleSizes atOpen) ∧
      settleWith Mem memoryOf host at_ (settleSizes atOpen) = ok (did, next) :=
  have ⟨atOpen, memoryOf, whether, sized, is⟩ := tcpSettled_iff memory host
  ⟨atOpen, memoryOf, whether, sized, is.mp settled⟩

end StackEffect
