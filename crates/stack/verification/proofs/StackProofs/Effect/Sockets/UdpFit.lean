import StackProofs.Acceptance.UdpTableMemory
import StackProofs.Effect.Sockets.UdpAdd
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import UdpLayer.Top.RefitRow

/-! # The row that `add` asks queues for -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The row, if it is idle, got the queues unless the storage refused them. -/
theorem UdpRowFitted.refit (rows : RowsLawful (udpRowsOf udp)) (memory : UdpMemoryLaws udp)
    {host next : fictionet_layer_udp.Udp UM U P Rows Addr} {at_ : Usize} {sizes : fictionet_layer_udp.memory.QueueSizes}
    (size : SizesFit sizes) {did : Bool} (fitted : UdpRowFitted udp host at_ sizes did next) :
    TableRefit (udpMemOf udp) sizes at_ did host next ∧ (did = false →
      (∃ rows, udp.row_memory host.rows sizes = ok (none, rows) ∧ next = { host with rows }) ∨
        ∀ old, (udpRowsOf udp).row host.rows at_ = ok (some old) → old.port ≠ 0#u16 ∨ old.tx.len ≠ 0#usize) := by
  obtain ⟨_, _, asked, agree, has, -⟩ := memory.rowMemory host.rows sizes
  cases fitted with
  | refused ran =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (asked.symm.trans ran)
    exact ⟨⟨rfl, agree.count, fun i _ => agree.row i, by simpa using agree.row at_⟩, fun _ => .inl ⟨_, ran, rfl⟩⟩
  | fits ran refit =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (asked.symm.trans ran)
    exact (refit_row rows size agree (has _ rfl) refit).imp_right fun busy no => .inr (busy no)

end StackEffect
