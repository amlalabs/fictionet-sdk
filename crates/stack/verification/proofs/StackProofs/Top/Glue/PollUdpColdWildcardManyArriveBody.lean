import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow

/-! # Replacing everything but the send queues under any number of wildcards

`ColdWildcardManyBody.with_nonTx` is the frame for a step that touches no send
queue: the caller gives the new `UdpNonTxBody` and `SameSendQueues`. Every
tracked wildcard keeps its row, index, phase, and octets, and a pending local
refusal stays pending. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyNonTx

variable {UM U P Rows Addr : Type}
private abbrev uRowsManyN (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem sameSendQueues_row_before {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (sameTx : SameSendQueues mem r r') {i : Usize} {sk : Socket U P}
    (read : (uRowsManyN mem).row r' i = ok (some sk)) :
    ∃ old, (uRowsManyN mem).row r i = ok (some old) ∧ old.tx = sk.tx ∧ old.wait_v6 = sk.wait_v6 := by
  rcases sameTx i with ⟨_, none'⟩ | ⟨old, new, readOld, readNew, tx, wait⟩
  · rw [read] at none'; cases Library.ok_inj none'
  · obtain rfl := Option.some.inj (Library.ok_inj (readNew.symm.trans read))
    exact ⟨old, readOld, tx.symm, wait.symm⟩

theorem sameSendQueues_row_after {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (sameTx : SameSendQueues mem r r') {i : Usize} {old : Socket U P}
    (read : (uRowsManyN mem).row r i = ok (some old)) :
    ∃ sk, (uRowsManyN mem).row r' i = ok (some sk) ∧ sk.tx = old.tx ∧ sk.wait_v6 = old.wait_v6 := by
  rcases sameTx i with ⟨none', _⟩ | ⟨old', new, readOld, readNew, tx, wait⟩
  · rw [read] at none'; cases Library.ok_inj none'
  · obtain rfl := Option.some.inj (Library.ok_inj (readOld.symm.trans read))
    exact ⟨new, readNew, tx, wait⟩

theorem sameSendQueues_none_before {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (sameTx : SameSendQueues mem r r') {i : Usize}
    (read : (uRowsManyN mem).row r' i = ok none) : (uRowsManyN mem).row r i = ok none := by
  rcases sameTx i with ⟨none', _⟩ | ⟨_, _, _, readNew, _, _⟩
  · exact none'
  · rw [read] at readNew; cases Library.ok_inj readNew

end ColdWildcardManyNonTx

end StackGlue.Poll
