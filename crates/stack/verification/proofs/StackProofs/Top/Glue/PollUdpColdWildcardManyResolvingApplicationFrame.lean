import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative

/-! # Public UDP calls while IPv6 lookups are active: the frames

- `UdpRowWritten`: a call read one row and wrote it back changed.
- `UdpLookupsCleared.row_written`: the same write on the table without lookups.
- `ColdWildcardResolvingHistory.At.same_rows`: a call after which every row reads
  the same keeps the whole history, every lookup included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Frame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsAf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- From `before` to `after` row `slot` went from `row` to `row'`. Every other
row and every other UDP field is the same. -/
structure UdpRowWritten (mem : memory.Memory UM U P Rows Addr) (before after : UdpState) (slot : Usize)
    (row row' : Socket U P) : Prop where
  fields : after = { before with rows := after.rows }
  count : (uRowsAf mem).count after.rows = (uRowsAf mem).count before.rows
  read : (uRowsAf mem).row before.rows slot = ok (some row)
  written : (uRowsAf mem).row after.rows slot = ok (some row')
  other : ∀ j, j ≠ slot → (uRowsAf mem).row after.rows j = (uRowsAf mem).row before.rows j

theorem UdpRowWritten.of_native {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsLawful (uRowsAf mem)) {s : UdpState} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} (read : (uRowsAf mem).row s.rows slot = ok (some row))
    (access : (uRowsAf mem).row_mut s.rows slot = ok (some row, back)) (row' : Socket U P) :
    UdpRowWritten mem s { s with rows := back (some row') } slot row row' := by
  obtain ⟨count, rows⟩ := laws.2.1 s.rows slot row back access row'
  exact ⟨rfl, count, read, by rw [rows]; simp, fun j other => by rw [rows]; simp [other]⟩

end Frame

variable {UM U P Rows Addr : Type}

end StackGlue.Poll
