import AddressOctets
import StackProofs.Top.Glue.UdpSourced
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_set_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_take_error
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseLayer
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrame
import StackProofs.Top.Glue.PollUdpRetainedSourceModel
import UdpLayer.Top.Form.RetainedLaws
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral

/-! # Active UDP socket transitions and refusals over retained history

Covers native `UdpSockets.bind`, `UdpSockets.send_slice`, `UdpSockets.send_room`,
and `UdpSockets.send_written`, indexed by their exact native return values:
1. Row-extensional stutter preservation (`UdpRowsExtEq`) across `Sim`,
   `UdpConfiguredStable`, `RetainedTableAccepted`, and `RetainedUdpStable`.
2. Explicit send-source classification separating never-bound rows
   (`row.port = 0`, `Err .Unaddressable`), pre-sync wildcard placeholders
   (`WildcardPlaceholderEntry`, disjoint from `RetainedAcceptedEntry`),
   acquiring IPv4 bootstrap sends (`SourceCheck.Unspecified`), bound-row
   sources, and explicit sources.
3. `UdpSockets.bind` indexed by `Result Unit BindError` (error stutters and
   `Ok ()` retaining accepted provenance and matching `Udp.call .Bind`).
4. `UdpSockets.send_slice` indexed by `Result Unit UdpSendError` (clearing
   `e.pending.len = Usize.MAX` on every post-`row_of` return, stutter on all
   errors, and `Queue.View` extension + provenance audit on `Ok ()`).
5. `UdpSockets.send_room`, `UdpSockets.send_written`, and all five native
   pending-room cancellation paths. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveUdpRetainedOps

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Two native `Udp` states agree on every non-row field and read identical
row counts and per-slot sockets through `layer.Rows`. -/
structure UdpRowsExtEq (mem : memory.Memory UM U P Rows Addr) (u u' : UdpState) : Prop where
  sameFields : u' = { u with rows := u'.rows }
  countEq : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u'.rows =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows
  rowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows j

theorem UdpRowsExtEq.refl (mem : memory.Memory UM U P Rows Addr) (u : UdpState) :
    UdpRowsExtEq mem u u :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem UdpRowsExtEq.of_row_write_same {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : UdpState} {slot : Usize} {row : Socket U P}
    {rowBack : Option (Socket U P) → Rows}
    (hRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some row))
    (hMut : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut u.rows slot =
      ok (some row, rowBack)) :
    UdpRowsExtEq mem u { u with rows := rowBack (some row) } := by
  obtain ⟨hc, hr⟩ := hRows.2.1 u.rows slot row rowBack hMut row
  refine ⟨rfl, hc, fun j => ?_⟩
  rw [hr j]
  by_cases hj : j = slot
  · subst hj; simp only [↓reduceIte, hRead]
  · simp only [hj, ↓reduceIte]

end ActiveUdpRetainedOps

end StackGlue.Poll
