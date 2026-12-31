import StackProofs.Effect.Sockets.UdpQueuesLeft
import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # Which queues a row has after a sweep and after the search of an open -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackGlue.Poll UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr
variable {sizes : QueueSizes}

private theorem _root_.StackGlue.Poll.UdpTableGrown.left {before after : Table} {more : Bool}
    (grown : UdpTableGrown udp before after more) (gives : udp.AT_OPEN = ok true) {capacity : Usize}
    (counted : (udpRowsOf udp).count before.udp.rows = ok capacity) :
    UdpQueuesLeft udp none before.udp.rows after.udp.rows := by
  obtain ⟨added, _, reads, fresh⟩ := grown.storage.rows
  obtain ⟨_, _, _, reads⟩ := reads capacity counted
  intro i next read _
  rw [reads] at read
  split at read
  · exact .inl ⟨next, read, .refl _⟩
  · obtain ⟨_, _, fits⟩ := (fresh next (List.mem_of_getElem? (Library.ok_inj read))).queues
    exact .inr ⟨gives, .of_fits (by simpa [QueueSizes.NONE] using fits)⟩

variable (layer : UdpStorageLaws (udpMemOf udp)) (memory : UdpMemoryLaws udp)
include layer memory

/-- The search for a row touches only the one it finds. That one has the queues asked for, or no row changed. -/
theorem UdpRowFound.left {before after : Table} {capacity : Usize} {found : Option Usize}
    (counted : (udpRowsOf udp).count before.udp.rows = ok capacity) (size : SizesFit sizes)
    (ran : UdpRowFound udp before sizes found after) :
    UdpQueuesLeft udp found before.udp.rows after.udp.rows ∧ ∀ at_, found = some at_ →
      (udp.AT_OPEN = ok false ∧ after = before) ∨ udp.AT_OPEN = ok true ∧
        ∃ next, (udpRowsOf udp).row after.udp.rows at_ = ok (some next) ∧ UdpHasQueues udp next sizes := by
  have has {host next at_ did} (gives : udp.AT_OPEN = ok true)
      (refit : TableRefit (udpMemOf udp) sizes at_ did host next) (at' : Usize)
      (is : (if did then some at_ else none) = some at') : (udp.AT_OPEN = ok false ∧ after = before) ∨
        udp.AT_OPEN = ok true ∧ ∃ row, (udpRowsOf udp).row next.rows at' = ok (some row) ∧ UdpHasQueues udp row sizes := by
    cases did with
    | false => cases is
    | true =>
      cases is
      obtain ⟨_, row, _, now, did⟩ := refit.here
      exact .inr ⟨gives, row, now, .of_fits did.queues.choose_spec⟩
  cases ran with
  | kept keeps => exact ⟨.refl _ _, fun _ _ => .inl ⟨keeps, rfl⟩⟩
  | free gives _ fitted =>
    have refit := (fitted.refit layer.rows memory size).1
    exact ⟨refit.left, has gives refit⟩
  | full gives _ grew =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory counted
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    exact ⟨grown.left gives counted, nofun⟩
  | made gives _ _ grew fitted =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory counted
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    have refit := (fitted.refit layer.rows memory size).1
    exact ⟨(grown.left gives counted).trans refit.left, has gives refit⟩

/-- The sweep before an open, or at the end of a poll. -/
theorem UdpSwept.left (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {before after : Table} (swept : UdpSwept udp before after) :
    UdpQueuesLeft udp none before.udp.rows after.udp.rows := by
  unfold UdpSwept at swept
  split at swept
  · have walk := swept
    unfold sockets.udp.UdpSockets.sweep_leaving at walk
    obtain ⟨_, counted, -⟩ := Library.bind_ok_inv walk
    obtain ⟨_, ran, steps, -⟩ := udpSockets_sweep_leaving_spec layer entriesLaw memory counted
    cases Library.ok_inj (swept.symm.trans ran)
    clear swept ran walk
    induction steps with
    | refl => exact .refl _ _
    | tail _ step left =>
      obtain ⟨at_, step⟩ := step
      obtain ⟨_, _, _, again, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory _ at_
      cases Library.ok_inj (step.symm.trans again)
      cases settled with
      | kept => exact left
      | freed _ _ _ settled => exact left.trans (settled.left layer.rows)
  · cases Library.ok_inj swept
    exact .refl _ _

end StackEffect
