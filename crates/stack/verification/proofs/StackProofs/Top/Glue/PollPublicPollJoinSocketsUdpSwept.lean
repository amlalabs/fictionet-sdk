import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger
import StackProofs.Top.Glue.PollPublicUdpRefitTold
import StackProofs.Top.Glue.PollPublicUdpTableSwept
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceReused

/-! # The step of closed UDP sockets that leave their rows

Such a socket has nothing left to send, and a heap gives its queues back. The program hears nothing of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (UdpTableReused)
open UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
  {tells : Nat → Nat → Prop}

/-- Other queues are no settings. -/
theorem UdpRefits.sizes_written (refits : UdpRefits tells run items) (mtu : Nat) : SizesWritten mtu run :=
  .none (List.filterMap_eq_nil_iff.mpr fun e here => by obtain rfl | ⟨_, _, rfl⟩ := refits.run e here <;> rfl)

/-- The entry of a socket stays when rows that no handle names are reused. -/
theorem _root_.StackEffect.UdpTableReused.errors {table next : p.UdpTable} (reused : UdpTableReused p.udp table next)
    (refits : UdpRefits tells run items) (mtu : Nat) :
    UdpErrorsKept mtu table next (items.map PublicUdpHistoryItem.layerEvent) := fun old read => by
  obtain ⟨new, readNew, each⟩ := reused.entries old read
  refine ⟨new, readNew, fun slot e here named => ?_⟩
  have silent : StackAccept.errorsOn mtu slot (items.map PublicUdpHistoryItem.layerEvent) = [] :=
    List.filterMap_eq_nil_iff.mpr fun item here => by
      obtain ⟨asked, there, rfl⟩ := List.mem_map.mp here
      obtain ⟨_, _, _, rfl⟩ | rfl := refits.items asked there <;> rfl
  have entry := each slot.val
  rw [here] at entry
  rw [silent]
  generalize new.val[slot.val]? = now at entry
  cases entry with
  | same => rfl
  | left leaving => cases named.symm.trans leaving

theorem public_udp_swept {next : p.UdpTable} (swept : StackEffect.UdpSwept p.udp before.sockets.udp next) :
    PublicSyncedStep p (fun m last => PublicBookStill m last ∧ last.linkLog = m.linkLog) before (before.withUdp next) := by
  intro m at_ synced
  have reused := StackEffect.UdpSwept.reused p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory swept
  obtain ⟨-, -, table, -⟩ :=
    StackEffect.UdpSwept.table p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory swept at_.udp.carrier.table
  obtain ⟨_, _, _, since⟩ := at_.udpSince
  obtain ⟨rows, run, items, q, _, refits, st⟩ := reused.source_state p.storage.udpLayer.rows since.state
  have refits := refits.imp fun _ _ => swept.told p.storage.udpEntries p.storage.udpLayer p.storage.udpMemory
  obtain rfl := Library.ok_inj (st.body.count.symm.trans table.rowCount)
  have fields := reused.layer
  have events (item) (here : item ∈ items.map PublicUdpHistoryItem.layerEvent) :
      (p.udp.AT_OPEN = ok true ∧ ∃ slot, item = .above (.call (.inl (.inr (.refit slot 0))))) ∨
        item = .up (.answer (.inl (.inr (.refitted true)))) := by
    obtain ⟨asked, there, rfl⟩ := List.mem_map.mp here
    obtain ⟨_, _, ⟨gives, ⟨rfl, -⟩ | ⟨_, ⟨⟩, -⟩⟩, rfl⟩ | rfl := refits.items asked there
    exacts [.inl ⟨gives, _, rfl⟩, .inr rfl]
  have on := since.items run items (udpRan_host_items_cross refits.host _)
    (UdpEndsRead.quiet (ended := []) (crossed := []) .nil fun item here => by obtain ⟨-, _, rfl⟩ | rfl := events item here <;> rfl)
    (by rw [fields]; exact ⟨rfl, rfl⟩) st
    (fun item here => by obtain ⟨gives, _, is⟩ | is := events _ (List.mem_map_of_mem here) <;> simp [UdpUserEvent, *]) (refits.sizes_written _)
  exact (at_.udpStep (synced.withUdp (by rw [fields]))
    (fun item here => by obtain ⟨-, _, rfl⟩ | rfl := events item here <;> trivial) on rfl table
    (at_.udp.rooms.added p.storage.udpEntries reused.added)
    (Or.rec id fun ⟨t, here, other⟩ => by obtain ⟨-, _, is⟩ | is := events _ here <;> cases is; exact absurd rfl other)
    (reused.errors refits _)).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.link⟩

end StackGlue.Poll
