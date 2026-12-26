import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # Marking a failed IPv6 lookup under any number of queued cold wildcards

`ColdWildcardManyBody.mark_failed` is the frame for the native marking loop: only
`wait_v6` changes in the table and only resolutions change in the run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyFailedMark

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFm (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What a queued entry sends does not depend on its packet's resolution. -/
theorem RetainedSendOf.with_resolution {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {packet : Udp.Host.PendingSend}
    (sent : RetainedSendOf c ports boots pay m packet) (r : Udp.Host.SendResolution) :
    RetainedSendOf c ports boots pay m { packet with resolution := r } :=
  { sent with accepted := ⟨sent.accepted.reported, sent.accepted.accepted, sent.accepted.origin⟩ }

/-- With no error in the run and its slot sound, no row's head has failed. -/
theorem ColdWildcardManyBody.not_failed {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (errors : q.udp.errors = []) (sound : q.ReportSlotSound)
    {i : Usize} {sock : Socket U P} (inside : i.val < n.val)
    (read : (uRowsFm mem).row s.rows i = ok (some sock)) : sock.wait_v6 ≠ .Failed := by
  intro failed
  by_cases empty : sock.tx.len = 0#usize
  · have := b.emptyReady i sock inside read empty
    rw [failed] at this; cases this
  · have head := b.heads i sock inside read empty
    split at head
    · rw [failed] at head; cases head
    · obtain ⟨packet, first, status⟩ := head
      have queued : packet ∈ q.pending := by
        rw [← b.queueMap]
        obtain ⟨entry, member, taken⟩ := List.mem_filterMap.mp (List.mem_of_head? first)
        split at taken
        · exact List.mem_map.mpr ⟨entry, member, Option.some.inj taken⟩
        · cases taken
      have good := sound errors packet queued
      rw [failed] at status
      obtain ⟨token, debt⟩ := status.failed_token
      rw [debt] at good; cases good

/-- Frame for the native marking loop of `failed_v6`. -/
theorem ColdWildcardManyBody.mark_failed {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {token : U128} {after : Rows}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (all : UdpEverySocket mem (markResolutionFailed token) s.rows after) :
    ColdWildcardManyBody mem c { s with rows := after }
      { q with pending := Udp.Host.recordResolutionFailure token.val q.pending } ups n
      (tagged.map (pendingAfterFailedV6 token)) tracked refusal := by
  have step := Udp.Host.ResolutionStep.failed q.pending token.val
  have agrees : (Udp.Host.recordResolutionFailure token.val q.pending).map
      Udp.Host.PendingSend.taken = q.udp.sending := step.keeps_taken.trans b.agrees
  have queueMap : (tagged.map (pendingAfterFailedV6 token)).map Prod.snd =
      Udp.Host.recordResolutionFailure token.val q.pending := by
    rw [← b.queueMap]
    simp only [Udp.Host.recordResolutionFailure, List.map_map,
      Function.comp_def]
  have atRow : ∀ i, pendingAtRow i (tagged.map (pendingAfterFailedV6 token)) =
      (pendingAtRow i tagged).map fun packet =>
        { packet with resolution := packet.resolution.recordFailure token.val } := fun i =>
    pendingAtRow_map i (fun packet : Udp.Host.PendingSend =>
      { packet with resolution := packet.resolution.recordFailure token.val }) tagged
  have live : ∀ {i}, (∃ sock, (uRowsFm mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsFm mem).row after i = ok (some sock) := fun ⟨_, read⟩ => ⟨_, all.fwd read⟩
  have present : ∀ e ∈ tagged.map (pendingAfterFailedV6 token), e.1.val < n.val ∧
      ∃ sock, (uRowsFm mem).row after e.1 = ok (some sock) := by
    intro e member
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    exact ⟨(b.tagPresent old here).1, live (b.tagPresent old here).2⟩
  have table := b.toNonTx.1
  rw [← coldWildcardOrdinaryState_rows refusal s] at all
  have table := table.with_sockets s.deferred_at all fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [coldWildcardOrdinaryState_rows] at all
  exact
  { b with
    count := table.count, slots := table.slots, ports := table.ports, apart := table.apart
    boot := table.boot
    report := by
      have old := b.report
      cases refusal with
      | none => exact old
      | some r => exact ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, live old.2.2.2.2⟩
    perm := by
      have sorted := flatMap_filterMap_perm_map (n := n) fun e he => (present e he).1
      rw [queueMap, agrees] at sorted; exact sorted
    agrees := agrees
    queueMap := queueMap
    present := fun t ht => ⟨(b.present t ht).1, live (b.present t ht).2⟩
    heads := fun i sock inside read nonempty => by
      obtain ⟨old, here, rfl⟩ := all.back read
      have head := b.heads i old inside here nonempty
      split at head
      · rename_i top
        rw [ite_eq_left top]
        simp only [markResolutionFailed, head]
      · rename_i top
        rw [ite_eq_right top, atRow, List.head?_map]
        obtain ⟨packet, first, status⟩ := head
        exact ⟨_, by rw [first]; rfl, status.record_failure token⟩
    emptyRow := fun i inside read => by
      have old := b.emptyRow i inside (all.none_back read)
      exact ⟨by rw [atRow, old.1]; rfl, old.2⟩
    fifo := fun i sock inside read => by
      obtain ⟨old, here, rfl⟩ := all.back read
      obtain ⟨handle, _, es, met, pay, tx⟩ := b.fifo i old inside here
      refine ⟨handle, (table.row i _ inside read).rx, es, met, pay, tx.view, tx.cap, tx.wildcards, ?_⟩
      rw [atRow, List.forall₂_map_right_iff]
      exact tx.ordinary.imp fun _ _ sent => sent.with_resolution _
    tailsReady := fun i packet member => by
      rw [atRow, ← List.map_drop, List.mem_map] at member
      obtain ⟨old, here, rfl⟩ := member
      simp only [b.tailsReady i old here, Udp.Host.SendResolution.recordFailure]
    tagPresent := present
    emptyReady := fun i sock inside read empty => by
      obtain ⟨old, here, rfl⟩ := all.back read
      simp only [markResolutionFailed, b.emptyReady i old inside here empty] }

end ColdWildcardManyFailedMark

#print axioms RetainedSendOf.with_resolution
#print axioms ColdWildcardManyBody.not_failed
#print axioms ColdWildcardManyBody.mark_failed

end StackGlue.Poll
