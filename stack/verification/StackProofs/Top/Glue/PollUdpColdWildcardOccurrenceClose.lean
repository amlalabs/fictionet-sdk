import StackProofs.Top.Glue.PollActiveUdpSocketRecvClose
import StackProofs.Top.Glue.PollUdpColdWildcardManyState

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Accepted ordinals affected by clearing the chosen row, in their existing
order. Identical packet values retain distinct ordinals. -/
def coldWildcardCloseDiscarded (slot : Usize) (active : List (Nat × ColdWildcardTracked)) :
    List (Nat × ColdWildcardEvent) :=
  (active.filter fun item => item.2.occ.slot == slot).map
    fun (ordinal, tracker) => (ordinal, .closeDiscard tracker.occ)

/-- Each selected active ordinal was a literal entry of the row the native
call cleared. Entries on every other row remain in place. -/
structure ColdWildcardCloseRows (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : UdpSocks) (slot : Usize) (active : List (Nat × ColdWildcardTracked)) : Prop where
  cancelled : ∀ ordinal tracker, (ordinal, tracker) ∈ active → tracker.occ.slot = slot →
    ∃ old fresh es met pay entry check,
      (udpRowsOf udp).row before.udp.rows slot = ok (some old) ∧
      (udpRowsOf udp).row after.udp.rows slot = ok (some fresh) ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst old.tx es met pay ∧
      es[tracker.pos]? = some entry ∧ tracker.phase.queuedCheck = some check ∧
      ColdWildcardEntryMatch tracker.occ check pay.val entry ∧
      fresh.wait_v6 = .None ∧ fresh.tx = cleared old.tx
  survivors : ∀ ordinal tracker, (ordinal, tracker) ∈ active → tracker.occ.slot ≠ slot →
    ∃ row es met pay entry check,
      (udpRowsOf udp).row before.udp.rows tracker.occ.slot = ok (some row) ∧
      (udpRowsOf udp).row after.udp.rows tracker.occ.slot = ok (some row) ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      es[tracker.pos]? = some entry ∧ tracker.phase.queuedCheck = some check ∧
      ColdWildcardEntryMatch tracker.occ check pay.val entry

private theorem ColdWildcardManyBody.close_rows
    {cfg : Cfg} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {pending : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {before after : UdpSocks} {slot : Usize} {active : List (Nat × ColdWildcardTracked)}
    (live : ColdWildcardManyBody (udpMemOf udp) cfg before.udp q ups n pending tracked refusal)
    (erased : active.map Prod.snd = tracked)
    (other : ∀ i, i ≠ slot → (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i)
    (clearedRow : ∀ row, (udpRowsOf udp).row before.udp.rows slot = ok (some row) →
      ∃ fresh, (udpRowsOf udp).row after.udp.rows slot = ok (some fresh) ∧
        fresh.wait_v6 = .None ∧ fresh.tx = cleared row.tx) :
    ColdWildcardCloseRows udp before after slot active := by
  have trackedEntry : ∀ ordinal tracker, (ordinal, tracker) ∈ active →
      ∃ old es met pay entry check,
        (udpRowsOf udp).row before.udp.rows tracker.occ.slot = ok (some old) ∧
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst old.tx es met pay ∧
        es[tracker.pos]? = some entry ∧ tracker.phase.queuedCheck = some check ∧
        ColdWildcardEntryMatch tracker.occ check pay.val entry := by
    intro ordinal tracker found
    have member : tracker ∈ tracked := erased ▸ List.mem_map.mpr ⟨(ordinal, tracker), found, rfl⟩
    obtain ⟨bound, row, read⟩ := live.present tracker member
    obtain ⟨es, met, pay, tx⟩ := (live.fifo tracker.occ.slot row bound read).tx
    obtain ⟨entry, check, atPos, phase, bytes⟩ := tx.wildcards tracker member rfl
    exact ⟨row, es, met, pay, entry, check, read, tx.view, atPos, phase, bytes⟩
  constructor
  · intro ordinal tracker found selected
    obtain ⟨old, es, met, pay, entry, check, read, view, pos, phase, bytes⟩ :=
      trackedEntry ordinal tracker found
    rw [selected] at read
    obtain ⟨fresh, afterRead, wait, empty⟩ := clearedRow old read
    exact ⟨old, fresh, es, met, pay, entry, check, read, afterRead, view, pos, phase, bytes, wait, empty⟩
  · intro ordinal tracker found different
    obtain ⟨old, es, met, pay, entry, check, read, view, pos, phase, bytes⟩ :=
      trackedEntry ordinal tracker found
    exact ⟨old, es, met, pay, entry, check, read, (other _ different).trans read, view, pos, phase, bytes⟩

theorem coldWildcardCloseDiscarded_mem {active : List (Nat × ColdWildcardTracked)}
    {slot : Usize} {ordinal : Nat} {event : ColdWildcardEvent} :
    (ordinal, event) ∈ coldWildcardCloseDiscarded slot active ↔
      ∃ tracker, (ordinal, tracker) ∈ active ∧ tracker.occ.slot = slot ∧ event = .closeDiscard tracker.occ := by
  simp only [coldWildcardCloseDiscarded, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨index, tracker⟩, ⟨inActive, equalSlot⟩, mapped⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj mapped
    exact ⟨tracker, inActive, beq_iff_eq.mp equalSlot, rfl⟩
  · rintro ⟨tracker, inActive, selected, rfl⟩
    exact ⟨(ordinal, tracker), ⟨inActive, beq_iff_eq.mpr selected⟩, rfl⟩

theorem public_udp_close_cold_wildcards
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {pending : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {before after : UdpSocks} {handle : sockets.UdpHandle} {active : List (Nat × ColdWildcardTracked)}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (live : ColdWildcardManyBody (udpMemOf udp) cfg before.udp q ups n pending tracked refusal)
    (erased : active.map Prod.snd = tracked)
    (inv : UdpSocketTableInv udp before) (tag : handle.tag ≠ 0#u64)
    (run : sockets.udp_calls.UdpSockets.close udp before handle = ok (result, after)) :
    match result with
    | .Err _ => after = before
    | .Ok _ => ∃ slot, sockets.udp.UdpSockets.row_of udp before handle = ok (core.result.Result.Ok slot) ∧
        ColdWildcardCloseRows udp before after slot active := by
  obtain ⟨_, _, _, _, native⟩ := udpSockets_close_retained_outcome storage.rows entries inv tag run
  cases result with
  | Err _ => exact native
  | Ok _ =>
    obtain ⟨slot, lookup, _, _, other, reached⟩ := native
    refine ⟨slot, lookup, live.close_rows erased other ?_⟩
    intro row read
    obtain ⟨row', _, sameTx, wrote, _, _⟩ := reached row read
    exact ⟨_, wrote, rfl, congrArg cleared sameTx⟩

theorem public_udp_remove_cold_wildcards
    {tcp : sockets.TcpMemory TM TE B G C O}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {pending : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {before after : Socks} {handle : sockets.UdpHandle} {active : List (Nat × ColdWildcardTracked)}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (live : ColdWildcardManyBody (udpMemOf udp) cfg before.udp.udp q ups n pending tracked refusal)
    (erased : active.map Prod.snd = tracked)
    (inv : UdpSocketTableInv udp before.udp) (tag : handle.tag ≠ 0#u64)
    (run : sockets.SocketSet.remove_udp tcp udp before handle = ok (result, after)) :
    match result with
    | .Err _ => after = before
    | .Ok _ => ∃ slot, sockets.udp.UdpSockets.row_of udp before.udp handle = ok (core.result.Result.Ok slot) ∧
        ColdWildcardCloseRows udp before.udp after.udp slot active := by
  obtain ⟨_, _, _, _, native⟩ := socketSet_remove_udp_retained_outcome storage.rows entries inv tag run
  cases result with
  | Err _ => exact native
  | Ok _ =>
    obtain ⟨_, _, slot, lookup, _, other, reached⟩ := native
    refine ⟨slot, lookup, live.close_rows erased other ?_⟩
    intro row read
    obtain ⟨row', _, sameTx, wrote, _, _⟩ := reached row read
    exact ⟨_, wrote, rfl, congrArg cleared sameTx⟩

#print axioms coldWildcardCloseDiscarded_mem
#print axioms public_udp_close_cold_wildcards
#print axioms public_udp_remove_cold_wildcards

end StackGlue.Poll
