import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceUnchecked
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryIpSent
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetSent

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The selected wildcard stayed unchecked during prepare. Its bytes are the UDP bytes in the actual
frame handed back to the bare-IP driver. The occurrence ledger follows the
same body and returned sockets. -/
theorem coldWildcardOccurrence_ip_device_sent_unchecked
    {driver : device.Device D} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {v : IpUdpValues D UM U P Rows Addr}
    (sent : IpUdpSent driver udp s s' ts dev dev' set set' v)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {picked : Udp UM U P Rows Addr}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .unchecked⟩ :: newer) none)
    (queued : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n v.prepared ordinary pulls
      (older ++ ⟨occ, 0, .unchecked⟩ :: newer) none
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (prepared : ColdWildcardPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp picked v.prepared s.stack.last_now occ v.unit)
    (fallback : coldWildcardFallbackOk occ.family set.udp.udp.source4 set.udp.udp.source6 = true) :
    let source := coldWildcardResolvedAddr occ.family set.udp.udp.source4 set.udp.udp.source6
    driver.send (v.back (some v.frame)) = ok dev' ∧
    ColdWildcardEmitted udp.fictionet_layer_udpmemoryMemoryInst v.prepared set'.udp.udp occ v.wire ∧ Udp.own udp.fictionet_layer_udpmemoryMemoryInst v.prepared source = ok true ∧
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ [.move id (some (.emitReachedSource occ source v.wire.val)) true] ++ moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next ((older ++ newer).map (·.behindHead occ.slot)) none ∧
       ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n set'.udp.udp ordinary pulls
         ((older ++ newer).map (·.behindHead occ.slot)) none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  obtain ⟨id, moves, next, silent, reached, emitted, owned⟩ :=
    coldWildcardOccurrence_emit_unchecked_aligned storage past aligned queued
      prepared fallback sent.bodyLength sent.emit
  exact ⟨sent.send, emitted, owned, id, moves, next, silent, reached⟩

/-- The unchecked Ethernet version shares the exact UDP writer, retaining the Ethernet
frame with its native header and padding in the driver's returned buffer. -/
theorem coldWildcardOccurrence_ethernet_device_sent_unchecked
    {driver : device.Device D} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {v : EthernetUdpValues D UM U P Rows Addr}
    (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {picked : Udp UM U P Rows Addr}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ ⟨occ, 0, .unchecked⟩ :: newer) none)
    (queued : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n v.prepared ordinary pulls
      (older ++ ⟨occ, 0, .unchecked⟩ :: newer) none
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (prepared : ColdWildcardPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp picked v.prepared s.stack.last_now occ v.unit)
    (fallback : coldWildcardFallbackOk occ.family set.udp.udp.source4 set.udp.udp.source6 = true) :
    let source := coldWildcardResolvedAddr occ.family set.udp.udp.source4 set.udp.udp.source6
    driver.send (v.back (some v.frame)) = ok dev' ∧
    ColdWildcardEmitted udp.fictionet_layer_udpmemoryMemoryInst v.prepared set'.udp.udp occ v.slices.wire ∧
    Udp.own udp.fictionet_layer_udpmemoryMemoryInst v.prepared source = ok true ∧
    ∃ (id : Nat) (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (moves.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
      (let trace := history ++ [.move id (some (.emitReachedSource occ source v.slices.wire.val)) true] ++ moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next ((older ++ newer).map (·.behindHead occ.slot)) none ∧
       ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n set'.udp.udp ordinary pulls
         ((older ++ newer).map (·.behindHead occ.slot)) none
         (trace.filterMap ColdWildcardOccurrenceAction.erase)) := by
  have len : v.slices.body.length = v.unit.len.val := by
    rw [sent.written.bodyLength, sent.payloadRange, Nat.add_sub_cancel_left]
  obtain ⟨id, moves, next, silent, reached, emitted, owned⟩ :=
    coldWildcardOccurrence_emit_unchecked_aligned storage past aligned queued prepared fallback len sent.written.udp
  exact ⟨sent.send, emitted, owned, id, moves, next, silent, reached⟩

#print axioms coldWildcardOccurrence_ip_device_sent_unchecked
#print axioms coldWildcardOccurrence_ethernet_device_sent_unchecked

end StackGlue.Poll
