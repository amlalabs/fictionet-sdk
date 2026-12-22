import StackProofs.Top.Glue.PollPublicUdpLifecycleAddCompatibility
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.sockets_SocketSet_add_udp

/-! # Allocating a UDP socket keeps the payload limits

The scan hands every field of the table back. It writes entries, the count and
the deferral of a reclaimed row, and never the two limits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

theorem udpSockets_reclaim_keeps_limits
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {slot : Usize}
    (run : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) :
    after.payload4_max = before.payload4_max ∧ after.payload6_max = before.payload6_max := by
  unfold sockets.udp.UdpSockets.free_if_settled at run
  obtain ⟨leaving, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · rw [← Library.ok_inj run]; exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rw [← Library.ok_inj run]; exact ⟨rfl, rfl⟩
  · rw [← Library.ok_inj run]; exact ⟨rfl, rfl⟩

theorem UdpSlotMint.keeps_limits
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {at_ : Usize} {generation : U32} {tag : U64} (mint : UdpSlotMint udp before after at_ generation tag) :
    after.payload4_max = before.payload4_max ∧ after.payload6_max = before.payload6_max := by
  rw [mint.fields]; exact ⟨rfl, rfl⟩

theorem UdpAddScan.keeps_limits
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {capacity at_ : Usize} {before after : UdpSocks}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before at_ answer after) :
    after.payload4_max = before.payload4_max ∧ after.payload6_max = before.payload6_max := by
  induction scan with
  | end_ => exact ⟨rfl, rfl⟩
  | passed _ _ reclaim _ fields _ ih =>
    have kept := udpSockets_reclaim_keeps_limits reclaim
    rw [fields] at ih
    exact ⟨ih.1.trans kept.1, ih.2.trans kept.2⟩
  | unrepresentable _ _ reclaim _ mint _ ih =>
    have kept := udpSockets_reclaim_keeps_limits reclaim
    exact ⟨ih.1.trans (mint.keeps_limits.1.trans kept.1), ih.2.trans (mint.keeps_limits.2.trans kept.2)⟩
  | returned _ reclaim _ mint =>
    have kept := udpSockets_reclaim_keeps_limits reclaim
    exact ⟨mint.keeps_limits.1.trans kept.1, mint.keeps_limits.2.trans kept.2⟩

/-- `SocketSet.add_udp` keeps both payload limits, whatever it answers. -/
theorem socketSet_add_udp_keeps_limits {TM TE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {res : core.result.Result sockets.UdpHandle sockets.Full}
    (inv : UdpSocketTableInv udp ss.udp)
    (run : sockets.SocketSet.add_udp tcp udp ss = ok (res, ss')) :
    ss'.udp.payload4_max = ss.udp.payload4_max ∧ ss'.udp.payload6_max = ss.udp.payload6_max := by
  unfold sockets.SocketSet.add_udp at run
  obtain ⟨⟨returned, us⟩, added, wrapped⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wrapped)
  obtain ⟨capacity, table⟩ := inv.to_occupied
  exact (udpSockets_add_without_leaving entriesLaw table inv.without_leaving added).1.keeps_limits

#print axioms socketSet_add_udp_keeps_limits

end StackGlue.Poll
