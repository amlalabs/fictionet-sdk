import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLayerFrame
import StackProofs.Top.Glue.PollPublicActiveUdpWakeFacade

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- A native row that actually has data waiting is literally unchanged by
allocation, including the deferred bit used by the wake scan. -/
theorem UdpAddLayerFrame.queued_row {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) (i : Usize) (sock : Socket U P) :
    UdpTxRow (udpMemOf udp) after.rows i sock ↔ UdpTxRow (udpMemOf udp) before.rows i sock := by
  rcases frame.row i with unchanged | ⟨old, readOld, empty, readNew⟩
  · constructor
    · intro tx
      exact ⟨unchanged.symm.trans tx.row, tx.queued⟩
    · intro tx
      exact ⟨unchanged.trans tx.row, tx.queued⟩
  · constructor
    · intro tx
      obtain rfl := Option.some.inj (Library.ok_inj (tx.row.symm.trans readNew))
      exact (tx.queued empty).elim
    · intro tx
      obtain rfl := Option.some.inj (Library.ok_inj (tx.row.symm.trans readOld))
      exact (tx.queued empty).elim

/-- The native layer wake is invariant under the actual settled empty-row
clear, including the quiet and all-deferred cases. -/
theorem UdpAddLayerFrame.wake {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) (rows : RowsLawful (udpRowsOf udp))
    {capacity : Usize} (count : (udpRowsOf udp).count before.rows = ok capacity) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake (udpMemOf udp) after =
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake (udpMemOf udp) before := by
  obtain ⟨wakeBefore, readBefore, classBefore⟩ := udp_wake_answer (udpMemOf udp) rows count
  obtain ⟨wakeAfter, readAfter, classAfter⟩ :=
    udp_wake_answer (udpMemOf udp) rows (frame.count.trans count)
  have stamp : after.deferred_at = before.deferred_at := by rw [frame.fields]
  have idle (empty : ∀ i sock, ¬ UdpTxRow (udpMemOf udp) before.rows i sock) :
      wakeAfter = core.num.U64.MAX :=
    classAfter.max_iff.mpr fun i sock queued => empty i sock ((frame.queued_row i sock).mp queued)
  rw [readBefore, readAfter]
  apply congrArg Result.ok
  cases classBefore with
  | turnFound undeferred _ _ first =>
    obtain ⟨_, _, _, ⟨sock, queued⟩, _⟩ := first
    exact classAfter.zero_iff.mpr ⟨_, sock, (frame.queued_row _ sock).mpr queued, .inl (stamp.trans undeferred)⟩
  | turnEmpty _ _ empty => exact idle empty
  | ready _ _ queued free =>
    exact classAfter.zero_iff.mpr ⟨_, _, (frame.queued_row _ _).mpr queued, .inr free⟩
  | held recorded _ value some_ all =>
    obtain ⟨i, sock, queued⟩ := some_
    have afterValue : wakeAfter.val = U64.max - 1 :=
      classAfter.held_iff.mpr ⟨fun max => recorded (stamp.symm.trans max),
        ⟨i, sock, (frame.queued_row i sock).mpr queued⟩,
        fun slot socket pending => all slot socket ((frame.queued_row slot socket).mp pending)⟩
    exact UScalar.eq_of_val_eq (afterValue.trans value.symm)
  | quiet _ _ empty => exact idle empty

variable {TM TE B G C O : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The same public add and physical receipt preserve the UDP facade deadline
even if the facade's count now takes its other wake branch. -/
theorem socketSet_add_udp_keeps_wake
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {before after : Sockets} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.udp capacity)
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    udpLayerWake udp after = udpLayerWake udp before ∧ udpFacadeWake udp after = udpFacadeWake udp before := by
  obtain ⟨_, returned, _, native⟩ := socketSet_add_udp_layer_frame rows entriesLaw table run
  have sameLayer : udpLayerWake udp after = udpLayerWake udp before := native.wake rows table.rowCount
  obtain ⟨wBefore, fBefore, lBefore, _, _⟩ := udp_facade_wake udp rows table
  obtain ⟨wAfter, fAfter, lAfter, _, _⟩ := udp_facade_wake udp rows returned
  rw [fAfter, fBefore]
  rw [← lAfter, ← lBefore]
  exact ⟨sameLayer, sameLayer⟩

#print axioms UdpAddLayerFrame.queued_row
#print axioms UdpAddLayerFrame.wake
#print axioms socketSet_add_udp_keeps_wake

end StackGlue.Poll
