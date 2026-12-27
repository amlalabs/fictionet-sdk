import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Accept.RoomsLent
import StackProofs.Top.Accept.TcpRowWritten

/-! # The rooms of the TCP sockets, after a poll

A finished poll ends every room: an entry keeps no room, or one that is older than the poll count, also where the count
starts again at zero. So `room` and `dated` of `TcpSocketOf` hold after it, with no octets in the rooms of the ledger.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {state after : p.State} {g told : Program} {r : Records}

/-- Every poll but `poll_maintenance` ends the rooms and looks for the sockets that are over. -/
def FinishesPoll : ProgramCall → Prop
  | .poll .. | .pollEgress .. | .pollOne .. => True
  | _ => False

theorem FinishesPoll.polls {call : ProgramCall} (finished : FinishesPoll call) : polls call = true := by
  cases call <;> first | rfl | exact finished.elim

theorem tcp_slot_polled (call : PublicCall p state after) (slot : Usize) (finished : FinishesPoll (shownBy call)) :
    TcpSlotPolled p.tcp p.udp slot state.sockets.tcp after.sockets.tcp := by
  have laws := p.storage.tcpLayer
  have entries := p.storage.tcpEntries
  cases call with
  | poll _ _ _ ran => exact tcpSlotPolled_poll laws entries slot ran
  | pollEgress _ _ _ ran => exact tcpSlotPolled_poll_egress laws entries slot ran
  | pollIngressSingle _ _ _ ran => exact tcpSlotPolled_poll_ingress_single laws entries slot ran
  | _ => exact finished.elim

/-- `room` and `dated` of `TcpSocketOf` after a finished poll. -/
theorem ProgramOf.tcp_room_polled (before : ProgramOf o s state g r) (lent : RoomsLent state g)
    {h : sockets.TcpHandle} {e' : sockets.TcpEntry}
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp after.sockets.tcp)
    (polled : TcpSlotPolled p.tcp p.udp (UScalar.cast .Usize h.row) state.sockets.tcp after.sockets.tcp)
    (named : TcpNamed after.sockets h e') (emptied : told.room h = []) :
    (told.room h).length = (if e'.room_epoch = after.sockets.tcp.epoch then e'.room.val else 0) ∧
      (e'.room ≠ 0#usize → e'.room_epoch.val ≤ after.sockets.tcp.epoch.val) := by
  obtain ⟨minted, at', tag⟩ := named
  obtain ⟨e, at_, aged⟩ := tcp_back aged at'
  have was := before.tcp h e ⟨minted, at_, aged.tag.symm.trans tag⟩
  obtain ⟨es, read, _⟩ := id at_
  obtain ⟨_, _, read', here', old⟩ := polled.old p.storage.tcpEntries read ((tcpEntryAt_iff read).1 at_) was.dated
    fun some_ now => by
      have room := was.room
      rw [ite_eq_left now] at room
      obtain ⟨-, _, -, -, stands⟩ := lent h fun none_ => some_ (UScalar.eq_of_val_eq (by rw [← room, none_]; rfl))
      exact ⟨stands.touched, stands.given⟩
  obtain rfl := at'.unique ((tcpEntryAt_iff read').2 here')
  refine ⟨?_, fun some_ => Nat.le_of_lt (old some_)⟩
  rw [emptied]
  split
  next now =>
    by_contra some_
    exact Nat.ne_of_lt (old fun none_ => some_ (by rw [none_]; rfl)) (congrArg (·.val) now)
  next => rfl

/-- `room` and `dated` of `TcpSocketOf` after a poll that leaves the marks of the room. -/
theorem ProgramOf.tcp_room_kept (before : ProgramOf o s state g r) {h : sockets.TcpHandle} {e' : sockets.TcpEntry}
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp after.sockets.tcp)
    (marks : TcpSlotMarks p.tcp (UScalar.cast .Usize h.row) state.sockets.tcp after.sockets.tcp)
    (named : TcpNamed after.sockets h e') :
    (g.room h).length = (if e'.room_epoch = after.sockets.tcp.epoch then e'.room.val else 0) ∧
      (e'.room ≠ 0#usize → e'.room_epoch.val ≤ after.sockets.tcp.epoch.val) := by
  obtain ⟨minted, at', tag⟩ := named
  obtain ⟨e, at_, aged⟩ := tcp_back aged at'
  have was := before.tcp h e ⟨minted, at_, aged.tag.symm.trans tag⟩
  obtain ⟨es, read, _⟩ := id at_
  obtain ⟨_, _, read', here', room, epoch, -, -⟩ := marks.entry es e read ((tcpEntryAt_iff read).1 at_)
  obtain rfl := at'.unique ((tcpEntryAt_iff read').2 here')
  rw [room, epoch, marks.epoch]
  exact ⟨was.room, was.dated⟩

#print axioms tcp_slot_polled
#print axioms ProgramOf.tcp_room_polled
#print axioms ProgramOf.tcp_room_kept

end StackAccept
