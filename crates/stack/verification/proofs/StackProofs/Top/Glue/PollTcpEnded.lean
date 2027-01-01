import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Top.Glue.PollTcpRoomsEnded

/-! # What the end of a poll does to the TCP table

It sweeps the rows that sockets left if the table was touched and has the mark `pending` (`TcpPollEnded`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

inductive TcpPollEnded (tcp : sockets.TcpMemory TM TE B G C O) (before after : sockets.tcp.TcpSockets TM TE B G C O) : Prop
  | untouched (off : before.touched = false) (same : after = before)
  | unasked (off : before.pending = false) (host : after.host = before.host) (entries : TcpEntriesMetaEq tcp before after)
  | settled {from_ : sockets.tcp.TcpSockets TM TE B G C O} {reported : Bool} (touched : before.touched = true)
      (pending : before.pending = true) (host : from_.host = before.host) (entries : TcpEntriesMetaEq tcp before from_)
      (run : sockets.tcp.TcpSockets.settle_pending tcp from_ = ok (reported, after))

theorem finish_egress_poll_ended (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    TcpPollEnded tcp before.tcp after.tcp := by
  replace run := StackEffect.socketSet_finish_egress_poll_ran run
  obtain ⟨_, _, run, -, -, rfl⟩ := run
  unfold sockets.upper.SocketSet.finish_tcp_poll at run
  cases touched : before.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    cases Library.ok_inj run
    exact .untouched touched rfl
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨_, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have rooms := roomsEnded_metaEq tcpEntries (StackEffect.rooms_ended marks)
    simp only [uncurry_apply_pair] at run
    cases pending : before.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      cases Library.ok_inj run
      exact .unasked pending rfl rooms
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      refine .settled touched pending ?_ ?_ settle <;> [rfl; exact rooms]

#print axioms finish_egress_poll_ended

end StackGlue.Poll
