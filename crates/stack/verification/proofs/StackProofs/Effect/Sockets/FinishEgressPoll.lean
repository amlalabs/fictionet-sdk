import FictionetStack.Groups.sockets_upper_SocketSet_finish_egress_poll
import Library
import StackProofs.Effect.Sockets.UdpSwept

/-! The end of a poll, `finish_egress_poll`: the one place proofs read it. TCP ends its part, and then the closed UDP
sockets with nothing left to send leave their rows. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {changed : Bool}

/-- The end of TCP's part writes no UDP socket. -/
private theorem finish_tcp_poll_udp (run : sockets.upper.SocketSet.finish_tcp_poll tcp udp ss = ok (changed, after)) :
    after.udp = ss.udp := by
  unfold sockets.upper.SocketSet.finish_tcp_poll at run
  split at run
  · obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; rfl
    · cases Library.ok_inj run; rfl
  · cases Library.ok_inj run; rfl

theorem socketSet_finish_egress_poll_ran
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (changed, after)) : ∃ mid swept,
      sockets.upper.SocketSet.finish_tcp_poll tcp udp ss = ok (changed, mid) ∧ mid.udp = ss.udp ∧
        UdpSwept udp ss.udp swept ∧ after = { mid with udp := swept } := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  obtain ⟨⟨_, mid⟩, ended, run⟩ := Library.bind_ok_inv run
  have same := finish_tcp_poll_udp ended
  simp only [uncurry_apply_pair, same] at run
  split at run
  · obtain ⟨_, swept, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨_, _, ended, same, by rwa [UdpSwept, ite_eq_left ‹_›], rfl⟩
  · cases Library.ok_inj run
    exact ⟨_, _, ended, same, by rw [UdpSwept, ite_eq_right ‹_›], by rw [← same]⟩

/-- Where no closed UDP socket has its row, TCP's part is all of it. -/
theorem socketSet_finish_egress_poll_unswept (none_ : ss.udp.leaving = 0#usize) :
    sockets.upper.SocketSet.finish_egress_poll tcp udp ss = sockets.upper.SocketSet.finish_tcp_poll tcp udp ss := by
  unfold sockets.upper.SocketSet.finish_egress_poll
  refine (Library.bind_congr_of_ok (g := ok) fun ⟨_, _⟩ ended => ?_).trans
    (bind_pure (m := Result) (sockets.upper.SocketSet.finish_tcp_poll tcp udp ss))
  simp [finish_tcp_poll_udp ended, none_]

end StackEffect
