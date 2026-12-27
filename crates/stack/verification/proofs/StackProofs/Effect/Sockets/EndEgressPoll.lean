import Library
import FictionetStack.Groups.sockets_upper_SocketSet_end_egress_poll
import FictionetStack.Groups.sockets_upper_SocketSet_pull_tcp

/-! The end of a sending poll, `end_egress_poll`: the one place proofs read it. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {now : U64}

/-- The end of a sending poll: `pull_tcp` when TCP's egress ran in it, then `finish_egress_poll`. -/
theorem socketSet_end_egress_poll_iff {changed : Bool} :
    sockets.upper.SocketSet.end_egress_poll tcp udp ss now = ok (changed, after) ↔
      ∃ mid, (ss.tcp.touched = true ∧ sockets.upper.SocketSet.pull_tcp tcp udp ss now = ok mid ∨
          ss.tcp.touched = false ∧ mid = ss) ∧
        sockets.upper.SocketSet.finish_egress_poll tcp udp mid = ok (changed, after) := by
  unfold sockets.upper.SocketSet.end_egress_poll
  constructor
  · intro run
    obtain ⟨mid, first, rest⟩ := Library.bind_ok_inv run
    refine ⟨mid, ?_, rest⟩
    split at first
    · exact .inl ⟨‹_›, first⟩
    · exact .inr ⟨Bool.not_eq_true _ |>.mp ‹_›, (Library.ok_inj first).symm⟩
  · rintro ⟨mid, ⟨ran, first⟩ | ⟨quiet, rfl⟩, rest⟩
    · simp only [ran, ↓reduceIte, first, Std.bind_ok, rest]
    · simp only [quiet, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, rest]

/-- What TCP's reports leave standing still stands when the end of a sending poll comes to its sweep. -/
theorem socketSet_end_egress_poll_keeps {I : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop} {changed : Bool}
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp ss now = ok (changed, after)) (held : I ss)
    (reported : ∀ {mid}, sockets.upper.SocketSet.pull_tcp tcp udp ss now = ok mid → I mid) :
    ∃ mid, I mid ∧ sockets.upper.SocketSet.finish_egress_poll tcp udp mid = ok (changed, after) := by
  obtain ⟨mid, (⟨_, told⟩ | ⟨_, rfl⟩), sweep⟩ := socketSet_end_egress_poll_iff.mp run
  · exact ⟨mid, reported told, sweep⟩
  · exact ⟨mid, held, sweep⟩

/-- When `pull_tcp` leaves the sockets as they are, the end of a sending poll is its sweep alone. -/
theorem socketSet_end_egress_poll_same (told : sockets.upper.SocketSet.pull_tcp tcp udp ss now = ok ss) :
    sockets.upper.SocketSet.end_egress_poll tcp udp ss now = sockets.upper.SocketSet.finish_egress_poll tcp udp ss := by
  unfold sockets.upper.SocketSet.end_egress_poll
  split <;> simp only [told, Std.bind_ok]

#print axioms socketSet_end_egress_poll_iff
#print axioms socketSet_end_egress_poll_keeps
#print axioms socketSet_end_egress_poll_same

end StackEffect
