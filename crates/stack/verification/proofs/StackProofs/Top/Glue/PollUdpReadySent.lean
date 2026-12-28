import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollNetTraceReached

/-! # A datagram UDP has ready was sent by the program -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- With no send on record no row holds a datagram, so UDP has none ready. -/
theorem PublicReached.udp_ready_sent {p : PublicProfile} {s : p.State} {m : PublicModel p}
    (reached : PublicReached p s m)
    {now : U64} {unit after}
    (ready : (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare
      s.sockets.udp.udp now = ok (some unit, after)) : m.udp.log.sends ≠ [] := by
  intro none_
  obtain ⟨q, tagged, state, aligned⟩ := reached.udp.aligned
  have empty : m.accepted = [] := List.map_eq_nil_iff.mp (aligned.sends.trans none_)
  have entries : m.udp.entries = [] := by rw [← aligned.sources, empty]; rfl
  obtain ⟨-, ⟨_, prepared⟩, _, _, _, _, front⟩ := state.prepare_front (udpRowsOkOfLawful p.storage.udpLayer.rows) ready
  obtain ⟨-, _, sends⟩ := prepared.ready.sends
  obtain ⟨_, _, _, _, _, _, selected, -⟩ := front.ordinary_selected prepared.ready sends (by rw [entries]; rfl)
  have split := selected.split
  rw [← aligned.ordinary, empty] at split
  exact absurd split (by simp)

#print axioms PublicReached.udp_ready_sent

end StackGlue.Poll
