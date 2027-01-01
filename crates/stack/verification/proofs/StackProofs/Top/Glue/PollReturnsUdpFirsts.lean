import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionTable
import StackProofs.Top.Glue.PollNetTraceReached
import UdpLayer.Top.PullSettles

/-! # What a socket of a reached state sends next was queued to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.firsts_outbound {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    FirstsOutbound p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp := by
  obtain ⟨_, _, _, udp⟩ := reached.udp.carrier.rows
  have table := udp.bootstrap_table p.storage.udpLayer
  intro at_ x first
  obtain ⟨sock, row, next⟩ := udp_first_is_next first
  obtain ⟨es, _, _, view⟩ := table.views at_ _ row
  obtain ⟨port, check, tos, hop, df, _, entry⟩ := udp.outbound p.storage.udpLayer ⟨row, view, next view⟩
  refine ⟨⟨_, _, _, _, _, _, entry⟩, fun unspec => ?_⟩
  have two : check = .Unspecified ∨ check = .Revoked := by
    rw [entry] at unspec
    cases check with
    | Unspecified => exact .inl rfl
    | Revoked => exact .inr rfl
    | Unchecked | Held | Withdrawn => cases unspec
  obtain ⟨t, here, _⟩ := table.complete at_ _ _ _ _ _ x row view (next view) ⟨_, _, _, _, _, _, entry, two⟩
  have mode := table.mode (.inl (List.ne_nil_of_mem here))
  unfold unspecified_source
  rcases two with rfl | rfl <;> simp [entry, mode]

#print axioms PublicReached.firsts_outbound

end StackGlue.Poll
