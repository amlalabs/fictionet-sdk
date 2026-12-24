import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionTable
import StackProofs.Top.Glue.PollNetTraceReached
import UdpLayer.Top.PullSettles

/-! # What stands first in a send queue of a reached state was queued to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.firsts_outbound {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    FirstsOutbound p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp := by
  obtain ⟨_, _, _, udp⟩ := reached.udp.carrier.rows
  obtain ⟨table, plain⟩ := udp.bootstrap_table p.storage.udpLayer
  intro at_ x first
  obtain ⟨sock, row, heads⟩ := udp_first_is_head first
  obtain ⟨es, _, _, view⟩ := table.views at_ _ row
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp (heads view)
  obtain ⟨port, check, tos, hop, df, entry⟩ := plain.outbound at_ _ _ _ _ row view x List.mem_cons_self
  refine ⟨⟨_, _, _, _, _, entry⟩, fun unspec => ?_⟩
  have two : check = .Unspecified ∨ check = .Revoked := by
    rw [entry] at unspec
    cases check with
    | Unspecified => exact .inl rfl
    | Revoked => exact .inr rfl
    | Unchecked | Held | Withdrawn => cases unspec
  obtain ⟨t, here, _⟩ := table.complete at_ _ _ _ _ 0 x row view rfl ⟨_, _, _, _, _, entry, two⟩
  have mode := table.mode (.inl (List.ne_nil_of_mem here))
  unfold unspecified_source
  rcases two with rfl | rfl <;> simp [entry, mode]

#print axioms PublicReached.firsts_outbound

end StackGlue.Poll
