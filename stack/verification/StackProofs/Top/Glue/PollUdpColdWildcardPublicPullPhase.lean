import StackProofs.Top.Glue.PollReceivePrepPull

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- After the real transport pull and IPv6 maintenance, a second native
socket sync runs precisely on the changed-generation branch. -/
inductive PullPhaseSocketSync
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (state : iface.InterfaceOf R MB) (pulled : Socks) :
    Bool → Socks → Prop where
  | unchanged : PullPhaseSocketSync tcp udp state pulled false pulled
  | current (check : facade.needs_config_sync pulled.config_gen state.stack.config_gen = ok false) :
      PullPhaseSocketSync tcp udp state pulled true pulled
  | changed {out : Socks}
      (check : facade.needs_config_sync pulled.config_gen state.stack.config_gen = ok true)
      (sync : iface.InterfaceOf.sync_sockets_slow tcp udp state pulled = ok out) :
      PullPhaseSocketSync tcp udp state pulled true out

/-- The actual pull phase first processes any native lower reports and
pulls transports at the resulting clock, then checks the reached generation.
The quiet flag is read before any second configuration sync. -/
theorem pull_phase_transport_steps
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after)) :
    ∃ lower afterLink changed pulled,
      (if start.stack.link.owed_up_len > 0#usize || start.stack.last_now ≥ start.stack.link_due
        then Stack.drain_link_up (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) start.stack before
        else ok (start.stack, before)) = ok (lower, afterLink) ∧
      sockets.upper.SocketSet.pull_transports tcp udp afterLink lower.last_now = ok pulled ∧
      Stack.sync6 lower = ok (changed, final.stack) ∧
      final = { start with stack := final.stack } ∧ quiet = pulled.udp_quiet ∧
      PullPhaseSocketSync tcp udp final pulled changed after := by
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, maintained, pulled⟩, maintenance, _⟩ := Library.bind_ok_inv native
  rw [pull_phase_eq tcp udp start before maintenance] at run
  rw [poll_maintenance_now_eq tcp udp start.stack before] at maintenance
  obtain ⟨⟨lower, afterLink⟩, link, maintenance⟩ := Library.bind_ok_inv maintenance
  obtain ⟨pulled', transport, maintenance⟩ := Library.bind_ok_inv maintenance
  obtain ⟨⟨changed', maintained'⟩, v6, maintenance⟩ := Library.bind_ok_inv maintenance
  cases Library.ok_inj maintenance
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨_, _, false, _, link, transport, v6, rfl, rfl, .unchanged⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needed, check, run⟩ := Library.bind_ok_inv run
    cases needed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases Library.ok_inj run
      exact ⟨_, _, true, _, link, transport, v6, rfl, rfl, .current check⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨_, _, true, _, link, transport, v6, rfl, rfl, .changed check sync⟩

#print axioms pull_phase_transport_steps

end StackGlue.Poll
