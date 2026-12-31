import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # A step of a call on a listener is a public call on one socket

Or it writes which socket comes next in the list. So what such a write and every call on one socket keep, a call on a
listener keeps (`PublicCall.along_listener`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {ss : p.Sockets} {m : PublicModel p}

theorem ListenerStep.call (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) before.sockets ss) :
    (∃ call : PublicCall p before (before.withSockets ss), call.onListener = false) ∨
      ∃ h next table, sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table ∧
        ss = { before.sockets with tcp := table } := by
  cases step with
  | next _ ran => exact .inr ⟨_, _, _, ran, rfl⟩
  | add ran => exact .inl ⟨.addTcp _ _ _ ran, rfl⟩
  | setOptions names ran => exact .inl ⟨.setTcpOptions _ names _ _ _ (StackEffect.tcp_view_set_options p.tcp ▸ ran), rfl⟩
  | listen names ran => exact .inl ⟨.listen _ names _ _ _ (StackEffect.tcp_view_listen p.tcp ▸ ran), rfl⟩
  | release names ran => exact .inl ⟨.releaseTcp _ names _ _ ran, rfl⟩
  | remove names ran => exact .inl ⟨.removeTcp _ names _ _ ran, rfl⟩

/-- Such steps keep the table. -/
theorem PublicReached.tcpTableKept_listener (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp)
    (steps : ListenerSteps p.tcp p.udp (·.tag ≠ 0#u64) before.sockets ss) : PublicTcpTableKept p ss.tcp :=
  have ⟨numbered, ready⟩ := reached.tcpLive.listener_kept kept.toTcpRowsNumbered kept.ready steps
  have step := SocketSetStep.listener steps
  ⟨numbered, ready, step.keeps_settings_fit p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory kept.fit,
    (tcpNamedTagged_frame p.storage.tcpEntries).step (tcpNamedTagged_set p.storage.tcpEntries) p.storage.tcpLayer
      p.storage.tcpMemory step kept.tagged⟩

/-- What the calls on one socket and the writes of which comes next keep, a call on a listener keeps. -/
theorem PublicCall.along_listener {I : p.State → PublicModel p → Prop} (call : PublicCall p before after)
    (on : call.onListener = true) (reached : PublicReached p before m) (kept : PublicTcpTableKept p before.sockets.tcp)
    (next : ∀ {a : p.State} {m : PublicModel p} {h next table}, PublicReached p a m → PublicTcpTableKept p a.sockets.tcp →
      sockets.tcp_calls.TcpSockets.set_next p.tcp a.sockets.tcp h next = ok table → I a m → I (a.withTcp table) m)
    (one : ∀ {a b : p.State} {m : PublicModel p} (call : PublicCall p a b), call.onListener = false → PublicReached p a m →
      PublicTcpTableKept p a.sockets.tcp → I a m → ∃ m', PublicReached p b m' ∧ I b m')
    (start : I before m) : ∃ m', PublicReached p after m' ∧ I after m' := by
  obtain ⟨steps, is⟩ := call.listener_steps on
    (tcpNamedTagged_names p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory) kept.tagged fun _ => id
  suffices all : PublicTcpTableKept p after.sockets.tcp ∧
      ∃ m', PublicReached p (before.withSockets after.sockets) m' ∧ I (before.withSockets after.sockets) m' by
    rw [is]; exact all.2
  generalize after.sockets = ss at steps
  induction steps with
  | refl => exact ⟨kept, m, reached, start⟩
  | tail _ step ih =>
    obtain ⟨kept, _, there, holds⟩ := ih
    refine ⟨there.tcpTableKept_listener kept (.single step), ?_⟩
    obtain ⟨call, single⟩ | ⟨_, _, _, ran, rfl⟩ := ListenerStep.call (before := before.withSockets _) step
    · exact one call single there kept holds
    · exact ⟨_, there.tcpFacade (by rw [set_next_only ran]), next there kept ran holds⟩

end StackGlue.Poll
