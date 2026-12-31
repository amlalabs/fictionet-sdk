import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollTcpTableRanAdd
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # A call on a listener moves a reached state to a reached state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {after : p.Sockets} {m : PublicModel p} {known : sockets.TcpHandle → Prop}

/-- One step of such a call does: a call on one socket makes its host calls, and a write of which socket comes next makes
none. -/
theorem ListenerStep.reached (step : ListenerStep p.tcp p.udp known state.sockets after) (reached : PublicReached p state m) :
    ∃ next seen, PublicStepValid p state (· = []) (· = []) m next seen ∧ PublicReached p (state.withSockets after) next := by
  have grew {larger table : p.TcpTable} {more : Bool} {opens : Usize → Prop} {calls}
      (grown : StackEffect.TcpTableGrown p.tcp state.sockets.tcp larger more)
      (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens larger calls table) :
      ∃ next seen, PublicStepValid p state (· = []) (· = []) m next seen ∧ PublicReached p (state.withTcp table) next :=
    let ⟨_, _, _, _, _, valid, there⟩ :=
      tcpRanOn_made (onDevice := (· = [])) (onIp := (· = [])) (iface := state.ifaceState) reached.lower rfl reached grown ran.1 ran.2.1 rfl
    ⟨_, _, valid, there⟩
  have ran {table : p.TcpTable} {opens : Usize → Prop} {calls}
      (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens state.sockets.tcp calls table) :=
    grew (.same p.storage.tcpLayer.rows _) ran
  cases step with
  | next _ run => exact ⟨m, [], .nothing rfl rfl, reached.tcpFacade (by rw [set_next_only run])⟩
  | add run =>
    obtain ⟨_, _, _, _, grown, -, -, -, done⟩ :=
      public_tcp_add_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) p.storage.tcpMemory p.storage.tcpEntries run
    rw [tcp_add_only run]
    exact grew grown done
  | setOptions _ run =>
    exact ran (public_tcp_set_options_calls (opens := fun _ => True) run).choose_spec.2
  | listen _ run =>
    exact ran (public_tcp_listen_calls (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) run).choose_spec.2
  | release _ run =>
    rw [tcp_release_only run]
    exact ran (public_tcp_release_calls p.storage.tcpLayer.rows p.storage.tcpMemory run).choose_spec.2
  | remove _ run =>
    rw [tcp_remove_only run]
    exact ran (public_tcp_remove_calls p.storage.tcpLayer.rows p.storage.tcpMemory run).choose_spec.2

theorem ListenerSteps.reached (steps : ListenerSteps p.tcp p.udp known state.sockets after) (reached : PublicReached p state m) :
    ∃ next seen, PublicStepValid p state (· = []) (· = []) m next seen ∧ PublicReached p (state.withSockets after) next := by
  induction steps with
  | refl => exact ⟨m, [], .nothing rfl rfl, reached⟩
  | tail _ step ih =>
    obtain ⟨_, _, valid, there⟩ := ih
    obtain ⟨_, _, more, last⟩ := step.reached there
    exact ⟨_, _, valid.then_still more fun _ _ a b => by rw [a, b]; rfl, last⟩

/-- Every call on a listener has a step. -/
theorem PublicCall.steps_on_listener {before after : p.State} (call : PublicCall p before after)
    (on : call.onListener = true) (reached : PublicReached p before m) : call.Steps m := by
  obtain ⟨steps, is⟩ := call.listener_steps on .any trivial fun _ _ => trivial
  obtain ⟨next, seen, valid, there⟩ := steps.reached reached
  rw [← is] at there
  cases call <;> first | exact ⟨next, seen, valid, there⟩ | exact nomatch on

end StackGlue.Poll
