import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceSocketsTold
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setAnyIp`, on or off, shows one event of IP, the setting with what the stack read, and then the sockets hear of it. -/
theorem PublicCall.setAnyIp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {on : Bool} {next : p.Iface} {told : p.Sockets}
    (ran : iface.InterfaceOf.set_any_ip p.link.mem p.ip.mem p.tcp p.udp before.ifaceState on before.sockets = ok (next, told)) :
    (PublicCall.setAnyIp (p := p) (before := before) on next told ran : PublicCall p before
      ((before.withIface next).withSockets told)).StepsSaw model := by
  obtain ⟨sets, same, syncs⟩ := StackEffect.set_any_ip_ran ran
  obtain ⟨_, now, valid, there⟩ := reached.any_ip_set sets
  rw [show before.withStack next.stack = before.withIface next from congrArg before.withIface same.symm] at there
  obtain ⟨_, _, heard, quiet, last⟩ := there.sockets_told syncs
  exact .setting (valid.then_still quiet fun _ _ one none_ => by rw [none_, List.append_nil]; exact one) last
    ⟨_, now, _, _, _, ⟨rfl, rfl⟩, heard, rfl⟩

#print axioms PublicCall.setAnyIp_steps

end StackGlue.Poll
