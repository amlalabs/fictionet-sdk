import StackProofs.Top.Glue.PollNetTraceSocketsTold

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `syncSockets` made a step `SettingOf` names: nothing when the sockets hold the stack's generation, else the
run of one slow sync. -/
theorem PublicCall.syncSockets_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    (PublicCall.syncSockets (p := p) (before := before) next ran : PublicCall p before
      (before.withSockets next)).StepsSaw model :=
  let ⟨_, _, named, valid, there⟩ := reached.sockets_told ran
  .setting valid there named

#print axioms PublicCall.syncSockets_steps

end StackGlue.Poll
