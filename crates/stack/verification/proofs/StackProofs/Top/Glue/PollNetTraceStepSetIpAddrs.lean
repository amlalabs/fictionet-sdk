import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceAddressesGiven
import StackProofs.Top.Glue.PollNetTraceSocketsTold

/-! The public `setIpAddrs` call moves a reached state to a reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setIpAddrs` made the step of a list that is refused (`SettingOf`) or of one that is taken (`Saw.taken`). -/
theorem PublicCall.setIpAddrs_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {next : p.Iface} {told : p.Sockets}
    (ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)) :
    (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next told ran : PublicCall p before
      ((before.withIface next).withSockets told)).StepsSaw model := by
  obtain ⟨given, gives, tells⟩ := StackEffect.set_ip_addrs_ran ran
  obtain ⟨mid, taking, gave, valid, there⟩ := reached.addresses_given gives
  rcases tells with ⟨rfl, rfl, rfl⟩ | ⟨rfl, tells⟩
  · refine .setting { valid with ipSteps := ?_ } there ⟨rfl, gave⟩
    obtain ⟨rows, steps, made⟩ := valid.ipSteps
    exact ⟨rows, ⟨_, _, [], gives, steps, .inl ⟨rfl, rfl⟩, (List.append_nil _).symm⟩, made⟩
  · obtain ⟨last, telling, valid', there', kept, timed, -, unasked⟩ :=
      (public_told_ran (public_poll_step_laws p) there tells).shows_all there
    exact ⟨last, _, .taken cidrs ran gives gave ⟨there, valid'.follows, kept.tells fun _ => trivial, timed, unasked⟩,
      valid.then_still { valid' with device := valid'.device.1 }
        fun _ _ takes tells => ⟨_, _, _, gives, takes, .inr ⟨rfl, tells⟩, rfl⟩, there'⟩

#print axioms PublicCall.setIpAddrs_steps

end StackGlue.Poll
