import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! The public `setIpAddrs` call moves a reached state to a reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setIpAddrs` moves a reached state to a reached state. A refused list leaves the interface
as it was and shows nothing. Any other list is the `configure` of the addressing made from it,
accepted or refused, with the list kept beside the stack when accepted. -/
theorem PublicCall.setIpAddrs_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface}
      (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
    (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next ran : PublicCall p before
    (before.withIface next)).Steps model := by
  rcases set_ip_addrs_made ran with
    ⟨refused, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, carried, routed, configured, rfl⟩
  · exact .quiet rfl reached (Or.inl ⟨refused, rfl⟩)
  · cases answer
    all_goals
      obtain ⟨target, seen, valid, there⟩ := reached.configure_steps configured (.setIpAddrs cidrs _ _ ran) rfl
        (Or.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, carried, routed, rfl⟩)
    · exact ⟨target, seen, valid, there⟩
    · exact ⟨target, seen, valid, there.sameStack (next := { mid with cx := { mid.cx with given_addrs := addrs } })
        rfl rfl rfl⟩

#print axioms PublicCall.setIpAddrs_steps

end StackGlue.Poll
