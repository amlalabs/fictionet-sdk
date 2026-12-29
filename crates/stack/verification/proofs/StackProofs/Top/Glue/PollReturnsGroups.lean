import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicMulticastApplication
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # The multicast group calls return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- IP's tables as the group calls read them. -/
theorem PublicReached.multicastReady (reached : PublicReached p before model) :
    ∃ owed, MulticastReady before.ifaceState.stack.ip owed := by
  have unified : IpNativeUnifiedRel model.base.ipCfg [] [] [] publicInitialSix model.base.ipStart
      before.ifaceState.stack.ip model.ipLog model.ipEvents := by
    rcases reached.lower.lower with ⟨_, _, ip, _⟩ | ⟨_, ip, _⟩ <;> exact ip
  obtain ⟨_, _, _, _, _, _, atSt⟩ := unified
  exact ⟨_, atSt.multicastReady⟩

private theorem group_call (reached : PublicReached p before model) (call : MulticastCall) :
    ∃ answer next, call.run before.ifaceState.stack = ok (answer, next) := by
  obtain ⟨_, ready⟩ := reached.multicastReady
  exact multicast_call_returns ready call

theorem PublicReached.joinGroup4_returns (reached : PublicReached p before model) (group : U32) :
    (PublicAsk.joinGroup4 group : PublicAsk p).Returns before :=
  let ⟨answer, stack, run⟩ := group_call reached (.join4 group)
  ⟨answer, _, StackEffect.interface_join_group4_iff.mpr ⟨stack, run, rfl⟩⟩

theorem PublicReached.joinGroup6_returns (reached : PublicReached p before model) (group : U128) :
    (PublicAsk.joinGroup6 group : PublicAsk p).Returns before :=
  let ⟨answer, stack, run⟩ := group_call reached (.join6 group)
  ⟨answer, _, StackEffect.interface_join_group6_iff.mpr ⟨stack, run, rfl⟩⟩

theorem PublicReached.leaveGroup4_returns (reached : PublicReached p before model) (group : U32) :
    (PublicAsk.leaveGroup4 group : PublicAsk p).Returns before :=
  let ⟨answer, stack, run⟩ := group_call reached (.leave4 group)
  ⟨answer, _, StackEffect.interface_leave_group4_iff.mpr ⟨stack, run, rfl⟩⟩

theorem PublicReached.leaveGroup6_returns (reached : PublicReached p before model) (group : U128) :
    (PublicAsk.leaveGroup6 group : PublicAsk p).Returns before :=
  let ⟨answer, stack, run⟩ := group_call reached (.leave6 group)
  ⟨answer, _, StackEffect.interface_leave_group6_iff.mpr ⟨stack, run, rfl⟩⟩

theorem PublicReached.hasGroup4_returns (reached : PublicReached p before model) (group : U32) :
    (PublicAsk.hasGroup4 group : PublicAsk p).Returns before := by
  change ∃ answer, Stack.has_group4 p.link.mem p.ip.mem before.ifaceState.stack group = ok answer
  obtain ⟨_, ready⟩ := reached.multicastReady
  obtain ⟨answer, run, _⟩ := Library.ok_of_spec
    (IpLayerHost.host_has_group4_spec _ before.ifaceState.stack.ip.host group ready.groups4)
  exact ⟨answer, run⟩

theorem PublicReached.hasGroup6_returns (reached : PublicReached p before model) (group : U128) :
    (PublicAsk.hasGroup6 group : PublicAsk p).Returns before := by
  change ∃ answer, Stack.has_group6 p.link.mem p.ip.mem before.ifaceState.stack group = ok answer
  obtain ⟨_, ready⟩ := reached.multicastReady
  obtain ⟨answer, run, _⟩ := Library.ok_of_spec
    (IpLayerHost.host_has_group6_spec _ before.ifaceState.stack.ip.host group ready.groups6)
  exact ⟨answer, run⟩

#print axioms PublicReached.multicastReady
#print axioms PublicReached.joinGroup4_returns
#print axioms PublicReached.joinGroup6_returns
#print axioms PublicReached.leaveGroup4_returns
#print axioms PublicReached.leaveGroup6_returns
#print axioms PublicReached.hasGroup4_returns
#print axioms PublicReached.hasGroup6_returns

end StackGlue.Poll
