import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_configure
import FictionetStack.Groups.iface_InterfaceOf_routes_due
import StackProofs.Effect.Iface.Asked
import StackProofs.Top.Glue.PollInstalledRoutes
import StackProofs.Top.Glue.PollNativeConfigureOwed
import StackProofs.Effect.Iface.RoutesDue

/-! Literal public addressing transitions and the owed queue at their actual returns. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Explicit configure and the deferred routes-due stage share the exact
Stack call. A deferred refusal clears the pending bit, while an explicit
refusal preserves the original Interface. -/
structure NativeInterfaceConfigureRun (before after : ifaceOn! lm im)
    (requested : iface.Addressing) (deferred accepted : Bool) : Prop where
  native :
    Stack.configure lm.mem im.mem before.stack requested.v4 requested.n4 requested.v6 requested.n6
      requested.routing = ok (accepted, after.stack)
  returned : after =
    if accepted then
      { before with stack := after.stack, changed := false }
    else if deferred then { before with changed := false }
    else before

theorem native_interface_configure_of_run
    {before after : ifaceOn! lm im} {requested : iface.Addressing} {accepted : Bool}
    (run : iface.InterfaceOf.configure lm.mem im.mem before requested = ok (accepted, after)) :
    NativeInterfaceConfigureRun before after requested false accepted := by
  unfold iface.InterfaceOf.configure at run
  obtain ⟨⟨answer, stack⟩, configured, run⟩ := Library.bind_ok_inv run
  cases answer with
  | false =>
    have sameStack := (stack_configure_native_refused configured).1
    subst stack
    obtain ⟨answerEq, afterEq⟩ := Library.ok_pair_inj run
    subst accepted after
    exact ⟨configured, rfl⟩
  | true =>
    obtain ⟨answerEq, afterEq⟩ := Library.ok_pair_inj run
    subst accepted after
    exact ⟨configured, rfl⟩

/-- An accepted deferred configure leaves what the explicit one of the same addressing does. -/
theorem NativeInterfaceConfigureRun.accepted_configure {before after : ifaceOn! lm im}
    {requested : iface.Addressing} {deferred : Bool}
    (run : NativeInterfaceConfigureRun before after requested deferred true) :
    iface.InterfaceOf.configure lm.mem im.mem before requested = ok (true, after) := by
  unfold iface.InterfaceOf.configure
  rw [run.native, Std.bind_ok]
  exact congrArg (fun next => ok (true, next)) run.returned.symm

theorem native_interface_routes_due_of_run
    {before after : ifaceOn! lm im}
    (run : iface.InterfaceOf.routes_due lm.mem im.mem before = ok after) :
    ∃ accepted, NativeInterfaceConfigureRun before after before.cx.asked true accepted := by
  rw [StackEffect.routes_due_eq] at run
  obtain ⟨⟨accepted, stack⟩, configured, run⟩ := Library.bind_ok_inv run
  obtain rfl := (Library.ok_inj run).symm
  cases accepted with
  | false =>
    have sameStack := (stack_configure_native_refused configured).1
    subst stack
    exact ⟨false, configured, rfl⟩
  | true => exact ⟨true, configured, rfl⟩

/-- An accepted explicit or deferred configure installs the ordered, clipped static routes of the addressing requested. -/
theorem NativeInterfaceConfigureRun.installed_routes
    {before after : ifaceOn! lm im} {requested : iface.Addressing} {deferred : Bool}
    (step : NativeInterfaceConfigureRun before after requested deferred true) : InstalledRoutesFrom after requested := by
  obtain ⟨stages⟩ := Stack_configure_native_stages step.native
  obtain ⟨v4Len, v6Len, v4Table, v6Table, limits⟩ := stages.returned_static_routes
  unfold InstalledRoutesFrom
  rw [limits]
  exact ⟨v4Len, v6Len, v4Table, v6Table⟩

end StackGlue.Poll
