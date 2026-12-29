import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollInstalledRoutes
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! Advance the installed addressing from the result of the actual native call. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Successful configuration installs the request in either explicit or
deferred mode. Both forms of refusal retain the prior installed addressing. -/
theorem NativeInterfaceConfigureRun.advance_installed_routes
    {before after : ifaceOn! lm im} {applied requested : iface.Addressing}
    {deferred accepted : Bool}
    (step : NativeInterfaceConfigureRun before after requested deferred accepted)
    (installed : InstalledRoutesFrom before applied) :
    InstalledRoutesFrom after (if accepted then requested else applied) := by
  cases accepted with
  | false =>
    have same := (stack_configure_native_refused step.native).1
    simpa [InstalledRoutesFrom, InstalledContextRoutes, same] using installed
  | true =>
    have actual := congrArg (fun state : ifaceOn! lm im => state.cx.addressing) step.returned
    change after.cx.addressing = requested at actual
    change InstalledRoutesFrom after requested
    rw [← actual]
    exact InstalledRoutesFrom.of_context step.installed_routes

/-- An addressing request records the new context and pending flag while
leaving the last applied addressing's installed route table intact. -/
theorem native_set_addressing_preserves_installed_routes
    {before after : ifaceOn! lm im} {applied requested : iface.Addressing}
    (step : iface.InterfaceOf.set_addressing lm.mem im.mem before requested = ok after)
    (installed : InstalledRoutesFrom before applied) :
    after.cx.addressing = requested ∧ after.changed = true ∧ InstalledRoutesFrom after applied := by
  rw [native_interface_set_addressing_of_run step]
  exact ⟨rfl, rfl, installed⟩

end StackGlue.Poll
