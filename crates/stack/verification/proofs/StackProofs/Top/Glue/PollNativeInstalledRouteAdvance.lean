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
    simpa [InstalledRoutesFrom, same] using installed
  | true => exact step.installed_routes

end StackGlue.Poll
