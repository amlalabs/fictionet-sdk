import StackProofs.Top.Glue.PollNativeInstalledRouteAdvance
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt

/-! The installed route decision at the actual standalone maintenance return. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The clock keeps the pending request. If there is one, the actual
configure stage records the native acceptance or refusal. The lower pull
and IPv6 synchronization keep the context and pending bit of that stage. -/
theorem PublicMaintenanceRun.route_application
    {before timed configured after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
    (stages : PublicMaintenanceRun before timestamp timed configured records lower changed after) :
    timed.cx = before.cx ∧ timed.changed = before.changed ∧
    after.cx = configured.cx ∧ after.changed = configured.changed ∧
      ((timed.changed = false ∧ configured = timed) ∨
       (timed.changed = true ∧ ∃ accepted,
         NativeInterfaceConfigureRun timed configured before.cx.addressing true accepted)) := by
  have clock : timed.cx = before.cx ∧ timed.changed = before.changed := by
    cases stages.clock <;> exact ⟨rfl, rfl⟩
  have returned : after.cx = configured.cx ∧ after.changed = configured.changed := by
    have cx := congrArg (fun s : iface.InterfaceOf R MB => s.cx) stages.returned
    have pending := congrArg (fun s : iface.InterfaceOf R MB => s.changed) stages.returned
    exact ⟨cx, pending⟩
  refine ⟨clock.1, clock.2, returned.1, returned.2, ?_⟩
  cases same : timed.changed with
  | false =>
    have route := maintenanceRoutes_iff.mpr stages.routes
    rw [same] at route
    exact Or.inl ⟨rfl, (Library.ok_inj route).symm⟩
  | true =>
    have route := maintenanceRoutes_iff.mpr stages.routes
    rw [same] at route
    obtain ⟨accepted, native⟩ := native_interface_routes_due_of_run route
    rw [clock.1] at native
    exact .inr ⟨rfl, accepted, native⟩

theorem PublicMaintenanceRun.installed_routes_after_decision
    {before timed configured after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
    {applied : iface.Addressing}
    (stages : PublicMaintenanceRun before timestamp timed configured records lower changed after)
    (installed : InstalledRoutesFrom before applied) :
    (timed.changed = false ∧ configured = timed ∧ InstalledRoutesFrom configured applied) ∨
    (timed.changed = true ∧ ∃ accepted,
      NativeInterfaceConfigureRun timed configured before.cx.addressing true accepted ∧
      InstalledRoutesFrom configured (if accepted then before.cx.addressing else applied)) := by
  have timedInstalled : InstalledRoutesFrom timed applied := by
    cases stages.clock <;> exact installed
  rcases stages.route_application.2.2.2.2 with ⟨unchanged, same⟩ | ⟨pending, accepted, native⟩
  · exact .inl ⟨unchanged, same, same ▸ timedInstalled⟩
  · exact .inr ⟨pending, accepted, native, native.advance_installed_routes timedInstalled⟩

#print axioms PublicMaintenanceRun.route_application
#print axioms PublicMaintenanceRun.installed_routes_after_decision

end StackGlue.Poll
