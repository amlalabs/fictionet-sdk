import StackProofs.Top.Glue.PollNativeConfigureReadiness
import StackProofs.Top.Glue.PollNativeInstalledRouteAdvance
import StackProofs.Top.Glue.PollStateInvariant

/-! Public configure's readback at the same return as its installed routes. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The fields used at the next public boundary after either form of configure. -/
structure PublicConfigureReachedFields (before after : iface.InterfaceOf R MB)
    (applied : iface.Addressing) : Prop where
  ready : LowerStackReady after.stack
  ifaceFields : PollIfaceInvariants after
  lower : LinkConfigStable before.stack.link after.stack.link
  ip : IpConfigStable before.stack.ip after.stack.ip
  clock : after.stack.last_now = before.stack.last_now
  turn : after.stack.turn = before.stack.turn
  ifaceTime : after.now = before.now
  deviceMtu : after.cx.device_ip_mtu = before.cx.device_ip_mtu
  installed : InstalledRoutesFrom after applied

/-- The native configure result is the state with these clocks, stable fields,
and installed routes. Deferred refusal only clears the pending bit. -/
theorem NativeInterfaceConfigureRun.reached_fields
    {before after : iface.InterfaceOf R MB} {applied requested : iface.Addressing}
    {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before after requested deferred accepted)
    (ready : LowerStackReady before.stack) (ifaceFields : PollIfaceInvariants before)
    (installed : InstalledRoutesFrom before applied) :
    PublicConfigureReachedFields before after (if accepted then requested else applied) := by
  obtain ⟨ready', clock⟩ := stack_configure_keeps_ready ran.native ready
  have installed' := ran.advance_installed_routes installed
  have ⟨ifaceTime, deviceMtu⟩ :
      after.now = before.now ∧ after.cx.device_ip_mtu = before.cx.device_ip_mtu := by
    cases accepted
    · cases deferred <;> rw [ran.returned] <;> exact ⟨rfl, rfl⟩
    · rw [ran.returned]
      exact ⟨rfl, rfl⟩
  have fields' : PollIfaceInvariants after := by
    refine ⟨?_, ?_, ready'.linkDue⟩
    · rw [clock]
      exact ifaceFields.lastNowLeMax
    · rw [ifaceTime, clock]
      exact ifaceFields.clockMicros
  have ⟨link, ip, turn⟩ : LinkConfigStable before.stack.link after.stack.link ∧
      IpConfigStable before.stack.ip after.stack.ip ∧ after.stack.turn = before.stack.turn := by
    cases accepted with
    | false =>
      rw [(stack_configure_native_refused ran.native).1]
      exact ⟨LinkConfigStable.refl _, IpConfigStable.refl _, rfl⟩
    | true =>
      obtain ⟨_, link, ip, turn, _⟩ := stack_configure_factor ran.native
      exact ⟨link, ip, turn⟩
  exact ⟨ready', fields', link, ip, clock, turn, ifaceTime, deviceMtu, installed'⟩

#print axioms NativeInterfaceConfigureRun.reached_fields

end StackGlue.Poll
