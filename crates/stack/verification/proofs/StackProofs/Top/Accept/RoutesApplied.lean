import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollNetTracePortDraws
import StackProofs.Top.Glue.PollReturnsTcpTablePolls

/-! # `apply_routes` puts the routes set since the last poll in force

It is no call, or the call `applyRoutes`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {next : p.Iface} {told : p.Sockets}

/-- What `apply_routes` leaves. -/
structure RoutesApplied (before after : p.State) : Prop where
  calls : ∃ calls : PublicTrace p before after, calls.portDraws = 0
  /-- No routes wait for a poll. -/
  clear : after.ifaceState.changed = false
  /-- The addresses and routes given are the same. -/
  given : after.ifaceState.cx = before.ifaceState.cx
  /-- The same socket holds each row. -/
  entries : TcpEntriesMetaEq p.tcp before.sockets.tcp after.sockets.tcp

theorem routes_applied
    (ran : iface.InterfaceOf.apply_routes p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, told)) :
    RoutesApplied before ((before.withIface next).withSockets told) := by
  by_cases waits : before.ifaceState.changed = true
  · obtain ⟨due, syncs⟩ := StackEffect.apply_routes_ran waits ran
    exact {
      calls := ⟨.cons (.applyRoutes next told waits ran) (.nil _), rfl⟩
      clear := due_routes_settle ((ite_eq_left waits).trans due)
      given := routes_due_keeps_context due
      entries := (sync_sockets_tcp_polled (reads := before.ifaceState.stack.last_now) syncs).entries }
  · rw [iface.InterfaceOf.apply_routes, ite_eq_right waits] at ran
    cases Library.ok_inj ran
    exact ⟨⟨.nil _, rfl⟩, Bool.eq_false_iff.mpr waits, rfl, .refl _ _⟩

#print axioms routes_applied

end StackAccept
