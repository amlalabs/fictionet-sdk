import StackProofs.Effect.Iface.Addresses
import StackProofs.Top.Glue.PollConfigureGiven
import StackProofs.Top.Glue.PollEntryIpConfiguredFields
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! # What the layers hold of the addressing last applied

`AppliedHeld s a`: Link and IP hold the addresses of `a`, and what the interface shows differs from `a` in the routes
alone, and only while a change of them waits for a poll. The calls that set addresses (`set_ip_addrs`) and routes
(`set_routes`) keep it, and so does the configuration of a poll (`routes_due`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The stack and the interface hold the addressing `a` last applied. -/
structure AppliedHeld (s : iface.InterfaceOf R MB) (a : iface.Addressing) : Prop where
  link : LinkGiven s.stack.link a
  addrs4 : liveAddrs4 s.stack.ip = requested4 a
  gateway4 : liveGateway4 s.stack.ip = a.routing.gateway4
  /-- Only the routes shown may be newer. -/
  addresses : s.cx.addressing = { a with routing := s.cx.addressing.routing }
  routing : s.changed = false → s.cx.addressing.routing = a.routing
  /-- No stack refuses the addresses. -/
  taken : ∀ {before out : Stack R MB} {routing accepted},
    Stack.configure before a.v4 a.n4 a.v6 a.n6 routing = ok (accepted, out) → accepted = true
  fits : FitsTables s.stack.link a

/-- Whether a stack takes a configuration is a matter of its addresses. -/
private theorem taken_again {before out before' out' : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing routing' : given.Routing} {accepted : Bool}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (true, out))
    (again : Stack.configure before' v4 n4 v6 n6 routing' = ok (accepted, out')) : accepted = true := by
  cases accepted with
  | true => rfl
  | false =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    obtain ⟨_, _, _, _, len4, len6, front4, front6, refused⟩ := stack_configure_refused_addresses again
    obtain rfl := Library.ok_inj (stages.length4.symm.trans len4)
    obtain rfl := Library.ok_inj (stages.length6.symm.trans len6)
    obtain rfl := Library.ok_inj (stages.prefix4.symm.trans front4)
    obtain rfl := Library.ok_inj (stages.prefix6.symm.trans front6)
    exact absurd (Library.ok_inj (stages.valid.symm.trans refused)) (by decide)

variable {before after : iface.InterfaceOf R MB} {a requested : iface.Addressing}

/-- Frame lemma: a step that leaves what Link and IP were given, and what the interface shows, keeps it. -/
theorem AppliedHeld.of_same (held : AppliedHeld before a)
    (link4 : LinkAddress4.held4 after.stack.link = LinkAddress4.held4 before.stack.link)
    (broadcasts : after.stack.link.ipv4_broadcasts.val.take after.stack.link.broadcasts_len.val =
      before.stack.link.ipv4_broadcasts.val.take before.stack.link.broadcasts_len.val)
    (addrs6 : ∀ x, x ∈ heldAddrs6 after.stack.link ↔ x ∈ heldAddrs6 before.stack.link)
    (deviceMtu : after.stack.link.device_mtu = before.stack.link.device_mtu)
    (addrs4 : liveAddrs4 after.stack.ip = liveAddrs4 before.stack.ip)
    (gateway4 : liveGateway4 after.stack.ip = liveGateway4 before.stack.ip)
    (addressing : after.cx.addressing = before.cx.addressing) (changed : after.changed = before.changed) :
    AppliedHeld after a where
  link := ⟨link4.trans held.link.addrs4, by rw [broadcasts]; exact held.link.broadcasts, fun x => (addrs6 x).trans (held.link.addrs6 x)⟩
  addrs4 := addrs4.trans held.addrs4
  gateway4 := gateway4.trans held.gateway4
  addresses := by rw [addressing]; exact held.addresses
  routing := by rw [addressing, changed]; exact held.routing
  taken := held.taken
  fits := ⟨held.fits.four, held.fits.six, by rw [deviceMtu]; exact held.fits.on⟩

/-- The layers hold what an accepted configuration asked for. -/
private theorem of_accepted {deferred : Bool}
    (ran : NativeInterfaceConfigureRun before after requested deferred true) (ready : TablesReady before.stack)
    (fits : FitsTables before.stack.link requested) : AppliedHeld after requested := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran.native
  obtain ⟨_, owes⟩ := ready.owed
  have shown : after.cx.addressing = requested := congrArg (·.cx.addressing) ran.returned
  exact {
    link := stages.gives ready fits
    addrs4 := (stages.ip_holds4 ready.bounds).1.trans
      (List.take_of_length_le ((List.length_take_le _ _).trans (fits.four.trans_eq ready.four.symm)))
    gateway4 := (stack_configure_post_commit_native stages ready.bounds owes).1.gateway4Eq
    addresses := by rw [shown]
    routing := fun _ => by rw [shown]
    taken := taken_again ran.native
    fits := ⟨fits.four, fits.six, by rw [stack_configure_device_mtu ran.native ready.called]; exact fits.on⟩ }

/-- **The configuration of a poll** applies what the interface shows, and is never refused. -/
theorem AppliedHeld.routes_due (held : AppliedHeld before a) (ready : TablesReady before.stack)
    (ran : iface.InterfaceOf.routes_due before = ok after) : AppliedHeld after before.cx.addressing := by
  obtain ⟨accepted, run⟩ := native_interface_routes_due_of_run ran
  have fits : FitsTables before.stack.link before.cx.addressing := by
    rw [held.addresses]; exact ⟨held.fits.four, held.fits.six, held.fits.on⟩
  have native := run.native
  rw [held.addresses] at native
  obtain rfl := held.taken native
  exact of_accepted run ready fits

/-- **`set_ip_addrs`**: accepted, the layers hold the addresses given. Refused, nothing changed. -/
theorem AppliedHeld.set_ip_addrs (held : AppliedHeld before a) (ready : TablesReady before.stack)
    {cidrs : Slice given.GivenCidr} {answer : Bool}
    (ran : iface.InterfaceOf.set_ip_addrs before cidrs = ok (answer, after)) :
    AppliedHeld after (if answer then after.cx.addressing else a) := by
  rcases set_ip_addrs_made ran with ⟨-, rfl, rfl⟩ | ⟨_, v4, n4, v6, n6, routing, mid, -, -, fits, -, configured, rfl⟩
  · exact held
  have run := native_interface_configure_of_run configured
  cases answer with
  | false => rw [show mid = before from run.returned]; exact held
  | true =>
    have shown : mid.cx.addressing = ⟨v4, n4, v6, n6, routing⟩ := congrArg (·.cx.addressing) run.returned
    have now := of_accepted run ready ⟨fits.1, fits.2.1, fits.2.2⟩
    rw [← shown] at now
    exact { now with }

/-- **`set_routes`** changes the routes shown, for the next poll to apply. -/
theorem AppliedHeld.set_routes (held : AppliedHeld before a) (asGiven : given.GivenAddrs.split before.cx.given_addrs =
      ok (before.cx.addressing.v4, before.cx.addressing.n4, before.cx.addressing.v6, before.cx.addressing.n6))
    {routes : Slice given.GivenRoute} {answer : Bool}
    (ran : iface.InterfaceOf.set_routes before routes = ok (answer, after)) : AppliedHeld after a := by
  rcases StackEffect.iface_set_routes_made ran with rfl | ⟨_, _, _, _, _, _, split, -, rfl⟩
  · exact held
  cases Library.ok_inj (asGiven.symm.trans split)
  exact { held with addresses := by rw [held.addresses], routing := fun no => nomatch no }

#print axioms AppliedHeld.of_same
#print axioms AppliedHeld.routes_due
#print axioms AppliedHeld.set_ip_addrs
#print axioms AppliedHeld.set_routes

end StackGlue.Poll
