import LinkLayer.Effect.ReceiveLimit.LimitedFields
import LinkLayer.Top.AddressesKept
import StackProofs.Top.Glue.PollAddressesHeld
import StackProofs.Top.Glue.PollConfigureGiven
import StackProofs.Top.Glue.PollEntryIpConfiguredFields
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativePublicConfigure
import StackProofs.Top.Glue.PollSetIpAddrsShown

/-! # What the layers hold of the addressing last applied

`AppliedHeld s a`: Link and IP hold the addresses of `a`, and what the interface shows differs from `a` in the routes
alone, and only while a change of them waits for a poll. The calls that set addresses (`set_ip_addrs`) and routes
(`set_routes`) keep it, and so does the configuration of a poll (`routes_due`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The ordered IPv6 CIDRs configured in IP, with assignment and deprecation read separately. -/
def ipConfiguredCidrs6 (ip : StackDriven.IpState im) : List (List UInt8 × Nat) :=
  (ip.host.six.addresses.val.take ip.host.six.len.val).map IpLayerSend.cidr6Of

/-- The default gateways that IP was given, of IPv4 and of IPv6. -/
def givenGateways (ip : StackDriven.IpState im) : U32 × U128 := (ip.host.config.gateway4, ip.host.six.gateway)

/-- The stack and the interface hold the addressing `a` last applied. -/
structure AppliedHeld (s : ifaceOn! lm im) (a : iface.Addressing) : Prop where
  link : LinkGiven s.stack.link a
  addrs4 : liveAddrs4 s.stack.ip = requested4 a
  configured6 : ipConfiguredCidrs6 s.stack.ip = (requested6 a).map IpLayerSend.cidr6Of
  gateways : givenGateways s.stack.ip = (a.routing.gateway4, a.routing.gateway6)
  context : AddressesHeld s.cx
  /-- Only the routes shown may be newer. -/
  addresses : s.cx.asked = { a with routing := s.cx.asked.routing }
  routing : s.changed = false → s.cx.asked.routing = a.routing
  /-- No stack refuses the addresses. -/
  taken : ∀ {before out : stackOn! lm im} {routing accepted},
    Stack.configure lm.mem im.mem before a.v4 a.n4 a.v6 a.n6 routing = ok (accepted, out) → accepted = true
  fits : FitsTables s.stack.link a

/-- Whether a stack takes a configuration is a matter of its addresses. -/
private theorem taken_again {before out before' out' : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing routing' : given.Routing} {accepted : Bool}
    (ran : Stack.configure lm.mem im.mem before v4 n4 v6 n6 routing = ok (true, out))
    (again : Stack.configure lm.mem im.mem before' v4 n4 v6 n6 routing' = ok (accepted, out')) : accepted = true := by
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

variable {before after : ifaceOn! lm im} {a requested : iface.Addressing}

/-- Frame lemma: a step that leaves what Link and IP were given, and of the context moves the ports at most, keeps
it. -/
theorem AppliedHeld.of_same (held : AppliedHeld before a)
    (link4 : LinkAddress4.held4 after.stack.link = LinkAddress4.held4 before.stack.link := by rfl)
    (broadcasts : after.stack.link.ipv4_broadcasts.val.take after.stack.link.broadcasts_len.val =
      before.stack.link.ipv4_broadcasts.val.take before.stack.link.broadcasts_len.val := by rfl)
    (addrs6 : ∀ x, x ∈ heldAddrs6 after.stack.link ↔ x ∈ heldAddrs6 before.stack.link := by exact fun _ => .rfl)
    (deviceMtu : after.stack.link.device_mtu = before.stack.link.device_mtu := by rfl)
    (addrs4 : liveAddrs4 after.stack.ip = liveAddrs4 before.stack.ip := by rfl)
    (gateways : givenGateways after.stack.ip = givenGateways before.stack.ip := by rfl)
    (context : after.cx = { before.cx with ports := after.cx.ports } := by rfl)
    (changed : after.changed = before.changed := by rfl)
    (configured6 : ipConfiguredCidrs6 after.stack.ip = ipConfiguredCidrs6 before.stack.ip := by rfl) : AppliedHeld after a where
  link := ⟨link4.trans held.link.addrs4, by rw [broadcasts]; exact held.link.broadcasts, fun x => (addrs6 x).trans (held.link.addrs6 x)⟩
  addrs4 := addrs4.trans held.addrs4
  configured6 := configured6.trans held.configured6
  gateways := gateways.trans held.gateways
  context := held.context.of_same (congrArg (·.asked) context)
  addresses := by rw [context]; exact held.addresses
  routing := by rw [context, changed]; exact held.routing
  taken := held.taken
  fits := ⟨held.fits.four, held.fits.six, by rw [deviceMtu]; exact held.fits.on⟩

/-- Frame lemma: the same of a step that leaves Link as it was. -/
theorem AppliedHeld.same_link (held : AppliedHeld before a) (link : after.stack.link = before.stack.link)
    (addrs4 : liveAddrs4 after.stack.ip = liveAddrs4 before.stack.ip := by rfl)
    (gateways : givenGateways after.stack.ip = givenGateways before.stack.ip := by rfl)
    (context : after.cx = { before.cx with ports := after.cx.ports } := by rfl)
    (changed : after.changed = before.changed := by rfl)
    (configured6 : ipConfiguredCidrs6 after.stack.ip = ipConfiguredCidrs6 before.stack.ip := by rfl) : AppliedHeld after a :=
  held.of_same (by rw [link]) (by rw [link]) (fun _ => by rw [link]) (by rw [link]) addrs4 gateways context changed configured6

/-- Another receive limit changes nothing that was asked for. -/
theorem AppliedHeld.any_limit {limit : Usize} :
    AppliedHeld { before with stack.link := LinkLayerTop.limited limit before.stack.link } a ↔ AppliedHeld before a := by
  have four := LinkLayerTop.AddressesKept.held4_eq
    (LinkLayerTop.AddressesKept.set_receive_limit (LinkLayerTop.set_receive_limit_eq lm.mem before.stack.link limit))
  have six : heldAddrs6 (LinkLayerTop.limited limit before.stack.link) = heldAddrs6 before.stack.link := by
    simp only [heldAddrs6, LinkAddress6.held6, LinkLayerTop.limited_nd]
  have mtu := LinkReceiveLimit.limited_device_mtu limit before.stack.link
  constructor <;> intro held
  · exact held.of_same four.symm
      (by simp only [LinkReceiveLimit.limited_ipv4_broadcasts, LinkReceiveLimit.limited_broadcasts_len])
      (fun _ => by rw [six]) mtu.symm
  · exact held.of_same four (by simp only [LinkReceiveLimit.limited_ipv4_broadcasts, LinkReceiveLimit.limited_broadcasts_len])
      (fun _ => by rw [six]) mtu

/-- The layers hold what an accepted configuration asked for, once the interface shows it. -/
private theorem of_accepted (ran : Stack.configure lm.mem im.mem before.stack requested.v4 requested.n4 requested.v6 requested.n6
      requested.routing = ok (true, after.stack)) (ready : TablesReady before.stack)
    (fits : FitsTables before.stack.link requested) (shown : after.cx.asked = requested)
    (context : AddressesHeld after.cx) : AppliedHeld after requested := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  replace ready := ready.clocked
  obtain ⟨_, owes⟩ := ready.owed
  have post := (stack_configure_post_commit_native stages ready.bounds owes).1
  exact {
    link := stages.gives ready fits
    addrs4 := (stages.ip_holds4 ready.bounds).1.trans
      (List.take_of_length_le ((List.length_take_le _ _).trans (fits.four.trans_eq ready.four.symm)))
    configured6 := by
      have size : requested.v6.val.length = 8 := requested.v6.property
      rw [ipConfiguredCidrs6, post.sixAddrsEq, post.sixLenEq, requested6]
      congr 1
      exact List.take_eq_take_iff.mpr (by simp [size])
    gateways := Prod.ext post.gateway4Eq post.sixGatewayEq
    context
    addresses := by rw [shown]
    routing := fun _ => by rw [shown]
    taken := taken_again ran
    fits := ⟨fits.four, fits.six, by rw [stack_configure_device_mtu ran ready.called]; exact fits.on⟩ }

/-- Once the pending flag is clear, the interface shows the applied addressing, including routes. -/
theorem AppliedHeld.addressing_of_clear (held : AppliedHeld before a) (clear : before.changed = false) :
    before.cx.asked = a := by
  calc
    before.cx.asked = { a with routing := before.cx.asked.routing } := held.addresses
    _ = a := by rw [held.routing clear]

/-- Link holds the addresses shown, and the tables have a place for each. -/
theorem AppliedHeld.shown (held : AppliedHeld before a) : LinkGiven before.stack.link before.cx.asked ∧
    FitsTables before.stack.link before.cx.asked := by
  rw [held.addresses]
  exact ⟨⟨held.link.addrs4, held.link.broadcasts, held.link.addrs6⟩, ⟨held.fits.four, held.fits.six, held.fits.on⟩⟩

/-- **The configuration of a poll** is never refused, and applies what the interface shows. -/
theorem AppliedHeld.routes_due (held : AppliedHeld before a) (ready : TablesReady before.stack) {accepted : Bool}
    (run : NativeInterfaceConfigureRun before after before.cx.asked true accepted) :
    accepted = true ∧ AppliedHeld after before.cx.asked := by
  have native := run.native
  rw [held.addresses] at native
  obtain rfl := held.taken native
  have same : after.cx = before.cx := congrArg (·.cx) run.returned
  exact ⟨rfl, of_accepted run.native ready held.shown.2 (by rw [same]) (by rw [same]; exact held.context)⟩

/-- **`set_ip_addrs`**: accepted, the layers hold the addresses given. Refused, nothing changed. -/
theorem AppliedHeld.set_ip_addrs (held : AppliedHeld before a) (ready : TablesReady before.stack)
    {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (answer, after)) :
    AppliedHeld after (if answer then after.cx.asked else a) := by
  have context := held.context.set_ip_addrs ran
  rcases set_ip_addrs_made ran with ⟨-, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, listed, split, fits, routed, taken, same⟩
  · exact held
  cases answer with
  | false =>
    obtain ⟨-, no, -⟩ | ⟨-, configured⟩ := taken
    · cases no
    rw [same.trans (native_interface_configure_of_run configured).returned]; exact held
  | true =>
    obtain ⟨shown, native⟩ := set_ip_addrs_shown ran listed split routed
    rw [ite_eq_left rfl]
    obtain ⟨⟨clear, holds⟩, -, rfl⟩ | ⟨other, -⟩ := taken
    · cases held.addressing_of_clear clear
      have kept := shown.trans holds
      rw [kept]
      cases same
      exact { held with context, addresses := by rw [kept], routing := fun _ => by rw [kept] }
    · rw [shown]
      exact of_accepted (native other) ready ⟨fits.1, fits.2.1, fits.2.2⟩ shown context

/-- **`set_routes`** changes the routes shown, for the next poll to apply. -/
theorem AppliedHeld.set_routes (held : AppliedHeld before a) {routes : Slice given.GivenRoute} {answer : Bool}
    (ran : iface.InterfaceOf.set_routes lm.mem im.mem before routes = ok (answer, after)) : AppliedHeld after a := by
  have context := held.context.set_routes ran
  rcases StackEffect.iface_set_routes_made ran with ⟨-, -, rfl⟩ | ⟨-, _, _, -, marks, rfl⟩
  · exact held
  exact { held with
    context
    addresses := by
      refine (before.cx.asked_routes _).trans ?_
      rw [held.addresses]
    routing := fun clear => by
      obtain ⟨clear, same⟩ := marks.mp clear
      rw [same]; exact held.routing clear }

#print axioms AppliedHeld.of_same
#print axioms AppliedHeld.routes_due
#print axioms AppliedHeld.set_ip_addrs
#print axioms AppliedHeld.set_routes

end StackGlue.Poll
