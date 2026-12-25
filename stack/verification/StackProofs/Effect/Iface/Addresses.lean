import StackProofs.Effect.Iface.AddressingSame
import Library

/-! # What the interface's own calls do to its context -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- A new interface has no address, and was given none. -/
theorem iface_new_addresses {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    s.cx.addressing = iface.Addressing.NONE ∧ s.cx.given_addrs = fictionet_layer_ip.given.GivenAddrs.NONE ∧
      s.cx.given_routes = fictionet_layer_ip.given.GivenRoutes.NONE := by
  unfold iface.InterfaceOf.new at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨stack, _, ran⟩ := Library.bind_ok_inv ran
  cases stack with
  | none => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | some _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Option.some.inj (Prod.mk.inj (Library.ok_inj ran)).1
    exact ⟨rfl, rfl, rfl⟩

/-- `configure` writes the addressing it was given when the stack accepts it, and only that; when the
stack refuses, the context stays. -/
theorem iface_configure_context {s next : iface.InterfaceOf R MB} {addressing : iface.Addressing} {answer : Bool}
    (ran : iface.InterfaceOf.configure s addressing = ok (answer, next)) :
    ∃ stack, Stack.configure s.stack addressing.v4 addressing.n4 addressing.v6 addressing.n6 addressing.routing =
        ok (answer, stack) ∧ next.cx = if answer then { s.cx with addressing } else s.cx := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨installed, stack⟩, configured, ran⟩ := Library.bind_ok_inv ran
  cases installed <;>
    (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨stack, configured, rfl⟩)

/-- `set_routes` refuses the list and keeps the interface, or holds the routes and the addressing made again from them
and the addresses given. The next poll has an addressing to apply when one waited already or this one is another. -/
theorem iface_set_routes_made {s next : iface.InterfaceOf R MB}
    {routes : Slice fictionet_layer_ip.given.GivenRoute} {answer : Bool}
    (ran : iface.InterfaceOf.set_routes s routes = ok (answer, next)) :
    (answer = false ∧ fictionet_layer_ip.given.GivenRoutes.of routes = ok none ∧ next = s) ∨
      answer = true ∧ ∃ list v4 n4 v6 n6 routing changed,
      fictionet_layer_ip.given.GivenRoutes.of routes = ok (some list) ∧
      fictionet_layer_ip.given.GivenAddrs.split s.cx.given_addrs = ok (v4, n4, v6, n6) ∧
      fictionet_layer_ip.given.GivenRoutes.routing list s.cx.given_addrs = ok routing ∧
      (changed = false ↔ s.changed = false ∧ { v4, n4, v6, n6, routing } = s.cx.addressing) ∧
      next = { s with
        cx := { s.cx with given_routes := list, addressing := { v4, n4, v6, n6, routing } }, changed } := by
  unfold iface.InterfaceOf.set_routes iface.InterfaceOf.set_addressing at ran
  obtain ⟨given, made, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨rfl, made, rfl⟩
  | some list =>
    obtain ⟨⟨v4, n4, v6, n6⟩, split, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, routed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨other, compares, same⟩ := addressing_other { v4, n4, v6, n6, routing } s.cx.addressing
    rw [compares, Std.bind_ok] at ran
    cases other with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr ⟨rfl, list, v4, n4, v6, n6, routing, s.changed, made, split, routed, by simp [same.mp rfl],
        by rw [same.mp rfl]⟩
    | true =>
      simp only [↓reduceIte, Std.bind_ok] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr ⟨rfl, list, v4, n4, v6, n6, routing, true, made, split, routed, by simp [← same], rfl⟩

/-- `draw_port` moves the ports alone. -/
theorem draw_port_moves_ports {cx next : iface.context.Context} {port : U16}
    (ran : iface.context.Context.draw_port cx = ok (port, next)) : next = { cx with ports := next.ports } := by
  unfold iface.context.Context.draw_port at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
  rfl

/-- `poll_at` gives the interface back as it was. -/
theorem poll_at_keeps_iface {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {answer : Option time.Instant}
    (ran : iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (answer, next)) : next = s := by
  unfold iface.InterfaceOf.poll_at at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨wake, _, ran⟩ := Library.bind_ok_inv ran
  cases wake with
  | none => exact (Library.ok_pair_inj ran).2.symm
  | some _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact (Library.ok_pair_inj ran).2.symm

/-- `poll_delay` gives the interface back as it was. -/
theorem poll_delay_keeps_iface {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {answer : Option time.Duration}
    (ran : iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (answer, next)) : next = s := by
  unfold iface.InterfaceOf.poll_delay at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨wake, _⟩, asked, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := poll_at_keeps_iface asked
  cases wake with
  | none => exact (Library.ok_pair_inj ran).2.symm
  | some _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact (Library.ok_pair_inj ran).2.symm

end StackEffect
