import StackProofs.Top.Glue.PollEntryIpConfiguredFields

/-! The state of the IP host's RFC model after a configuration, and the clauses its
invariants keep there: the learned path MTUs stay, a Redirect stays while it stands, and
IP holds the IPv6 addresses reported unique, as many as it has places for. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The route entry of the Redirect in force, and no other: a configuration forgets the
paths cached by the old default router. -/
def redirectRoutes (redirect : Option (U32 × U32 × U8 × U32)) : List RouteEntry :=
  (redirect.map fun (source, destination, tos, gateway) =>
    (⟨⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩,
      natBytes 4 gateway.val⟩ : RouteEntry)).toList

/-- The paths of a host that may have been configured with a Redirect in force. It is
`PathsInv` without the default router a Redirect had there: after a configuration the path
may go by a static route instead, with no default router at all. -/
structure ConfiguredPaths (c : Config) (redirect : Option (U32 × U32 × U8 × U32))
    (paths : HostPaths) : Prop where
  failed : paths.failed = []
  learned : IpLayerPmtu.PmtuShape c.mtu.val paths.paths
  entries6 : ∀ e ∈ paths.routes, e.key.ipv6 = true →
    c.gateway6 ≠ 0#u128 ∧ e.gateway = natBytes 16 c.gateway6.val
  entries4 : ∀ e ∈ paths.routes, e.key.ipv6 = false →
    (∃ rs rd rt rg, redirect = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧ e.gateway = natBytes 4 rg.val) ∨
    (c.gateway4 ≠ 0#u32 ∧ e.gateway = natBytes 4 c.gateway4.val)
  inForce : ∀ rs rd rt rg, redirect = some (rs, rd, rt, rg) →
    paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩

theorem ConfiguredPaths.of_pathsInv {c : Config} {redirect : Option (U32 × U32 × U8 × U32)}
    {paths : HostPaths} (h : PathsInv c redirect paths) : ConfiguredPaths c redirect paths :=
  ⟨h.1, h.2.1, fun e he => (h.2.2.1 e he).1, fun e he => (h.2.2.1 e he).2,
    fun rs rd rt rg hr => (h.2.2.2 rs rd rt rg hr).2⟩

/-- A configuration keeps the clause: only the Redirect's own entry is left. -/
theorem ConfiguredPaths.configured {c c' : Config} {before after : Option (U32 × U32 × U8 × U32)}
    {paths : HostPaths} (h : ConfiguredPaths c before paths) (mtu : c'.mtu = c.mtu) :
    ConfiguredPaths c' after { paths with routes := redirectRoutes after } where
  failed := h.failed
  learned := by rw [mtu]; exact h.learned
  entries6 := fun e he v6 => by
    cases after with
    | none => simp [redirectRoutes] at he
    | some r => simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton] at he
                subst he; cases v6
  entries4 := fun e he _ => by
    cases after with
    | none => simp [redirectRoutes] at he
    | some r =>
      simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton] at he
      subst he
      exact .inl ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, rfl, rfl, rfl⟩
  inForce := fun rs rd rt rg hr => by subst hr; simp [redirectRoutes, HostPaths.route]

/-- The RFC state's IPv6 addresses are those of the native table, and IP holds the ones
reported unique, as many as it has places for. -/
structure ConfiguredSix (six : Configured6) (e6 : List Cidr6) (gateway6 : U128) (room : Nat)
    (v : Whole.Six) : Prop where
  configured : v.configured = configuredOf six
  held : v.held = e6.map cidr6Of
  held_assigned : v.held = v.assigned.take room
  gateway : v.gateway = routerOf six.gateway
  router : v.router = routerOf six.router
  default : gateway6 = if six.gateway = 0#u128 then six.router else six.gateway

/-- The RFC state after a configuration: the learned path MTUs and all else as before, the
Redirect in force or gone, the new IPv6 table, and the messages `owed`. -/
def configuredState {R MB : Usize} (q : Whole.State) (ip : StackDriven.IpState R MB)
    (owed : List StackBoundary.Frame) : Whole.State :=
  { q with
    paths := { q.paths with routes := redirectRoutes (redirOf ip.host) }
    owed := owed
    six := ⟨configuredOf ip.host.six, (liveAddrs6 ip).map cidr6Of, routerOf ip.host.six.gateway,
      routerOf ip.host.six.router⟩
    gateway4 := RfcFormIpReading.ipGateway4 (liveGateway4 ip) }

#print axioms ConfiguredPaths.of_pathsInv
#print axioms ConfiguredPaths.configured

end StackGlue.Poll
