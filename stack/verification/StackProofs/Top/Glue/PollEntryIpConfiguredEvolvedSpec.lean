import StackProofs.Top.Glue.PollEntryIpConfiguredSix
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import IpLayer.Top.Rfc.Hosts

/-! Evolved post-commit IP RFC state, event alphabet, static-route first-hop predicate,
and transition relation (`PollEntryIpConfiguredEvolvedSpec`).

Models the live post-`Stack.configure` IP host (`IpEvolvedState`, `IpEvolvedEv`,
`IpEvolvedStep`, `ipEvolvedRfc`) over `RfcFormIpReading.ipReading`:
1. `.normal ev`: standard `Whole.HostStep` at the current effective `(gateway4, addrs4, six)`,
   including silent timed `age` steps (`Whole.Ev.age`) for monotonic clock advances;
2. `.routed ev lookupNow sg4 sg6`: static-route-selected `Whole.Step` honoring live
   `LongestPrefixRoute4`/`LongestPrefixRoute6` at `lookupNow` (reducing to `FirstHop`
   when static routes are empty, and blocking fallback on broadcast static routers);
3. `.commit change`: native `Stack.configure ... = ok (true, out)`, as the `IpCommit` it
   makes. The learned path MTUs, the state of the IPv6 addresses that stay, the live
   reassemblies, and a Redirect that still stands are kept; the owed messages are
   rechecked on the new addresses and routes;
4. `.configuredOut` / `.configuredOutUnsent`: native `Ip.emit` / `Ip.unsent` over both
   legacy IPv4 and static-route-queued owed ICMP frames;
5. `.configuredExpire4`: native `v4.timed_out` expiry of retained IPv4 reassemblies,
   silently freeing stale entries whose destination is no longer local (`local4 = false`)
   and routing active Time Exceeded replies through live static routes (`FirstHopWithStatic`);
6. `.configuredReconfig6`: native `Ip.apply6` with live IPv6 static routes
   (`revalidate_frame6_static`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedHostAndRoutes

/-- Convert a native IPv4 static route entry into the RFC spec's `StaticRoute4`. -/
def toSpecRoute4 (r : routes.Route4) : StaticRoute4 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Convert a native IPv6 static route entry into the RFC spec's `StaticRoute6`. -/
def toSpecRoute6 (r : routes.Route6) : StaticRoute6 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Host family for an IP host whose base parameters come from `c₀` with current
IPv4 default router `gw4`, IPv4 addresses `e4`, multicast groups `g4`/`g6`, and
starting IPv6 state `six₀`. -/
def hostsOfConfig (c₀ : Config) (gw4 : U32) (e4 : List Cidr4)
    (g4 : List U32) (g6 : List U128) (six₀ : Whole.Six) : Whole.Hosts where
  hostAt held router :=
    RfcFormIpReading.ipHostAt gw4 c₀.hop_limit c₀.mtu c₀.reassembly_timeout_ms c₀.loopback
      (e4.map fun e => (e.address, e.«prefix»)) g4 g6 held router
  six₀ := six₀

/-- The reassembly timeout by `c₀.reassembly_timeout_ms`. -/
def evolvedTimeout (c₀ : Config) : Key → Nat
  | .v4 .. => max 1 c₀.reassembly_timeout_ms.val
  | .v6 .. => 60000

theorem hostsOfConfig_timeout (c₀ : Config) (gw4 : U32) (e4 : List Cidr4)
    (g4 : List U32) (g6 : List U128) (six₀ v : Whole.Six) (k : Key) :
    FictionetSpec.Ip.Host.timeout ((hostsOfConfig c₀ gw4 e4 g4 g6 six₀).now v) k =
      evolvedTimeout c₀ k := by
  cases k <;> rfl

theorem hostsOfConfig_now {c₀ c : Config} {gw4 : U32} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {six : Configured6} {v : Whole.Six}
    {room : Nat} (hc : c = { c₀ with gateway4 := gw4, gateway6 := c.gateway6 })
    (hSix : ConfiguredSix six e6 c.gateway6 room v) :
    (hostsOfConfig c₀ gw4 e4 g4 g6 six₀).now v = hostOf c e4 e6 g4 g6 := by
  have hH : HostsOf (hostsOfConfig c₀ gw4 e4 g4 g6 six₀) { c₀ with gateway4 := gw4 } e4 g4 g6 :=
    fun _ _ => rfl
  unfold Whole.Hosts.now
  rw [hH, hSix.held, hSix.defaultRouter, hc]
  unfold hostOf
  rw [← ipHostAt_eq, List.map_map]
  rfl

theorem hostsOf_eq_hostsOfConfig {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} (hH : HostsOf H c₀ e4 g4 g6) (v : Whole.Six) :
    H.now v = (hostsOfConfig c₀ c₀.gateway4 e4 g4 g6 H.six₀).now v := by
  unfold Whole.Hosts.now hostsOfConfig
  exact hH v.held v.defaultRouter

/-- Override only the default router list of `cfg` for a single static-route-selected
step, leaving all addresses, masks, MTU, timeouts, and upper protocols unchanged. -/
def hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128) : HostConfig :=
  { cfg with
    gateways4 := match sg4 with | none => cfg.gateways4 | some gw => [natBytes 4 gw.val]
    gateways6 := match sg6 with | none => cfg.gateways6 | some gw => [natBytes 16 gw.val] }

theorem hostConfigWithStatic_timeout (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (k : Key) :
    FictionetSpec.Ip.Host.timeout (hostConfigWithStatic cfg sg4 sg6) k =
      FictionetSpec.Ip.Host.timeout cfg k := by
  cases k <;> rfl

/-- First-hop selection honoring live IPv4 and IPv6 static routes at time `now`,
with on-link delivery first, cached Redirects second, longest-prefix static route
third (blocking fallback to the default router if a matching static route's router
fails `LinkBroadcastLegal`), and default router last. -/
inductive FirstHopWithStatic (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat) (k : PathKey) : List UInt8 → Prop where
  | onLink (here : direct cfg k.ipv6 k.source k.destination = true) :
      FirstHopWithStatic cfg r4 r6 st now k k.destination
  | cached (e : RouteEntry) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (found : st.route k = some e) (usable : ¬ Replaceable cfg st k.ipv6 e.gateway)
      (legal : LinkBroadcastLegal cfg k e.gateway) :
      FirstHopWithStatic cfg r4 r6 st now k e.gateway
  | static4 (gw : BitVec 32) (v4 : k.ipv6 = false)
      (remote : direct cfg false k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st false e.gateway)
      (matched : LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 k.destination) now (some gw))
      (legal : LinkBroadcastLegal cfg k (natBytes 4 gw.toNat)) :
      FirstHopWithStatic cfg r4 r6 st now k (natBytes 4 gw.toNat)
  | static6 (gw : BitVec 128) (v6 : k.ipv6 = true)
      (remote : direct cfg true k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st true e.gateway)
      (matched : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now (some gw))
      (legal : LinkBroadcastLegal cfg k (natBytes 16 gw.toNat)) :
      FirstHopWithStatic cfg r4 r6 st now k (natBytes 16 gw.toNat)
  | byDefault (g : List UInt8) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st k.ipv6 e.gateway)
      (noStatic : if k.ipv6 then
          LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now none
        else LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 k.destination) now none)
      (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g)
      (legal : LinkBroadcastLegal cfg k g) :
      FirstHopWithStatic cfg r4 r6 st now k g

theorem firstHopWithStatic_nil_iff (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (k : PathKey) (hop : List UInt8) :
    FirstHopWithStatic cfg [] [] st now k hop ↔ FirstHop cfg st k hop := by
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 gw _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched
      rcases matched with ⟨r, hr, _⟩; cases hr
    | static6 gw _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute6] at matched
      rcases matched with ⟨r, hr, _⟩; cases hr
    | byDefault _ remote noEntry _ listed usable legal =>
      exact .byDefault hop remote noEntry listed usable legal
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | byDefault _ remote noEntry listed usable legal =>
      refine .byDefault hop remote noEntry ?_ listed usable legal
      cases k.ipv6 <;>
        simp [LongestPrefixRoute4, LongestPrefixRoute6]

end EvolvedHostAndRoutes

section EvolvedSpec

/-- Live evolving RFC state for a post-commit IP host: current IPv4 default router,
IPv4 addresses, installed IPv4 and IPv6 static route tables, whether it answers for any
address, the multicast groups it has joined, the IPv4 reassembly timeout, and the
`Whole.State`.

A timeout set is for the reassemblies opened after it: one open already ends by the
timeout it was opened under. `kept4` names those, by key and first clock, with their
timeouts. An IPv4 identification is held by the timeout at the time it was used, so
`leastTimeout4`, the smallest set so far, bounds every hold. -/
structure IpEvolvedState where
  anyIp : Bool
  groups4 : List U32
  groups6 : List U128
  timeout4 : U64
  kept4 : List (Key × Nat × U64)
  leastTimeout4 : U64
  gateway4 : U32
  addrs4 : List Cidr4
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  q : Whole.State

/-- The settings `c₀` the host was built with, with `any_ip` and the reassembly timeout as
they are now. -/
abbrev IpEvolvedState.settings (c₀ : Config) (st : IpEvolvedState) : Config :=
  { c₀ with any_ip := st.anyIp, reassembly_timeout_ms := st.timeout4 }

def IpEvolvedState.hosts (c₀ : Config) (st : IpEvolvedState) : Whole.Hosts :=
  hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 st.q.six

def IpEvolvedState.hostConfig (c₀ : Config) (st : IpEvolvedState) : HostConfig :=
  (st.hosts c₀).now st.q.six

theorem IpEvolvedState.timeout_eq (c₀ : Config) (st : IpEvolvedState) (k : Key) :
    FictionetSpec.Ip.Host.timeout (st.hostConfig c₀) k = evolvedTimeout (st.settings c₀) k :=
  hostsOfConfig_timeout (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 st.q.six st.q.six k

/-- Provisional IPv4 route view keeping IPv6 entries and only the active Redirect entry. -/
def routedWrap4PathView (st : HostPaths) (redir : Option (U32 × U32 × U8 × U32)) : HostPaths :=
  { st with routes := st.routes.filter (fun entry =>
      decide (entry.key.ipv6 ≠ false ∨
        redir.map (fun (rs, rd, rt, rg) =>
          (⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩ : RouteEntry)) =
          some entry)) }

/-- Persistent path routes with only the cleared full-key IPv4 Redirect evicted. -/
def routedWrap4EvictedRoutes (st : HostPaths) (rs rd : U32) (rt : U8) : List RouteEntry :=
  st.routes.filter (fun entry =>
    decide (entry.key ≠ ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩))

/-- Provisional IPv6 route view keeping only IPv4 entries. -/
def routedWrap6PathView (st : HostPaths) : HostPaths :=
  { st with routes := st.routes.filter (fun entry => decide (entry.key.ipv6 = false)) }

/-- Events of the evolved post-commit IP RFC (`ipEvolvedRfc`). -/
inductive IpEvolvedEv where
  | normal (ev : Whole.Ev)
  | routed (ev : Whole.Ev) (lookupNow : Nat) (sg4 : Option U32) (sg6 : Option U128)
  | routedWrap4 (ev : Whole.Ev) (lookupNow : Nat) (sg4 : Option U32)
      (redirBefore : Option (U32 × U32 × U8 × U32)) (evictedRedirect : Bool)
  | routedWrap6 (ev : Whole.Ev) (lookupNow : Nat) (sg6 : Option U128)
  | commit (change : IpCommit)
  | configuredOut (now : Nat) (f : StackBoundary.Frame)
  | configuredOutUnsent (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
  | configuredExpire4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  | configuredReconfig6 (ev : Whole.Ev) (e6' : List Cidr6) (gw6' : U128) (now6 : U64)
      (six' : Whole.Six)

/-- Reference `Whole.whole` observations (independent of `Hosts` and `Choices`). -/
private abbrev refWhole (c₀ : Config) :
    Machines.Rfc Whole.Ev Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  Whole.whole (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) ipChoices

def ipEvolvedBelow (c₀ : Config) : IpEvolvedEv → List Whole.Below
  | .normal ev | .routed ev _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _
  | .configuredReconfig6 ev _ _ _ _ => (refWhole c₀).below ev
  | .configuredOutUnsent _ why => [.unsent why]
  | .commit .. | .configuredOut .. | .configuredExpire4 .. => []

def ipEvolvedAbove (c₀ : Config) : IpEvolvedEv → List Whole.FromTransport
  | .normal ev | .routed ev _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ =>
      (refWhole c₀).above ev
  | .commit .. | .configuredOut .. | .configuredOutUnsent ..
  | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedUp (c₀ : Config) : IpEvolvedEv → List Whole.Up
  | .normal ev | .routed ev _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ =>
      (refWhole c₀).up ev
  | .commit .. | .configuredOut .. | .configuredOutUnsent ..
  | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedDown (c₀ : Config) : IpEvolvedEv → List Whole.Down
  | .normal ev | .routed ev _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ =>
      (refWhole c₀).down ev
  | .configuredOut _ f => [.frame f]
  | .configuredOutUnsent f _ => [.request f.nextHop f.bytes.length f.tos]
  | .commit .. | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedTime (c₀ : Config) : IpEvolvedEv → Option Nat
  | .normal ev | .routed ev _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ =>
      (refWhole c₀).time ev
  | .configuredOut now _ | .configuredExpire4 now _ _ => some now
  | .commit .. | .configuredOutUnsent .. | .configuredReconfig6 .. => none

/-- Initial state predicate for `ipEvolvedRfc`: `g4` and `g6` are the groups joined at the
start. -/
def ipEvolvedStart (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (st : IpEvolvedState) : Prop :=
  (st.gateway4 = c₀.gateway4 ∧ st.anyIp = c₀.any_ip ∧ st.groups4 = g4 ∧ st.groups6 = g6 ∧
    st.timeout4 = c₀.reassembly_timeout_ms ∧ st.kept4 = [] ∧
    st.leastTimeout4 = c₀.reassembly_timeout_ms) ∧
  st.addrs4 = e4₀ ∧ st.routes4 = [] ∧ st.routes6 = [] ∧
  Whole.State.Initial st.q ∧ st.q.six = six₀ ∧ ctor st.q

/-- Valid ICMPv4 Time Exceeded reply frames for a retained IPv4 reassembly zero-fragment
under live IPv4 static routes `r4` at time `now`. -/
def Expire4ReplyOk (c₀ : Config) (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) : Prop :=
  owe ≠ [] ∧ ∃ out x,
    Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x ∧
    Whole.Carries4Reply (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram out))) out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
      FirstHopWithStatic cfg r4 r6 paths now (Whole.key4 f.bytes) f.nextHop

/-- Transition relation of `ipEvolvedRfc`, grounded 1-to-1 in native IP operations. -/
def IpEvolvedStep (c₀ : Config) (st : IpEvolvedState) : IpEvolvedEv → IpEvolvedState → Prop
  | .normal ev, st' =>
      ∃ q', Whole.HostStep (st.hosts c₀) ipChoices st.q ev q' ∧ st' = { st with q := q' }
  | .routed ev lookupNow sg4 sg6, st' =>
      ¬ ev.Reconfig ∧
      (lookupNow = st.q.aged ∨ (refWhole c₀).time ev = some lookupNow) ∧
      (∀ gw, sg4 = some gw → ∃ dst4,
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst4 lookupNow (some gw.bv)) ∧
      (∀ gw, sg6 = some gw → ∃ dst6,
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst6 lookupNow (some gw.bv)) ∧
      ∃ q', Whole.Step (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) ipChoices st.q ev q' ∧
        st' = { st with q := q' }
  | .routedWrap4 ev lookupNow sg4 redirBefore evictedRedirect, st' =>
      ∃ now clock req hop dg fr q',
        ev = Whole.Ev.send4 now clock req (.sent hop [dg]) [fr] .sent ∧
        lookupNow = st.q.aged ∧
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination) lookupNow
          (sg4.map UScalar.bv) ∧
        (∀ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) →
          st.q.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
            some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩) ∧
        let cfg := hostConfigWithStatic (st.hostConfig c₀) sg4 none
        ((evictedRedirect = false ∧
          (∃ transient, Whole.Step cfg ipChoices
              { st.q with paths := routedWrap4PathView st.q.paths redirBefore } ev transient ∧
            q' = { transient with paths := { transient.paths with routes := st.q.paths.routes } }) ∧
          st' = { st with q := q' }) ∨
         (evictedRedirect = true ∧
          ∃ rs rd rt rg,
            redirBefore = some (rs, rd, rt, rg) ∧
            st.q.owed = [] ∧
            (∃ transient, Whole.Step cfg ipChoices
                { st.q with paths := routedWrap4PathView st.q.paths (some (rs, rd, rt, rg)) }
                ev transient ∧
              q' = { transient with paths :=
                { transient.paths with routes := routedWrap4EvictedRoutes st.q.paths rs rd rt } }) ∧
            q'.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ = none ∧
            q'.paths.route (sendKey req) = st.q.paths.route (sendKey req) ∧
            st' = { st with q := q' }))
  | .routedWrap6 ev lookupNow sg6, st' =>
      ∃ now req fr q',
        ev = Whole.Ev.send6 now req [fr] .sent ∧
        lookupNow = st.q.aged ∧
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination) lookupNow
          (sg6.map UScalar.bv) ∧
        let cfg := hostConfigWithStatic (st.hostConfig c₀) none sg6
        (∃ transient, Whole.Step cfg ipChoices
            { st.q with paths := routedWrap6PathView st.q.paths } ev transient ∧
          q' = { transient with paths := { transient.paths with routes := st.q.paths.routes } }) ∧
        st' = { st with q := q' }
  | .commit change, st' =>
      change.Fits st.gateway4 st.q ∧
      st' = { st with
              gateway4 := change.gateway4, addrs4 := change.addrs4
              routes4 := change.routes4, routes6 := change.routes6
              q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.routes4⟩ st.q }
  | .configuredOut _ f, st' =>
      let cfg := st.hostConfig c₀
      let is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
      ∃ rest, st.q.owed = f :: rest ∧ f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
        (is6 = true → f.bytes.length ≤ (st.q.cfg6 cfg).mtu6 ∧
          f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) ∧
        st' = { st with q := { st.q with
          owed := rest
          sent6 := if is6 then st.q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] else st.q.sent6 } }
  | .configuredOutUnsent f _, st' =>
      ∃ rest, st.q.owed = f :: rest ∧ f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
        st' = { st with q := { st.q with owed := rest } }
  | .configuredExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.first + evolvedTimeout (st.settings c₀) k ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
            ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
              ¬ ∃ fs, Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | .configuredReconfig6 ev e6' gw6' now6 six', st' =>
      let cfg := st.hostConfig c₀
      six'.held = e6'.map (fun e => (natBytes 16 e.address.val, e.«prefix».val)) ∧
      six'.defaultRouter = routerOf gw6' ∧
      let routes' := st.q.paths.routes.filter (fun e => !e.key.ipv6)
      let owed' := st.q.owed.filterMap (revalidate_frame6_static gw6' e6' st.routes6 now6)
      ((∃ l, ev = .linkMtu l ∧
          st' = { st with q := { st.q with
            linkMtu6 := linkMtuAfter cfg.mtu6 st.q.linkMtu6 l
            six := six', paths := { st.q.paths with routes := routes' }, owed := owed' } }) ∨
       (∃ r, ev = .linkAddress r ∧
          st' = { st with q := { st.q with
            six := six', paths := { st.q.paths with routes := routes' }, owed := owed' } }))

abbrev IpEvolvedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpEvolvedStep c₀) l st

def EvolvedOnTimeLog (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (log : List IpEvolvedEv) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post →
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ pre st →
    ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue (st.hostConfig c₀) t

/-- The evolved IP host RFC over `RfcFormIpReading.ipReading`. -/
def ipEvolvedRfc (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) :
    Machines.Rfc IpEvolvedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := Machines.Rfc.ofSteps
    (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (IpEvolvedStep c₀)
    (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    (ipEvolvedBelow c₀) (ipEvolvedAbove c₀) (ipEvolvedUp c₀) (ipEvolvedDown c₀) (ipEvolvedTime c₀)
  { base with
    Finished := fun log => base.Finished log ∧ EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ log
    controlOnly := fun log b => ∀ st, IpEvolvedRuns c₀ e4₀ g4 g6 six₀ log st →
      Whole.controlOnly (st.hostConfig c₀) [] b }

end EvolvedSpec

#print axioms hostsOfConfig_timeout
#print axioms hostsOfConfig_now
#print axioms hostConfigWithStatic_timeout
#print axioms firstHopWithStatic_nil_iff
#print axioms IpEvolvedState.timeout_eq

end StackGlue.Poll
