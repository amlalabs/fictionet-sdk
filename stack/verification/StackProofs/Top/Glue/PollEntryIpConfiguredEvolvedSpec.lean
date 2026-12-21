import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import StackProofs.Top.Glue.PollEntryIpReconfigView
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
   `.taken ev lookup address sg4 sg6`: the same, for a step with an address the host only
   takes in under `any_ip` (`PollEntryIpTaken`);
3. `.commit change`: native `Stack.configure ... = ok (true, out)`, as the `IpCommit` it
   makes. The learned path MTUs, the state of the IPv6 addresses that stay, the live
   reassemblies, and a Redirect that still stands are kept; the owed messages are
   rechecked on the new addresses and routes. `.setting ev`: a call that changes `any_ip`,
   the joined groups or the IPv4 reassembly timeout (`IpSettingStep`);
4. `.configuredOut` / `.configuredOutUnsent`: native `Ip.emit` / `Ip.unsent` over both
   legacy IPv4 and static-route-queued owed ICMP frames;
5. `.configuredExpire4`: native `v4.timed_out` expiry of retained IPv4 reassemblies at their
   own deadlines,
   silently freeing stale entries whose destination is no longer local (`local4 = false`)
   and routing active Time Exceeded replies through live static routes (`FirstHopWithStatic`);
6. `.configuredReconfig6`: native `Ip.apply6` with live IPv6 static routes
   (`IpEvolvedState.reconfigView`, with `any_ip` on or off). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedHostAndRoutes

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
  | taken (ev : Whole.Ev) (lookup : U64) (address : TakenAddress) (sg4 : Option U32)
      (sg6 : Option U128)
  | routedWrap4 (ev : Whole.Ev) (lookupNow : Nat) (address : TakenAddress) (sg4 : Option U32)
      (redirBefore : Option (U32 × U32 × U8 × U32)) (evictedRedirect : Bool)
  | routedWrap6 (ev : Whole.Ev) (lookupNow : Nat) (address : TakenAddress) (sg6 : Option U128)
  | commit (change : IpCommit)
  | setting (ev : IpSettingEv)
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
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ _ | .routedWrap6 ev _ _ _
  | .configuredReconfig6 ev _ _ _ _ => (refWhole c₀).below ev
  | .configuredOutUnsent _ why => [.unsent why]
  | .commit .. | .setting .. | .configuredOut .. | .configuredExpire4 .. => []

def ipEvolvedAbove (c₀ : Config) : IpEvolvedEv → List Whole.FromTransport
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).above ev
  | .setting (.timeout ms ok) => (refWhole c₀).above (.setReassemblyTimeout ms.val ok)
  | .commit .. | .setting (.anyIp ..) | .setting (.group ..) | .configuredOut .. | .configuredOutUnsent ..
  | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedUp (c₀ : Config) : IpEvolvedEv → List Whole.Up
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).up ev
  | .setting (.timeout ms ok) => (refWhole c₀).up (.setReassemblyTimeout ms.val ok)
  | .commit .. | .setting (.anyIp ..) | .setting (.group ..) | .configuredOut .. | .configuredOutUnsent ..
  | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedDown (c₀ : Config) : IpEvolvedEv → List Whole.Down
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).down ev
  | .configuredOut _ f => [.frame f]
  | .configuredOutUnsent f _ => [.request f.nextHop f.bytes.length f.tos]
  | .commit .. | .setting .. | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedTime (c₀ : Config) : IpEvolvedEv → Option Nat
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).time ev
  | .configuredOut now _ | .configuredExpire4 now _ _ => some now
  | .commit .. | .setting .. | .configuredOutUnsent .. | .configuredReconfig6 .. => none

/-- Initial state predicate for `ipEvolvedRfc`: `g4` and `g6` are the groups joined at the
start; the RFC state starts as IP's host of `c₀` does (`Whole.Hosts.Start`: the IPv6 table
`six₀`, `c₀`'s loopback setting and reassembly timeout). -/
def ipEvolvedStart (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (st : IpEvolvedState) : Prop :=
  (st.gateway4 = c₀.gateway4 ∧ st.anyIp = c₀.any_ip ∧ st.groups4 = g4 ∧ st.groups6 = g6 ∧
    st.timeout4 = c₀.reassembly_timeout_ms) ∧
  st.addrs4 = e4₀ ∧ st.routes4 = [] ∧ st.routes6 = [] ∧
  Whole.State.Initial st.q ∧ (hostsOfConfig c₀ c₀.gateway4 e4₀ g4 g6 six₀).Start st.q ∧ ctor st.q

/-- Valid ICMPv4 Time Exceeded reply frames for a retained IPv4 reassembly zero-fragment
under live IPv4 static routes `r4` at time `now`. -/
def Expire4ReplyOk (c₀ : Config) (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) : Prop :=
  owe ≠ [] ∧ ¬ Whole.zeroNoErrorAbout4 z ∧ ∃ out x,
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
      ¬ ev.SetsHost ∧ ∃ q', Whole.HostStep (st.hosts c₀) ipChoices st.q ev q' ∧ st' = { st with q := q' }
  | .routed ev lookupNow sg4 sg6, st' =>
      ¬ ev.SetsHost ∧ ¬ ev.Reconfig ∧
      (lookupNow = st.q.aged ∨ (refWhole c₀).time ev = some lookupNow) ∧
      (∀ gw, sg4 = some gw → ∃ dst4,
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst4 lookupNow (some gw.bv)) ∧
      (∀ gw, sg6 = some gw → ∃ dst6,
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst6 lookupNow (some gw.bv)) ∧
      ∃ q', Whole.Step (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) ipChoices st.q ev q' ∧
        st' = { st with q := q' }
  | .taken ev lookup address sg4 sg6, st' =>
      ¬ ev.SetsHost ∧ ¬ ev.Reconfig ∧
      (lookup.val = st.q.aged ∨ (refWhole c₀).time ev = some lookup.val) ∧
      st.Taking c₀ lookup address (arrivingDatagram ev) ∧
      (∀ gw, sg4 = some gw → ∃ dst4,
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst4 lookup.val (some gw.bv)) ∧
      (∀ gw, sg6 = some gw → ∃ dst6,
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst6 lookup.val (some gw.bv)) ∧
      ∃ q', TakenStep (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address)
          (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) ipChoices st.q ev q' ∧
        st' = { st with q := q' }
  | .routedWrap4 ev lookupNow address sg4 redirBefore evictedRedirect, st' =>
      ∃ now clock req hop dg fr q',
        ev = Whole.Ev.send4 now clock req (.sent hop [dg]) [fr] .sent ∧
        lookupNow = st.q.aged ∧
        (∃ at_ : U64, at_.val = lookupNow ∧ st.Taking c₀ at_ address none) ∧
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination) lookupNow
          (sg4.map UScalar.bv) ∧
        (∀ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) →
          st.q.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
            some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩) ∧
        let cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 none) address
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
  | .routedWrap6 ev lookupNow address sg6, st' =>
      ∃ now req fr q',
        ev = Whole.Ev.send6 now req [fr] .sent ∧
        lookupNow = st.q.aged ∧
        (∃ at_ : U64, at_.val = lookupNow ∧ st.Taking c₀ at_ address none) ∧
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination) lookupNow
          (sg6.map UScalar.bv) ∧
        let cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none sg6) address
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
  | .setting ev, st' => IpSettingStep c₀ st ev st'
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
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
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
      let owed' := st.q.owed.filterMap ((st.reconfigView c₀ e6' gw6').recheck .V6 now6)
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
    ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t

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

#print axioms firstHopWithStatic_nil_iff

end StackGlue.Poll
