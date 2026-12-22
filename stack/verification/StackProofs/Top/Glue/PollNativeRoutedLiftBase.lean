import StackProofs.Top.Glue.PollAnyIpRedirectEvent
import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollNativeRoutedArrivalV4Redirect
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuOps
import StackProofs.Top.Glue.PollIpv4StaticCacheObligations
import StackProofs.Top.Glue.PollIpv6StaticCacheObligations
import StackProofs.Top.Glue.PollStaticRouteCacheIsolation
import StackProofs.Top.Glue.PollEntryIpTimeoutRuns
import StackProofs.Top.Glue.PollEntryIpEndOwes4

/-! Base routed-Redirect invariant lift on `IpNativeRoutedInv`:
1. `ConfiguredPaths` counterparts for static-route path isolation, Redirect
   eviction, off-link send-cache preservation, and first-hop/refusal equivalences.
2. Exact operative `IpNativeRoutedEv` / `IpNativeRoutedStep` / `ipNativeRoutedRfc`
   reusing `IpNativeEvolvedStep` wherever it admits the native event while adding
   exact operative transitions for ordered IPv4 reassembly expiry (admitting
   broadcast-tie silence) and routed IPv4 Redirect delivery/reassembly (admitting
   zero/broadcast default routers and nonempty owed-frame eviction rerouting),
   preserving empty-route, no-tie, and IPv6 route-cache cleanliness projections.
3. State-level `IpNativeRoutedAt` / `IpNativeRoutedRel` carrying
   `IpNativeRoutedInv` and `IpNativeStaticRoutes6Clean`, with startup from
   `InterfaceOf.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6 IpLayerPmtu IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftBase

variable {R MB : Usize}

/-! ## Section 1: `ConfiguredPaths` static-view, eviction, and cache lemmas -/

/-- Operational IPv4 positive first-hop bridge on `ConfiguredPaths`: lifts a
selected `ConfiguredHop4 ... (some gw)` to `FirstHop (hostConfigWithStatic ...)`
for arbitrary `r4` and `c.gateway4` (including `0#u32`). -/
theorem routed_firstHop4_of_configuredHop4_some_operative
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst gw : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st) (usable : RedirUnicast e4 redir)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos (some gw))
    (hNoStale : r4 = [] ∨ NoStaleRoute4 redir st) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    ∃ sg : Option U32,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (sg.map UScalar.bv) ∧
      FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) st k (natBytes 4 gw.val) := by
  dsimp only
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  have hsg_nil : r4 = [] → sg = none := fun hr4 => by
    cases sg with
    | none => rfl
    | some s => rw [hr4] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
  exact ⟨sg, hlpm, (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6)
    valid usable hNoStale sg hsg_nil src dst tos (natBytes 4 gw.val)).mpr ⟨gw, hhop.symm, rfl⟩⟩

/-- Provisional IPv4 positive first-hop bridge on `ConfiguredPaths` using
`staticRoutePathView st redir false` (zero stale-route premise). -/
theorem routed_firstHop4_of_configuredHop4_some_provisional
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst gw : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st) (usable : RedirUnicast e4 redir)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos (some gw)) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    ∃ sg : Option U32,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (sg.map UScalar.bv) ∧
      FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)
        (staticRoutePathView st redir false) k (natBytes 4 gw.val) := by
  dsimp only
  have hview : ConfiguredPaths c redir (staticRoutePathView st redir false) :=
    staticRoutePathView_pathsInv false valid
  have hns : NoStaleRoute4 redir (staticRoutePathView st redir false) := by
    intro e hm hv4
    obtain ⟨_, hkeep⟩ := List.mem_filter.mp hm
    rcases of_decide_eq_true hkeep with hne | hact
    · exact absurd hv4 hne
    · cases redir with
      | none => simp [activeRedirect] at hact
      | some x =>
        rcases x with ⟨rs, rd, rt, rg⟩
        simp only [activeRedirect, Option.map_some, Option.some.injEq] at hact
        exact ⟨rs, rd, rt, rg, rfl, by rw [← hact]; exact ⟨rfl, rfl⟩⟩
  exact routed_firstHop4_of_configuredHop4_some_operative hview usable hConf (Or.inr hns)

/-- Operational IPv4 `NoRoute` bridge on `ConfiguredPaths` for arbitrary `r4`
and `c.gateway4` (including `0#u32`). -/
theorem routed_no_firstHop4_of_configuredHop4_none_operative
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st) (usable : RedirUnicast e4 redir)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos none)
    (hNoStale : r4 = [] ∨ NoStaleRoute4 redir st) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    ∃ sg : Option U32,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (sg.map UScalar.bv) ∧
      ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) st k hop := by
  dsimp only
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  have hsg_nil : r4 = [] → sg = none := fun hr4 => by
    cases sg with
    | none => rfl
    | some s => rw [hr4] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
  refine ⟨sg, hlpm, fun ⟨hop, hfh⟩ => ?_⟩
  obtain ⟨gw, hgw, _⟩ := (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6)
    valid usable hNoStale sg hsg_nil src dst tos hop).mp hfh
  rw [← hhop] at hgw; cases hgw

/-- Provisional IPv4 `NoRoute` bridge on `ConfiguredPaths` using
`staticRoutePathView st redir false` (zero stale-route premise). -/
theorem routed_no_firstHop4_of_configuredHop4_none_provisional
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {now : U64} {src dst : U32} {tos : U8}
    (valid : ConfiguredPaths c redir st) (usable : RedirUnicast e4 redir)
    (hConf : ConfiguredHop4 c e4 r4 redir now src dst tos none) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    ∃ sg : Option U32,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (sg.map UScalar.bv) ∧
      ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)
        (staticRoutePathView st redir false) k hop := by
  dsimp only
  have hview : ConfiguredPaths c redir (staticRoutePathView st redir false) :=
    staticRoutePathView_pathsInv false valid
  have hns : NoStaleRoute4 redir (staticRoutePathView st redir false) := by
    intro e hm hv4
    obtain ⟨_, hkeep⟩ := List.mem_filter.mp hm
    rcases of_decide_eq_true hkeep with hne | hact
    · exact absurd hv4 hne
    · cases redir with
      | none => simp [activeRedirect] at hact
      | some x =>
        rcases x with ⟨rs, rd, rt, rg⟩
        simp only [activeRedirect, Option.map_some, Option.some.injEq] at hact
        exact ⟨rs, rd, rt, rg, rfl, by rw [← hact]; exact ⟨rfl, rfl⟩⟩
  exact routed_no_firstHop4_of_configuredHop4_none_operative hview usable hConf (Or.inr hns)

/-! ## Section 2: Operative `IpNativeRoutedEv` / `IpNativeRoutedStep` / `IpNativeRoutedRel` -/

/-- Exact operative event alphabet extending `IpEvolvedEv` only at the two sites
where legacy `IpNativeEvolvedStep` cannot admit the native behavior:
* `.orderedExpire4`: ordered IPv4 reassembly expiry (`OrderedExpire4ReplyOk`),
  admitting broadcast-tie silence when a broadcast row precedes a unicast row. A silent end has a
  reason (`IpEvolvedState.QuietEnd4`), also about a destination the host only takes in;
* `.routedRedirect4`: whole-datagram (`k = none`) or reassembled (`k = some k0`)
  IPv4 Redirect delivery over `hostConfigWithStatic`, admitting zero/broadcast
  default routers and nonempty owed-frame eviction rerouting across distinct static
  routes. `taken` names the addresses it counts though the host only takes them in. -/
inductive IpNativeRoutedEv : Type where
  | evolved (ev : IpEvolvedEv)
  | orderedExpire4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  | routedRedirect4 (now : Nat) (k : Option Key) (p : List UInt8)
      (link : StackBoundary.LinkCast) (act : Icmp4Action) (sg : Option U32) (taken : RedirectTaking := {})

def ipNativeRoutedBelow (c₀ : Config) : IpNativeRoutedEv → List Whole.Below
  | .evolved ev => ipEvolvedBelow c₀ ev
  | .orderedExpire4 .. => []
  | .routedRedirect4 _ none p link _ _ _ => [.input (.ipv4 p link)]
  | .routedRedirect4 _ (some _) _ _ _ _ _ => []

def ipNativeRoutedAbove (c₀ : Config) : IpNativeRoutedEv → List Whole.FromTransport
  | .evolved ev => ipEvolvedAbove c₀ ev
  | .orderedExpire4 .. | .routedRedirect4 .. => []

def ipNativeRoutedUp (c₀ : Config) : IpNativeRoutedEv → List Whole.Up
  | .evolved ev => ipEvolvedUp c₀ ev
  | .orderedExpire4 .. | .routedRedirect4 .. => []

def ipNativeRoutedDown (c₀ : Config) : IpNativeRoutedEv → List Whole.Down
  | .evolved ev => ipEvolvedDown c₀ ev
  | .orderedExpire4 .. | .routedRedirect4 .. => []

def ipNativeRoutedTime (c₀ : Config) : IpNativeRoutedEv → Option Nat
  | .evolved ev => ipEvolvedTime c₀ ev
  | .orderedExpire4 now _ _ => some now
  | .routedRedirect4 now .. => some now

/-- An event that is no setter call keeps the loopback setting and the reassembly timeout. -/
theorem takenStep_keeps_host {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipChoices q ev q') (quiet : ¬ ev.SetsHost) :
    q'.loopback = q.loopback ∧ q'.timeout4 = q.timeout4 := by
  obtain ⟨loopback, timeout⟩ := ipEvolved_takenStep_lbto step
  rw [loopback, timeout]
  cases ev <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial quiet

/-- The host's configuration reads the IPv6 settings, the loopback setting, the reassembly
timeout and the IPv4 default gateway of the RFC state, and nothing else of it. -/
theorem IpEvolvedState.hostConfig_of_now {c₀ : Config} {st : IpEvolvedState} {q q' : Whole.State}
    (six : q'.six = q.six) (loopback : q'.loopback = q.loopback) (timeout : q'.timeout4 = q.timeout4)
    (gateway : q'.gateway4 = q.gateway4) :
    ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = ({ st with q := q } : IpEvolvedState).hostConfig c₀ := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
  rw [six, loopback, timeout, gateway]

/-- The end of an IPv4 reassembly at its deadline. A fragment event that finds the reassembly
past its deadline is none: it reads the deadline itself. -/
def endsReasm4 : Whole.Ev → Bool
  | .expireReasm4 .. => true
  | _ => false

/-- The end of an IPv4 reassembly by the evolved rule, about no address taken in. The routed rule
ends one by `.orderedExpire4` instead. -/
def IpEvolvedEv.byTimeout4 : IpEvolvedEv → Bool
  | .configuredExpire4 .. => true
  | .normal ev | .routed ev .. | .routedWrap4 ev .. | .routedWrap6 ev .. | .configuredReconfig6 ev .. => endsReasm4 ev
  | _ => false

/-- The end of an IPv4 reassembly about an address the host takes in names that address, its
router and an error the host may send. -/
def IpEvolvedEv.EndNamed (c₀ : Config) (st : IpEvolvedState) : IpEvolvedEv → Prop
  | .taken ev lookup address sg4 _ => st.NamesEnd4 c₀ ev lookup address sg4
  | _ => True

/-- The end of an IPv4 reassembly, about an address taken in or not. -/
def IpEvolvedEv.endsReasm4 : IpEvolvedEv → Bool
  | .configuredExpire4 .. => true
  | .normal ev | .routed ev .. | .routedWrap4 ev .. | .routedWrap6 ev .. | .configuredReconfig6 ev ..
  | .taken ev .. => Poll.endsReasm4 ev
  | _ => false

/-- Both conditions of the routed rule hold for an event that ends no IPv4 reassembly. -/
theorem IpEvolvedEv.noEnd4 {c₀ : Config} {st : IpEvolvedState} {ev : IpEvolvedEv} (other : ev.endsReasm4 = false) :
    ev.byTimeout4 = false ∧ ev.EndNamed c₀ st := by
  cases ev with
  | configuredExpire4 => cases other
  | taken ev =>
    refine ⟨rfl, st.namesEnd4_of_other (fun now k owe is => ?_) _ _ _⟩
    subst is; cases other
  | normal | routed | routedWrap4 | routedWrap6 | configuredReconfig6 => exact ⟨other, trivial⟩
  | commit | setting | configuredOut | configuredOutUnsent => exact ⟨rfl, trivial⟩

/-- An event that shows something above is no end of an IPv4 reassembly. -/
theorem IpEvolvedEv.endsReasm4_of_above {c₀ : Config} {ev : IpEvolvedEv} {shown : Whole.FromTransport}
    {rest : List Whole.FromTransport} (above : ipEvolvedAbove c₀ ev = shown :: rest) : ev.endsReasm4 = false := by
  cases ev with
  | configuredExpire4 => cases above
  | normal e | routed e | taken e | routedWrap4 e | routedWrap6 e =>
    cases e with
    | expireReasm4 => cases above
    | _ => rfl
  | configuredReconfig6 => cases above
  | _ => rfl

/-- An event that delivers something is no end of an IPv4 reassembly. -/
theorem endsReasm4_of_up {H : Whole.Hosts} {ch : Whole.Choices} {ev : Whole.Ev} {shown : Whole.Up} {rest : List Whole.Up}
    (up : (Whole.whole H ch).up ev = shown :: rest) : endsReasm4 ev = false := by
  cases ev with
  | expireReasm4 => cases up
  | _ => rfl

/-- Exact operative transition relation for routed native IP states.
Reuses `IpNativeEvolvedStep` verbatim on every `.evolved` event but the evolved rule's end of an
IPv4 reassembly, and an end about an address taken in only as `EndNamed` says. -/
def IpNativeRoutedStep (c₀ : Config)
    (st : IpEvolvedState) : IpNativeRoutedEv → IpEvolvedState → Prop
  | .evolved ev, st' => IpNativeEvolvedStep c₀ st ev st' ∧ ev.byTimeout4 = false ∧ ev.EndNamed c₀ st
  | .orderedExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
            ∃ z, r.zero = some z ∧ st.QuietEnd4 c₀ now z)) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | .routedRedirect4 now none p link act sg taken, st' =>
      let cfg := st.hostConfig c₀
      let cfgAsked := hostConfigTaking (hostConfigWithStatic cfg sg none) taken.asked
      FictionetSpec.Ip.v4Protocol p = 1 ∧
      Accepted4 cfgAsked p link ipChoices.timestampOption ∧ SourceRouteAllowed4 ipChoices p ∧
      RecvIcmp4 cfgAsked p link .none ipChoices.timestampOption ∧
      (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst now (some gw.bv)) ∧
      ∃ paths' owed',
        RedirectAnswer4 c₀ st now p link act sg taken paths' ∧
        RedirectRerouted4 c₀ st now paths' st.q.owed owed' ∧
        (∀ e ∈ paths'.routes, e.key.ipv6 = true → e ∈ st.q.paths.routes) ∧
        st' = { st with q := { st.q with paths := paths', owed := owed' } }
  | .routedRedirect4 now (some k) p link act sg taken, st' =>
      let cfg := st.hostConfig c₀
      let cfgAsked := hostConfigTaking (hostConfigWithStatic cfg sg none) taken.asked
      ∃ r n z body code paths' owed',
        (k, r) ∈ st.q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧ Finished r n z ∧
        FitsReassembly4 cfg st.q.reassembly_data4 z.header.length n ∧
        Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        p = reassembledEcn4 z.header n code ++ body ∧ (link != .unicast) = z.linkGroup ∧
        FictionetSpec.Ip.v4Protocol p = 1 ∧
        Accepted4 cfgAsked p link ipChoices.timestampOption ∧
        RecvIcmp4 cfgAsked p link .none ipChoices.timestampOption ∧
        (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst now (some gw.bv)) ∧
        RedirectAnswer4 c₀ st now p link act sg taken paths' ∧
        RedirectRerouted4 c₀ st now paths' st.q.owed owed' ∧
        (∀ e ∈ paths'.routes, e.key.ipv6 = true → e ∈ st.q.paths.routes) ∧
        st' = { st with q := { st.q with
          paths := paths', owed := owed'
          reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }

abbrev IpNativeRoutedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (l : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpNativeRoutedStep c₀) l st

def RoutedOnTimeLog (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (log : List IpNativeRoutedEv) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post →
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ pre st →
    ipNativeRoutedTime c₀ e = some t → ¬ st.q.Overdue t

/-- Routed native IP RFC over the exact same `Whole` boundary types and
`RfcFormIpReading.ipReading` as `ipNativeEvolvedRfc`. -/
def ipNativeRoutedRfc (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) :
    Machines.Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := Machines.Rfc.ofSteps
    (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (IpNativeRoutedStep c₀)
    (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    (ipNativeRoutedBelow c₀) (ipNativeRoutedAbove c₀) (ipNativeRoutedUp c₀)
    (ipNativeRoutedDown c₀) (ipNativeRoutedTime c₀)
  { base with
    Finished := fun log => base.Finished log ∧ RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ log
    controlOnly := fun log b => ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st →
      st.ControlOnlyAt c₀ (base.latest log) b }

/-- What may be left waiting, at the last time of the log as the rule itself reads it. -/
theorem ipNativeRoutedRfc_controlOnly {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {b : Whole.Below} :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly log b ↔
      ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st →
        st.ControlOnlyAt c₀ ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log) b := by
  have same : ∀ es : List IpNativeRoutedEv, (Machines.Rfc.ofSteps
      (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpNativeRoutedStep c₀)
      (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
      (ipNativeRoutedBelow c₀) (ipNativeRoutedAbove c₀) (ipNativeRoutedUp c₀)
      (ipNativeRoutedDown c₀) (ipNativeRoutedTime c₀)).latest es =
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest es := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih => simp only [Machines.Rfc.latest, ih]; rfl
  rw [← same]
  exact Iff.rfl

#print axioms ipNativeRoutedRfc_controlOnly

/-- Every `IpNativeEvolvedStep` that ends no IPv4 reassembly embeds into `IpNativeRoutedStep`. -/
theorem ipNativeEvolvedStep_imp_routed {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (h : IpNativeEvolvedStep c₀ st ev st') (other : ev.endsReasm4 = false) :
    IpNativeRoutedStep c₀ st (.evolved ev) st' := ⟨h, IpEvolvedEv.noEnd4 other⟩

/-- On the empty-route domain (`st.routes4 = []` and `st.routes6 = []`),
whole-datagram `.routedRedirect4` projects directly to legacy
`IpNativeEvolvedStep (.normal (.icmp4 ...))`. -/
theorem ipNativeRoutedStep_routedRedirect4_whole_to_evolved_of_empty_r4
    {c₀ : Config}
    {st st' : IpEvolvedState} {now : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32}
    (hEmpty4 : st.routes4 = []) (hEmpty6 : st.routes6 = [])
    (hStep : IpNativeRoutedStep c₀ st (.routedRedirect4 now none p link act sg) st') :
    sg = none ∧ IpNativeEvolvedStep c₀ st (.normal (.icmp4 now p link .none act [])) st' := by
  obtain ⟨hp1, hacc, hsr, hrecv, hsg, paths', owed', hans, hrer, _, hst'⟩ := hStep
  have hsg_none : sg = none := by
    cases sg with
    | none => rfl
    | some gw =>
      obtain ⟨_, hlpm⟩ := hsg gw rfl
      rw [hEmpty4, List.map_nil] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
  subst hsg_none
  have hcfg_eq : hostConfigWithStatic (st.hostConfig c₀) none none = st.hostConfig c₀ := by
    simp [hostConfigWithStatic]
  replace hans := hans.held
  rw [hcfg_eq] at hans
  rw [hcfg_eq, hostConfigTaking_none] at hacc hrecv
  have hrer0 : Whole.Rerouted (st.hostConfig c₀) paths' st.q.owed owed' := hrer.no_routes hEmpty4 hEmpty6
  refine ⟨rfl, id, { st.q with paths := paths', owed := owed' }, ?_, by rw [hst']⟩
  rw [Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])]
  exact StepIcmp4Facts.step (paths := paths') (owed' := owed') {
    icmp_protocol := hp1, accepted := ⟨hacc, hsr⟩, recv_icmp := hrecv, answer := hans, rerouted := hrer0
    state_eq := by simp [RfcFormIpReading.ipHostChoices] }

/-- On the empty-route domain (`st.routes4 = []` and `st.routes6 = []`),
reassembled `.routedRedirect4` projects directly to legacy
`IpNativeEvolvedStep (.normal (.completeReasmIcmp4 ...))`. -/
theorem ipNativeRoutedStep_routedRedirect4_reasm_to_evolved_of_empty_r4
    {c₀ : Config}
    {st st' : IpEvolvedState} {now : Nat} {k : Key} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32}
    (hEmpty4 : st.routes4 = []) (hEmpty6 : st.routes6 = [])
    (hStep : IpNativeRoutedStep c₀ st (.routedRedirect4 now (some k) p link act sg) st') :
    sg = none ∧ IpNativeEvolvedStep c₀ st (.normal (.completeReasmIcmp4 now k p link .none act [])) st' := by
  obtain ⟨r, n, z, body, code, paths', owed', hmem, hkv4, hfin, hfits, hreasm, hecn, hfull, hlg,
    hp1, hacc, hrecv, hsg, hans, hrer, _, hst'⟩ := hStep
  have hsg_none : sg = none := by
    cases sg with
    | none => rfl
    | some gw =>
      obtain ⟨_, hlpm⟩ := hsg gw rfl
      rw [hEmpty4, List.map_nil] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
  subst hsg_none
  have hcfg_eq : hostConfigWithStatic (st.hostConfig c₀) none none = st.hostConfig c₀ := by
    simp [hostConfigWithStatic]
  replace hans := hans.held
  rw [hcfg_eq] at hans
  rw [hcfg_eq, hostConfigTaking_none] at hacc hrecv
  have hrer0 : Whole.Rerouted (st.hostConfig c₀) paths' st.q.owed owed' := hrer.no_routes hEmpty4 hEmpty6
  refine ⟨rfl, id, { st.q with
    paths := paths', owed := owed'
    reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
    held := if st.q.held = some k then none else st.q.held }, ?_, by rw [hst']⟩
  rw [Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])]
  exact StepCompleteReasmIcmp4Facts.step {
    r := r, n := n, z := z, body := body, code := code, mem := hmem, key_v4 := hkv4, finished := hfin
    fits := hfits, reassembles := hreasm, ecn := hecn, full_eq := hfull, link_group := hlg
    icmp_protocol := hp1, accepted := hacc, recv_icmp := hrecv, paths := paths', owed' := owed'
    answer := hans, rerouted := hrer0
    state_eq := by simp [RfcFormIpReading.ipHostChoices] }

/-- Every `IpNativeRoutedStep` preserves `IpNativeStaticRoutes6Clean` (assuming
`IpNativeRoutes6CacheCleanStep` on `.evolved` steps). In particular,
`.orderedExpire4` and `.routedRedirect4` unconditionally preserve IPv6 route-cache
cleanliness without any extra step assumption. -/
theorem ipNativeRoutedStep_preserves_routes6Clean
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpNativeRoutedEv}
    (hStep : IpNativeRoutedStep c₀ st ev st')
    (hClean : IpNativeStaticRoutes6Clean st.routes6 st.q.paths)
    (hEvolvedClean : ∀ e, ev = .evolved e → IpNativeRoutes6CacheCleanStep st e st') :
    IpNativeStaticRoutes6Clean st'.routes6 st'.q.paths := by
  cases ev with
  | evolved e => exact ipNativeEvolvedStep_preserves_routes6Clean hClean hStep.1 (hEvolvedClean e rfl)
  | orderedExpire4 now k owe =>
    obtain ⟨_, _, _, _, _, _, hst'⟩ := hStep; rw [hst']; exact hClean
  | routedRedirect4 now k p link act sg taken =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, paths', owed', _, _, hv6, hst'⟩ := hStep
      rw [hst']; exact hClean.of_subset_routes fun e hm =>
        by cases h6 : e.key.ipv6 with | false => exact Or.inr rfl | true => exact Or.inl (hv6 e hm h6)
    | some k0 =>
      obtain ⟨_, _, _, _, _, paths', owed', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv6, hst'⟩ := hStep
      rw [hst']; exact hClean.of_subset_routes fun e hm =>
        by cases h6 : e.key.ipv6 with | false => exact Or.inr rfl | true => exact Or.inl (hv6 e hm h6)

/-- Along any `IpNativeRoutedRuns` whose `.evolved` steps satisfy
`IpNativeRoutes6CacheCleanStep`, `IpNativeStaticRoutes6Clean` holds at the end. -/
theorem ipNativeRoutedRuns_routes6Clean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (hRun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hAll : ∀ pre e st0 st1,
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ pre st0 →
      IpNativeRoutedStep c₀ st0 (.evolved e) st1 →
      (∃ post, l = pre ++ .evolved e :: post) →
      IpNativeRoutes6CacheCleanStep st0 e st1) :
    IpNativeStaticRoutes6Clean st.routes6 st.q.paths := by
  induction hRun with
  | nil hStart =>
    obtain ⟨_, _, _, hr6, _, _, _⟩ := hStart
    rw [hr6]; exact IpNativeStaticRoutes6Clean.of_empty _
  | snoc hPre hStep ih =>
    rename_i es qa qb e
    have hCleanA : IpNativeStaticRoutes6Clean qa.routes6 qa.q.paths :=
      ih fun pre ev st0 st1 hp hs ⟨post, heq⟩ =>
        hAll pre ev st0 st1 hp hs ⟨post ++ [e], by simp [heq, List.append_assoc]⟩
    exact ipNativeRoutedStep_preserves_routes6Clean hStep hCleanA fun ev hev =>
      hAll es ev qa qb hPre (hev ▸ hStep) ⟨[], by rw [hev]⟩

/-- State-level routed relation carrying `IpNativeRoutedInv` and
`IpNativeStaticRoutes6Clean` over `IpNativeRoutedRuns`. -/
structure IpNativeRoutedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l st
  inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

/-- Existential routed native IP relation. -/
def IpNativeRoutedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

/-- Unconditional `InterfaceOf.new` startup into `IpNativeRoutedRel` at the
empty log `[]` and empty history `[]`. -/
theorem ipNativeRoutedRel_start_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧ IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback
      let six₀ := RfcFormIpReading.ipSixOf 0#u128 []
      let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀ with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
      IpNativeRoutedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] := by
  obtain ⟨mtu, loopback, hmtu, hlo, hhi, hroom, hfit, hegr, hrel, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s hNew
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := hrel
  have hs : ipEvolvedStart (initStackIpConfig mtu loopback) [] [] [] (RfcFormIpReading.ipSixOf 0#u128 [])
      (fun q => q = { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) (RfcFormIpReading.ipSixOf 0#u128 []) with
        loopback := (initStackIpConfig mtu loopback).loopback
        timeout4 := (initStackIpConfig mtu loopback).reassembly_timeout_ms.val }) st := by
    have hr := atSt.runs
    generalize hl : ([] : List IpEvolvedEv) = l at hr
    cases hr with
    | nil h0 => exact h0
    | snoc _ _ => exact absurd hl.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  have hsTrue : ipEvolvedStart (initStackIpConfig mtu loopback) [] [] [] (RfcFormIpReading.ipSixOf 0#u128 [])
      (fun _ => True) st :=
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, trivial⟩
  refine ⟨mtu, loopback, hmtu, hlo, hhi, hroom, hfit, hegr, c, e4, e6, r4, r6, st,
    { cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := .nil hs
      inv := atSt.inv
      clean6 := by
        have : r6 = [] := atSt.routes6Eq.symm.trans hs.2.2.2.1
        rw [this]; exact IpNativeStaticRoutes6Clean.of_empty _
      v6_entries := atSt.v6_entries
      kept := ⟨⟨st, .nil hsTrue⟩, rfl, rfl, .nil, .nil⟩
      now_eq := by simpa [Machines.Rfc.latest, ipNativeRoutedRfc, ipNativeEvolvedRfc] using atSt.now_eq
      aged := atSt.aged }⟩

end RoutedLiftBase

#print axioms routed_firstHop4_of_configuredHop4_some_operative
#print axioms routed_firstHop4_of_configuredHop4_some_provisional
#print axioms routed_no_firstHop4_of_configuredHop4_none_operative
#print axioms routed_no_firstHop4_of_configuredHop4_none_provisional
#print axioms ipNativeEvolvedStep_imp_routed
#print axioms ipNativeRoutedStep_routedRedirect4_whole_to_evolved_of_empty_r4
#print axioms ipNativeRoutedStep_routedRedirect4_reasm_to_evolved_of_empty_r4
#print axioms ipNativeRoutedStep_preserves_routes6Clean
#print axioms ipNativeRoutedRuns_routes6Clean
#print axioms ipNativeRoutedRel_start_of_iface_new

end StackGlue.Poll
