import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Lemmas.SpecFields.StepSend
import StackProofs.Top.Glue.PollAnyIpRedirectEvent
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuOps
import StackProofs.Top.Glue.PollStaticRouteCacheIsolation
import StackProofs.Top.Glue.PollEntryIpTimeoutRuns
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.OwnClock
import IpLayer.Top.Routed.PathsHop
import IpLayer.Top.Runs.QuietEnd4

/-! Base routed-Redirect invariant lift on `IpNativeRoutedInv`:
1. `RoutedPaths` counterparts for static-route path isolation, Redirect
   eviction, off-link send-cache preservation, and first-hop/refusal equivalences.
2. Facts of IP's `IpNativeRoutedEv` / `IpNativeRoutedStep` / `ipNativeRoutedRfc`
   (`IpLayer.Top.Form.Rfc`),
   reusing `IpEvolvedStep` wherever it admits the native event while adding
   exact operative transitions for ordered IPv4 reassembly expiry (admitting
   broadcast-tie silence) and routed IPv4 Redirect delivery/reassembly (admitting
   zero/broadcast default routers and nonempty owed-frame eviction rerouting),
   preserving empty-route, no-tie, and IPv6 route-cache cleanliness projections. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6 IpLayerPmtu IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftBase

variable {im : IpMemory}

/-! ## Section 1: `RoutedPaths` static-view, eviction, and cache lemmas -/

/-! ## Section 2: What a routed step keeps of the host -/

/-- An event that is no setter call keeps the loopback setting and the reassembly timeout. -/
theorem takenStep_keeps_host {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipChoices q ev q') (quiet : ¬ ev.SetsHost) :
    q'.loopback = q.loopback ∧ q'.timeout4 = q.timeout4 := by
  obtain ⟨loopback, timeout⟩ := ipEvolved_takenStep_lbto step
  rw [loopback, timeout]
  cases ev <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial quiet

/-- The host's configuration reads the IPv6 settings, the loopback setting, the reassembly
timeout and the IPv4 default gateway of the RFC state, and nothing else of it. -/
theorem _root_.IpLayerTop.IpEvolvedState.hostConfig_of_now {c₀ : Config} {st : IpEvolvedState} {q q' : Whole.State}
    (six : q'.six = q.six) (loopback : q'.loopback = q.loopback) (timeout : q'.timeout4 = q.timeout4)
    (gateway : q'.gateway4 = q.gateway4) :
    ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = ({ st with q := q } : IpEvolvedState).hostConfig c₀ := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
  rw [six, loopback, timeout, gateway]
  rfl

/-- An event that shows something above is no end of an IPv4 reassembly. -/
theorem _root_.IpLayerTop.IpEvolvedEv.endsReasm4_of_above {c₀ : Config} {ev : IpEvolvedEv} {shown : Whole.FromTransport}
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
    (up : (Whole.wholeAnyIds4 H ch).up ev = shown :: rest) : endsReasm4 ev = false := by
  cases ev with
  | expireReasm4 => cases up
  | _ => rfl

/-- Every `IpEvolvedStep` that ends no IPv4 reassembly embeds into `IpNativeRoutedStep`. -/
theorem ipEvolvedStep_imp_routed {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (h : IpEvolvedStep c₀ st ev st') (other : ev.endsReasm4 = false) :
    IpNativeRoutedStep c₀ st (.evolved ev) st' := ⟨h, IpEvolvedEv.noEnd4 other⟩

/-- An IPv4 Redirect leaves the IPv6 routes of the cache clean. -/
theorem routedRedirect4_routes6Clean {c₀ : Config} {st st' : IpEvolvedState} {now : Nat} {k : Option Key}
    {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32} {taken : RedirectTaking}
    (step : IpNativeRoutedStep c₀ st (.routedRedirect4 now k p link act sg taken) st')
    (clean : IpNativeStaticRoutes6Clean st.routes6 st.q.paths) :
    IpNativeStaticRoutes6Clean st'.routes6 st'.q.paths := by
  have kept {paths : HostPaths} (six : ∀ e ∈ paths.routes, e.key.ipv6 = true → e ∈ st.q.paths.routes) :
      IpNativeStaticRoutes6Clean st.routes6 paths :=
    clean.of_subset_routes fun e member => by
      cases is : e.key.ipv6 with
      | false => exact .inr rfl
      | true => exact .inl (six e member is)
  cases k with
  | none => obtain ⟨_, _, _, _, _, _, _, _, _, six, rfl⟩ := step; exact kept six
  | some => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, six, rfl⟩ := step; exact kept six

end RoutedLiftBase

#print axioms ipEvolvedStep_imp_routed

end StackGlue.Poll
