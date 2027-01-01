import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRuns
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Lemmas.Age
import IpLayer.Top.Runs.Finish
import IpLayer.Top.SameWay

/-! The next hops IP remembers under static routes (`IpConfiguredRouteCache`): none once cleared, and still right later. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedInvariant

variable {im : IpMemory}

/-- Live route-cache invariant for configured IP states with arbitrary static routes:
- when `r4 ≠ []`, IPv4 single-entry cache `last4` is empty (`cache_hop4` never caches
  with nonempty IPv4 routes);
- whenever `last6 = (src, dst, some nh)`, `src` is a live IPv6 address and there is a
  fill clock `t₀ ≤ s.host.now` at which `nh` matches
  `hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst` and (when `r6 ≠ []`)
  `t₀ < last6_until` bounds every route unexpired at `t₀`. Using an existential fill
  clock lets clock-advancing calls (`Host.tick` in `path_too_big`, `emit`, IPv4 `wrap`)
  preserve `IpConfiguredRouteCache` unconditionally without clearing `last6`. -/
structure IpConfiguredRouteCache
    (c : Config) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState im) : Prop where
  last4_empty : r4 ≠ [] → s.host.last4.2 = none
  last6_valid : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.held.any (fun e => decide (e.address = src)) = true ∧
    ∃ t₀ : U64, t₀.val ≤ s.host.now.val ∧
      hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst = some nh ∧
      (r6 ≠ [] → t₀.val < s.host.last6_until.val ∧
        ∀ r ∈ r6, t₀.val < r.expires_at.val → s.host.last6_until.val ≤ r.expires_at.val)

/-- Freshness of `last6` at the current host clock when `r6 ≠ []` (established by
`Host.set_now`, `Ip.prepare`, IPv6 `Ip.wrap`, and `Stack.configure`). -/
def Last6Fresh (r6 : List routes.Route6) (s : StackDriven.IpState im) : Prop :=
  r6 ≠ [] → s.host.last6.2.2 ≠ none → s.host.now.val < s.host.last6_until.val

theorem IpConfiguredRouteCache.of_cleared
    {c : Config} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im}
    (h4 : s.host.last4 = (0#u32, none)) (h6 : s.host.last6 = (0#u128, 0#u128, none)) :
    IpConfiguredRouteCache c e6 r4 r6 s where
  last4_empty _ := by rw [h4]
  last6_valid _ _ _ heq := by rw [h6] at heq; cases heq

theorem IpConfiguredRouteCache.advance_now
    {c : Config} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im}
    (h : IpConfiguredRouteCache c e6 r4 r6 s) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) :
    IpConfiguredRouteCache c e6 r4 r6 { s with host := { s.host with now := now' } } where
  last4_empty := h.last4_empty
  last6_valid src dst nh h6 := by
    obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := h.last6_valid src dst nh h6
    exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, hlim⟩

end EvolvedInvariant

#print axioms IpConfiguredRouteCache.of_cleared
#print axioms IpConfiguredRouteCache.advance_now

end StackGlue.Poll
