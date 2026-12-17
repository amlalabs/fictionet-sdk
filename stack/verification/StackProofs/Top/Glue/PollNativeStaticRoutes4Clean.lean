import StackProofs.Top.Glue.PollEntryIpRedirectRoutes
import StackProofs.Top.Glue.PollEntryIpConfiguredArrival
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRedirectEvict

open Aeneas Aeneas.Std fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- After a configuration the route cache holds the Redirect in force and nothing else.
Non-broadcast installed gateways give the remaining prepare condition. -/
theorem IpNativeStaticRoutes4Clean.of_commit
    {c₀ : Config} {before after : IpEvolvedState} {change : IpCommit} (s : StackDriven.IpState R MB)
    (committed : IpNativeEvolvedStep c₀ before (.commit change) after)
    (redirect : redirOf s.host = change.redirect (before.settings c₀)
      ⟨before.gateway4, before.addrs4, before.routes4⟩)
    (legal : ∀ row ∈ change.routes4, bcastHop4 change.addrs4 row.gateway = false) :
    IpNativeStaticRoutes4Clean after.addrs4 after.routes4 s after.q.paths := by
  obtain ⟨_, rfl⟩ := committed
  refine ⟨fun _ _ member _ => ?_, ?_⟩
  · rw [redirect]
    exact mem_redirectRoutes member
  · intro r₁ member _ _ _ broadcast
    rw [legal r₁ member] at broadcast
    cases broadcast

/-- The native static wrap retains the prepare invariant both when the
Redirect is unchanged and when its full key is removed. -/
theorem IpNativeStaticRoutes4Clean.after_wrap4
    {e4 : List Cidr4} {r4 : List routes.Route4}
    {s s' : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths)
    (transition : redirOf s'.host = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf s'.host = none) :
    IpNativeStaticRoutes4Clean e4 r4 s'
      (persistentPathsAfterWrap4 paths (redirOf s.host) (redirOf s'.host)) := by
  rcases transition with same | ⟨rs, rd, rt, rg, before, after⟩
  · refine clean.of_same_redir_routes same ?_
    rw [same, persistentPathsAfterWrap4_same]
  · apply IpNativeStaticRoutes4Clean.mk _ clean.noBroadcastTie
    intro nonempty row member family
    rw [before, after, persistentPathsAfterWrap4_cleared] at member
    obtain ⟨original, kept⟩ := List.mem_filter.mp member
    obtain ⟨rs', rd', rt', rg', found, key, _⟩ := clean.noStaleDefault nonempty row original family
    rw [before] at found
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using found
    simp [redirectPathKey, key] at kept

/-- Reuse the prepare invariant at configured arrival, with the separate
gateway, Redirect, and monotone-clock conditions from the arrival rule. -/
theorem IpNativeStaticRoutes4Clean.arriveReady
    {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {now : U64}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (gateway : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (redirect : r4 = [] ∨ s.host.redirect4_set = false)
    (clock : s.host.now.val ≤ (callNow now).val) (plain6 : c.any_ip = false ∨ r6 = [])
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpEvolvedArriveReady c e4 r4 r6 s st now where
  noStale4 := by
    by_cases empty : r4 = []
    · exact Or.inl empty
    · exact Or.inr (clean.noStaleDefault empty)
  redirGw4 := gateway
  noRedir4 := redirect
  noBcastTie4 := clean.toRoutes4NoBcastTie
  monoRoutes := Or.inr clock
  plain6 := plain6
  plain4 := plain4

/-- If an off-link IPv4 send persists its RFC cache entry while static
routes are installed, the prepare invariant requires that entry to be the
active Redirect. This also applies when the selected static route is absent. -/
theorem IpNativeStaticRoutes4Clean.cacheAfterSend_redirect
    {cfg : HostConfig} {e4 : List Cidr4} {r4 : List routes.Route4}
    {s : StackDriven.IpState R MB} {before after : HostPaths} {key : PathKey} {hop : List UInt8}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s after)
    (nonempty : r4 ≠ []) (family : key.ipv6 = false)
    (remote : direct cfg key.ipv6 key.source key.destination = false)
    (sent : CacheAfterSend cfg before key hop after) :
    Nonempty (RedirectRoute (redirOf s.host) ⟨key, hop⟩) := by
  have cached := sent.2.2.2.2 remote
  exact redirect_route (clean.noStaleDefault nonempty ⟨key, hop⟩
    (List.mem_of_find?_eq_some cached) family)

#print axioms IpNativeStaticRoutes4Clean.cacheAfterSend_redirect
#print axioms IpNativeStaticRoutes4Clean.of_commit
#print axioms IpNativeStaticRoutes4Clean.after_wrap4
#print axioms IpNativeStaticRoutes4Clean.arriveReady

end StackGlue.Poll
