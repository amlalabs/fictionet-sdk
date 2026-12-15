import StackProofs.Top.Glue.PollEntryIpConfiguredArrival
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRedirectEvict

open Aeneas Aeneas.Std fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A configuration commit starts with an empty persistent route cache.
Non-broadcast installed gateways give the remaining prepare condition. -/
theorem IpNativeStaticRoutes4Clean.of_commit
    {c₀ : Config} {g4 : List U32} {g6 : List U128} {before after : IpEvolvedState}
    {gw4 : U32} {gw6 : U128} {e4 : List Cidr4} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {six : Whole.Six} (s : StackDriven.IpState R MB)
    (committed : IpNativeEvolvedStep c₀ g4 g6 before (.commit gw4 gw6 e4 r4 r6 six) after)
    (legal : ∀ row ∈ r4, bcastHop4 e4 row.gateway = false) :
    IpNativeStaticRoutes4Clean after.addrs4 after.routes4 s after.q.paths := by
  obtain ⟨_, _, rfl⟩ := committed
  refine ⟨?_, ?_⟩
  · intro _ row member
    exact (List.not_mem_nil member).elim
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

/-- The prepare invariant implies agreement on broadcast classification
for longest-prefix matches to the same destination at the same clock. -/
theorem IpNativeStaticRoutes4Clean.toRoutes4NoBcastTie
    {e4 : List Cidr4} {r4 : List routes.Route4}
    {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths) : Routes4NoBcastTie e4 r4 := by
  intro dst now gw₁ gw₂ first second
  obtain ⟨route₁, member₁, matches₁, gateway₁, longest₁⟩ := first
  obtain ⟨route₂, member₂, matches₂, gateway₂, longest₂⟩ := second
  obtain ⟨row₁, rowMember₁, rfl⟩ := List.mem_map.mp member₁
  obtain ⟨row₂, rowMember₂, rfl⟩ := List.mem_map.mp member₂
  have sameLength : row₁.prefix_len = row₂.prefix_len := by
    apply UScalar.eq_of_val_eq
    exact Nat.le_antisymm (longest₂ _ (List.mem_map_of_mem rowMember₁) matches₁)
      (longest₁ _ (List.mem_map_of_mem rowMember₂) matches₂)
  have convert₁ : UScalar.ofNat gw₁.toNat (by have := gw₁.isLt; change gw₁.toNat ≤ 4294967295; omega) =
      row₁.gateway := by
    apply UScalar.eq_of_val_eq
    exact (congrArg BitVec.toNat gateway₁).symm
  have convert₂ : UScalar.ofNat gw₂.toNat (by have := gw₂.isLt; change gw₂.toNat ≤ 4294967295; omega) =
      row₂.gateway := by
    apply UScalar.eq_of_val_eq
    exact (congrArg BitVec.toNat gateway₂).symm
  rw [convert₁, convert₂, Bool.eq_iff_iff]
  exact ⟨clean.noBroadcastTie row₁ rowMember₁ row₂ rowMember₂ sameLength,
    clean.noBroadcastTie row₂ rowMember₂ row₁ rowMember₁ sameLength.symm⟩

/-- Reuse the prepare invariant at configured arrival, with the separate
gateway, Redirect, and monotone-clock conditions from the arrival rule. -/
theorem IpNativeStaticRoutes4Clean.arriveReady
    {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {now : U64}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (gateway : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (redirect : r4 = [] ∨ s.host.redirect4_set = false)
    (clock : s.host.now.val ≤ (callNow now).val) :
    IpEvolvedArriveReady c e4 r4 r6 s st now where
  noStale4 := by
    by_cases empty : r4 = []
    · exact Or.inl empty
    · exact Or.inr (clean.noStaleDefault empty)
  redirGw4 := gateway
  noRedir4 := redirect
  noBcastTie4 := clean.toRoutes4NoBcastTie
  monoRoutes := Or.inr clock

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
#print axioms IpNativeStaticRoutes4Clean.toRoutes4NoBcastTie
#print axioms IpNativeStaticRoutes4Clean.arriveReady

end StackGlue.Poll
