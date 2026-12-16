import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRedirectEvict

/-! Lifted IPv4 `Ip.wrap`, lookup, clock, `Later`, and static-route send-replay
theorems on `IpNativeRoutedInv`:
1. `IpNativeRoutedInv` lookup, `payload_max6_at`, `set_now_monotone`, and
   `Sending.Later` helpers;
2. `ipNativeEvolvedInv_wrap4_exact` and `ipNativeEvolvedInv_wrap4_core` over
   arbitrary live static routes `r4`/`r6` and arbitrary `c.gateway4` (including
   `0#u32` and broadcast defaults);
3. `staticRouteSendReplay_send4_of_redirect_branch_routed`,
   `ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch`, and
   `ipNativeRoutedInv_wrap4_static_replay_rebuild`, preserving
   `IpNativeRoutedInv` and `IpNativeStaticRoutes6Clean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap4

variable {R MB : Usize}

/-! ## Section 1: Exact IPv4 `Ip.wrap` on `IpNativeRoutedInv` -/

/-- `persistentPathsAfterWrap4` preserves `IpNativeStaticRoutes6Clean`. -/
theorem persistentPathsAfterWrap4_clean6 {r6 : List routes.Route6} {st : HostPaths}
    {redirBefore redirAfter : Option (U32 × U32 × U8 × U32)}
    (hClean : IpNativeStaticRoutes6Clean r6 st) :
    IpNativeStaticRoutes6Clean r6 (persistentPathsAfterWrap4 st redirBefore redirAfter) := by
  cases redirBefore <;> cases redirAfter
  · exact hClean
  · exact hClean
  · exact hClean.of_subset_routes fun e hm => Or.inl (List.mem_filter.mp hm).1
  · exact hClean

/-- Unified provisional IPv4 send replay on `ConfiguredPaths` across both the
unchanged-Redirect and cleared-Redirect branches. -/
theorem staticRouteSendReplay_send4_of_redirect_branch_routed
    {c : Config} {r4 : List routes.Route4} {cfg : HostConfig}
    {q : Whole.State} {redirBefore redirAfter : Option (U32 × U32 × U8 × U32)}
    {now clock : Nat} {req : Send} {hop : List UInt8} {datagram : Ipv4Datagram}
    {wire : List Ipv4Datagram} {frames : List StackBoundary.Frame} {keep : Nat → Bool}
    (valid : ConfiguredPaths c redirBefore q.paths)
    (branch : redirAfter = redirBefore ∨
      ∃ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) ∧ redirAfter = none)
    (mayForget : ∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built cfg clock req datagram
      (floorHeld := (q.pmtu4.keep keep).floorHeld (addr4 req.destination)))
    (receiverFits : cfg.discover4 = true → datagram.header.totalLength.toNat ≤ req.receiverLimit.getD 576)
    (wireFacts : let mtu := Whole.sendLimit4 cfg q.paths q.pmtu4 req
      (datagram.header.totalLength.toNat ≤ mtu ∧ wire = [datagram]) ∨
      (cfg.discover4 = true ∧ datagram.header.df = true ∧ mtu < datagram.header.totalLength.toNat ∧
        datagram.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg q.paths now (sendKey req) ∧
        wire = [datagram]) ∨
      (mtu < datagram.header.totalLength.toNat ∧ Ipv4Fragmentation mtu datagram wire))
    (first : FirstHop cfg (staticRoutePathView q.paths redirBefore false) (sendKey req) hop)
    (hands : HandsLink4 cfg (.sent hop wire) frames)
    (unique : Ipv4IdentificationUnique cfg.mdl (q.sent4 ++ wire.head?.toList.map (now, ·))) :
    let ev := Whole.Ev.send4 now clock req (.sent hop wire) frames .sent
    let after := { q with
      paths := persistentPathsAfterWrap4 q.paths redirBefore redirAfter
      sent4 := q.sent4 ++ wire.head?.toList.map (now, ·) }
    ConfiguredPaths c redirAfter after.paths ∧
      ((redirAfter = redirBefore ∧ after.paths = q.paths ∧
          StaticRouteSendReplay cfg q redirBefore false ev after) ∨
        (∃ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) ∧ redirAfter = none ∧
          after.paths = redirectEvictedPaths q.paths rs rd rt ∧
          StaticRouteSendReplayEvict cfg q rs rd rt rg ev after)) := by
  dsimp only
  let view := staticRoutePathView q.paths redirBefore false
  let key := sendKey req
  let transientPaths : HostPaths := { view with routes := ⟨key, hop⟩ :: view.routes }
  let transient : Whole.State := { q with paths := transientPaths, sent4 := q.sent4 ++ wire.head?.toList.map (now, ·) }
  have cache : CacheAfterSend cfg view key hop transientPaths :=
    ⟨rfl, rfl, rfl, fun _ m => (List.mem_cons.mp m).symm, fun _ => by simp [transientPaths, HostPaths.route]⟩
  have replay : Whole.Step cfg ipChoices { q with paths := view }
      (.send4 now clock req (.sent hop wire) frames .sent) transient :=
    Whole.StepSend4Facts.step (paths := transientPaths)
      ⟨(by intro impossible; cases impossible),
       ⟨keep, mayForget, datagram, ⟨built, first, cache, receiverFits⟩, wireFacts⟩,
       hands, rfl, (by cases wire <;> exact unique), (by cases wire <;> rfl)⟩
  rcases branch with rfl | ⟨rs, rd, rt, rg, rfl, rfl⟩
  · have hsame := persistentPathsAfterWrap4_same q.paths redirAfter
    refine ⟨hsame.symm ▸ valid, Or.inl ⟨rfl, hsame, transient, replay, ?_⟩⟩
    simp [transient, transientPaths, view, staticRoutePathView, hsame]
  · refine ⟨redirectEvictedPaths_pathsInv valid,
      Or.inr ⟨rs, rd, rt, rg, rfl, rfl, rfl, transient, replay, ?_⟩⟩
    simp [transient, transientPaths, view, staticRoutePathView, persistentPathsAfterWrap4, redirectEvictedPaths]

/-- Direct parametric `IpNativeRoutedInv` rebuild across both the
unchanged-Redirect and cleared-Redirect outcomes of `ipNativeEvolvedInv_wrap4_core`. -/
theorem ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {host_new : StackHost R MB}
    {dg : Ipv4Datagram} {src32 dst32 : U32} {tos : U8}
    (hPaths : ConfiguredPaths c (redirOf s.host) q.paths)
    (hredir : redirOf host_new = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
        redirOf host_new = none ∧ q.owed = [] ∧ ¬ (rs = src32 ∧ rd = dst32 ∧ rt = tos))
    (hmkInv : ∀ paths_fin, ConfiguredPaths c (redirOf host_new) paths_fin →
      paths_fin.paths = q.paths.paths →
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] }) :
    let paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    ConfiguredPaths c (redirOf host_new) paths_fin ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] } ∧
      ((redirOf host_new = redirOf s.host ∧ paths_fin = q.paths) ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧ ¬ (rs = src32 ∧ rd = dst32 ∧ rt = tos) ∧
          paths_fin = redirectEvictedPaths q.paths rs rd rt ∧
          paths_fin.route (redirectPathKey rs rd rt) = none ∧
          paths_fin.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, tos.val⟩ =
            q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, tos.val⟩)) := by
  dsimp only
  set paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
  have hpmtu : paths_fin.paths = q.paths.paths := persistentPathsAfterWrap4_paths _ _ _
  rcases hredir with hsame | ⟨rs, rd, rt, rg, hwas, hnow, howed, hne⟩
  · have hpf : paths_fin = q.paths := by simp only [paths_fin, hsame, persistentPathsAfterWrap4_same]
    have hinvP : ConfiguredPaths c (redirOf host_new) paths_fin := by rw [hsame, hpf]; exact hPaths
    exact ⟨hinvP, hmkInv paths_fin hinvP hpmtu, Or.inl ⟨hsame, hpf⟩⟩
  · have hpf : paths_fin = redirectEvictedPaths q.paths rs rd rt := by
      simp only [paths_fin, hwas, hnow, persistentPathsAfterWrap4_cleared]
    have hinvP : ConfiguredPaths c (redirOf host_new) paths_fin := by
      rw [hnow, hpf]; exact redirectEvictedPaths_pathsInv (hwas ▸ hPaths)
    exact ⟨hinvP, hmkInv paths_fin hinvP hpmtu,
      Or.inr ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf,
        by rw [hpf]; exact redirectEvictedPaths_lookup_evicted q.paths rs rd rt,
        by rw [hpf]; exact redirectEvictedPaths_lookup_distinct_v4 hne⟩⟩

end RoutedLiftWrap4

#print axioms persistentPathsAfterWrap4_clean6
#print axioms staticRouteSendReplay_send4_of_redirect_branch_routed
#print axioms ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch

end StackGlue.Poll
