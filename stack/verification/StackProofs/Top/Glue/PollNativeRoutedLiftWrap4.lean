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
    {c : Config} {cfg : HostConfig}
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
theorem ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch {times : IpTimes}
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
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] }) :
    let paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    ConfiguredPaths c (redirOf host_new) paths_fin ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new }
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

/-- End-to-end IPv4 `wrap4` provisional static-route replay and
`IpNativeRoutedInv` rebuild across both the unchanged-Redirect and
cleared-Redirect branches. -/
theorem ipNativeRoutedInv_wrap4_static_replay_rebuild {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {most4 : U32}
    {sg4 : Option U32} {hop : List UInt8}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hmost4_cap : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most4)
    (hle_pay : rq.payload.val ≤ most4.val)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val)
    (hfirst : FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq))
      (staticRoutePathView q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
        natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ hop) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq)
    ∃ host_new out' dg q',
      let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
      let ev : Whole.Ev := .send4 host_new.now.val 0
        (sendOf rq (wire (out.val.drop 20))) (.sent hop [dg]) [fr] .sent
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      q' = { q with paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new),
                    sent4 := q.sent4 ++ [(host_new.now.val, dg)] } ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' ∧
      ((redirOf host_new = redirOf s.host ∧ q'.paths = q.paths ∧
          StaticRouteSendReplay cfg q (redirOf s.host) false ev q') ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧ ¬ (rs = src32 ∧ rd = dst32 ∧ rt = rq.tos) ∧
          q'.paths = redirectEvictedPaths q.paths rs rd rt ∧
          q'.paths.route (redirectPathKey rs rd rt) = none ∧
          q'.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ =
            q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ ∧
          StaticRouteSendReplayEvict cfg q rs rd rt rg ev q')) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  set cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (senderOf c e4 e6 r4 r6 s.host.now rq)
  obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := hinv.pmtu4
  obtain ⟨most4', cap', most4Value⟩ := IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView dst32
  have hmost4_eq : most4' = most4 := by simpa using cap'.symm.trans hmost4_cap
  subst hmost4_eq
  set e4slot := IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val dst32 with he4slot
  have hslotFloor : e4slot.mtu ≠ 0#u16 → 68 ≤ e4slot.mtu.val :=
    IpLayerPmtu.pathSlot4_floor entries _ dst32 (fun row hmem hne => (pmtuFloor row hmem hne).1)
  have h68m := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1
  have hmost4_link : most4'.val ≤ c.mtu.val - 20 := by rw [most4Value, hinv.pmax.payload4]; split <;> omega
  have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4'.val + 20 := by
    rw [← IpLayerPmtu.limit_estimates4, pmtuRead, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N,
      IpLayerPmtu.ipv4CacheAt_limit, most4Value, hinv.pmax.payload4]
    by_cases holds : IpLayerPmtu.holds4 e4slot dst32 s.host.now s.host.config.path_mtu_expiry_ms.1
    · have h68 := hslotFloor holds.1; simp only [← he4slot, holds, ↓reduceIte]; omega
    · simp only [← he4slot, holds, ↓reduceIte]; omega
  obtain ⟨host_new, out', dg, hwrap, hlen, hdrop, hnow_new, hnow_eff, _, hbuilt,
      henc, htot, htos, huniq', hredir_n, hmkInv⟩ :=
    ipNativeEvolvedInv_wrap4_core hinv pmtuView hsrc_eq hdst_eq httl_nz hsrc_ok hdst0 hdst_nlb
      (hle_pay.trans hmost4_link) ready now out hout_val
  let req := sendOf rq (wire (out.val.drop 20))
  let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
  let keep4 := IpLayerPmtu.keep4At entries host_new.now.val s.host.config.path_mtu_expiry_ms.1
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  have hlater : s.host.now.val ≤ host_new.now.val := by rw [hnow_new]; exact Nat.le_max_right _ _
  have hheld : (q.pmtu4.keep keep4).floorHeld (addr4 req.destination) =
      IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val dst32 eff s.host.config.path_mtu_expiry_ms.1 := by
    simp only [req, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep4)).floorHeld dst32.bv = _
    unfold keep4
    rw [IpLayerPmtu.estimates4_keep, pmtuRead, ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans hlater),
      hnow_eff, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]; rfl
  have hkey_eq : sendKey req = ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
    simp [req, sendKey, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
  have hlimit : Whole.sendLimit4 cfg q.paths q.pmtu4 req = most4'.val + 20 := by
    have hsend : q.paths.sendLimit (hostOf c e4 e6 g4 g6) (sendKey req) = c.mtu.val := by
      rw [sendLimit_hostOf]; simp [req, sendKey, RfcFormIpReading.ipSendOf, hdst_eq]
    have hdst : addr4 req.destination = dst32.bv := by
      simp only [req, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 req = _
    unfold Whole.sendLimit4; rw [show (hostOf c e4 e6 g4 g6).discover4 = false from rfl, ite_eq_right (by decide), hsend, hdst, cacheLimit]
  have hfit : dg.header.totalLength.toNat ≤ Whole.sendLimit4 cfg q.paths q.pmtu4 req := by rw [hlimit, htot, hlen, hout_val]; omega
  have hhands : HandsLink4 cfg (.sent hop [dg]) [fr] := by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
    exact ⟨rfl, henc, by change (wire out'.val).length ≤ c.mtu.val; rw [wire_length]; change out'.length ≤ c.mtu.val; rw [hlen, hout_val]; omega, htos.symm⟩
  have hbranch : redirOf host_new = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf host_new = none :=
    hredir_n.imp id (fun ⟨rs, rd, rt, rg, hwas, hnow, _, _⟩ => ⟨rs, rd, rt, rg, hwas, hnow⟩)
  obtain ⟨_, hrep_branch⟩ :=
    staticRouteSendReplay_send4_of_redirect_branch_routed (cfg := cfg) (wire := [dg]) hinv.paths hbranch
      (fun i drop occupied => IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied)
      (by rw [hheld]; exact hbuilt)
      (fun h => by simp [cfg, hostConfigTaking, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf] at h)
      (Or.inl ⟨hfit, rfl⟩) (hkey_eq.symm ▸ hfirst) hhands huniq'
  obtain ⟨_, hInv', hreb_branch⟩ := ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch hinv.paths hredir_n hmkInv
  let q' : Whole.State := { q with
    paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    sent4 := q.sent4 ++ [(host_new.now.val, dg)] }
  refine ⟨host_new, out', dg, q', hwrap, hlen, hdrop, hnow_new, rfl, hInv', ?_⟩
  rcases hreb_branch with ⟨hsame, hpf⟩ | ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf, hl_evict, hl_send⟩
  · rcases hrep_branch with ⟨_, _, hrep⟩ | ⟨_, _, _, _, hwas', hnow', _, _⟩
    · exact Or.inl ⟨hsame, hpf, hrep⟩
    · rw [hsame, hwas'] at hnow'; cases hnow'
  · rcases hrep_branch with ⟨hsame, _, _⟩ | ⟨rs', rd', rt', rg', hwas', _, _, hrep⟩
    · rw [hsame, hwas] at hnow; cases hnow
    · have hEq := Option.some.inj (hwas.symm.trans hwas'); simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
      exact Or.inr ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf, hl_evict, hl_send, hrep⟩

end RoutedLiftWrap4

#print axioms persistentPathsAfterWrap4_clean6
#print axioms staticRouteSendReplay_send4_of_redirect_branch_routed
#print axioms ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch
#print axioms ipNativeRoutedInv_wrap4_static_replay_rebuild

end StackGlue.Poll
