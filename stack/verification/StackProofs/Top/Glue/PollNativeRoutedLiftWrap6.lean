import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4
import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap

/-! Lifted IPv6 `Ip.wrap`, static-route send replay, and IPv4/IPv6 operative
wrap replay helpers on `IpNativeRoutedInv`:
1. `ipNativeEvolvedInv_wrap6_exact_with_redirect` & `ipNativeEvolvedInv_wrap6_exact`:
   exact IPv6 `Ip.wrap` writebacks over `68..65535` and arbitrary `r4`/`r6`,
   preserving active IPv4 Redirect, `Last6Fresh r6`, `IpNativeRoutedInv`, and
   `IpNativeStaticRoutes6Clean`;
2. `staticRouteSendReplay_send6_routed`: IPv6 provisional static-route send
   replay on `ConfiguredPaths`;
3. `ipNativeRoutedInv_wrap4_static_replay_rebuild`: end-to-end IPv4 `wrap4`
   provisional static-route replay + `IpNativeRoutedInv` rebuild. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap6

variable {R MB : Usize}

/-- Replay a single IPv6 frame using the provisional cache on `ConfiguredPaths`. -/
theorem staticRouteSendReplay_send6_routed {c : Config} {r4 : List routes.Route4}
    {cfg : HostConfig} {q : Whole.State}
    {redir : Option (U32 × U32 × U8 × U32)} {now : Nat} {req : Send} {frame : StackBoundary.Frame}
    (valid : ConfiguredPaths c redir q.paths) (family : req.ipv6 = true)
    (sent : Whole.Sends6 cfg req frame)
    (df : Ipv6DontFragmentHonored req [frame] .sent)
    (nd : Ipv6NdNoFragment req [frame])
    (first : FirstHop (q.cfg6 cfg) (staticRoutePathView q.paths redir true)
      (Whole.key6 frame.bytes) frame.nextHop)
    (size : Ipv6PacketSizeAllowed (q.cfg6 cfg) q.paths now (Whole.key6 frame.bytes) frame.bytes.length)
    (linkSize : frame.bytes.length ≤ (q.cfg6 cfg).mtu6)
    (tos : frame.tos = trafficClass6 frame.bytes) :
    let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    StaticRouteSendReplay cfg q redir true (.send6 now req [frame] .sent) after ∧
      ConfiguredPaths c redir after.paths := by
  let view := staticRoutePathView q.paths redir true
  let key := Whole.key6 frame.bytes
  let transientPaths : HostPaths := { view with routes := ⟨key, frame.nextHop⟩ :: view.routes }
  let transient : Whole.State := { q with paths := transientPaths, sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  have cache : CacheAfterSend (q.cfg6 cfg) view key frame.nextHop transientPaths :=
    ⟨rfl, rfl, rfl, fun _ m => (List.mem_cons.mp m).symm, fun _ => by simp [transientPaths, HostPaths.route]⟩
  have replay : Whole.Step cfg ipChoices { q with paths := view } (.send6 now req [frame] .sent) transient :=
    Whole.StepSend6Facts.step (paths := transientPaths) (sent6Frag' := q.sent6Frag)
      ⟨family, by decide, Or.inl ⟨by simp, rfl⟩, df, nd,
       Or.inr (Or.inl ⟨frame, rfl, sent, ⟨first, cache, size, linkSize, tos⟩, rfl⟩), rfl⟩
  exact ⟨⟨transient, replay, by simp [transient, transientPaths, view, staticRoutePathView]⟩, valid⟩

/-- End-to-end IPv4 `wrap4` provisional static-route replay and
`IpNativeRoutedInv` rebuild across both the unchanged-Redirect and
cleared-Redirect branches. -/
theorem ipNativeRoutedInv_wrap4_static_replay_rebuild
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {most4 : U32}
    {sg4 : Option U32} {hop : List UInt8}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hmost4_cap : Host.payload_max4 (ipMem R MB) s.host (core.num.U32.from_be_bytes da) = ok most4)
    (hle_pay : rq.payload.val ≤ most4.val)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val)
    (hfirst : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
      (staticRoutePathView q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
        natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ hop) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none
    ∃ host_new out' dg q',
      let fr : StackBoundary.Frame := ⟨hop, wire out'.val, rq.tos.val⟩
      let ev : Whole.Ev := .send4 host_new.now.val 0
        (sendOf rq (wire (out.val.drop 20))) (.sent hop [dg]) [fr] .sent
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      q' = { q with paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new),
                    sent4 := q.sent4 ++ [(host_new.now.val, dg)] } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' ∧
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
  set cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none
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
      (fun h => by simp [cfg, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf] at h)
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

end RoutedLiftWrap6

#print axioms staticRouteSendReplay_send6_routed
#print axioms ipNativeRoutedInv_wrap4_static_replay_rebuild

end StackGlue.Poll
