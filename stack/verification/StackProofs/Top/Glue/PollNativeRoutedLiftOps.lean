import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativePreparedUnsent
import StackProofs.Top.Glue.PollEntryIpConfiguredPathCalls
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase

/-! Lifted non-header / non-arrival operations on `IpNativeRoutedInv` &
`IpNativeRoutedRel`:
* `Stack.configure` post-commit rebuild (`ipNativeRoutedInv_post_commit_rebuild`),
* `Ip.set_acquiring4`, `Ip.max_sizes4`, `Ip.wake`,
* IPv4 & IPv6 `Ip.path_too_big` preserving active Redirect, static routes,
  `q.paths.routes`, and `IpNativeStaticRoutes6Clean`,
* Prepared-frame `emit` & `unsent` on `IpNativeRoutedInv` / `IpNativeRoutedStep`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerPmtu IpLayerPathReport
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftOps

variable {R MB : Usize}

/-- Helper projecting `IpNativeRoutedInv` to `IpNativeEvolvedInv` by clearing the
Redirect slot and route cache when an operation is Redirect-blind. -/
theorem IpNativeRoutedInv.toEvolvedCleared {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
      { q with paths := { q.paths with routes := [] } } where
  memLaws := hinv.memLaws; cfgEq := hinv.cfgEq; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl
  addr4 := hinv.addr4; addr6 := hinv.addr6; groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take
  groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := fun _ _ h => by simp at h
  last4Redir := fun _ => rfl; redirGateway := fun h => by simp at h
  routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩; reasm := hinv.reasm; owed := hinv.owed
  icmpCountHalf := hinv.icmpCountHalf; icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax
  owedWire := hinv.owedWire; limit := hinv.limit; limit4 := hinv.limit4; limitLeNow := hinv.limitLeNow
  nowBelowMax := hinv.nowBelowMax
  paths := ⟨hinv.paths.1, hinv.paths.2.1, (fun _ h => nomatch h), (fun _ _ _ _ h => by simp [redirOf] at h)⟩
  ident4Valid := hinv.ident4Valid; ident4Clock := hinv.ident4Clock; ident4Deadline := hinv.ident4Deadline
  sent4Ids := hinv.sent4Ids; heldNone := hinv.heldNone; anyIpOff := hinv.anyIpOff
  routes4Len := hinv.routes4Len; routes4Take := hinv.routes4Take; routes6Len := hinv.routes6Len
  routes6Take := hinv.routes6Take; expiry6Min := hinv.expiry6Min; expiry4Min := hinv.expiry4Min
  agedLe := hinv.agedLe; slotsFrozen := hinv.slotsFrozen; ringFrozen := hinv.ringFrozen
  dataRoom := hinv.dataRoom; reassemblyData4 := hinv.reassemblyData4; sound := hinv.sound
  v4Live := hinv.v4Live; pmtu := hinv.pmtu; pmtu4 := hinv.pmtu4; acquiring4 := hinv.acquiring4
  sixLen := hinv.sixLen; six := hinv.six; sixValid := hinv.sixValid; holdNone := hinv.holdNone

/-- Post-commit `IpNativeRoutedInv` rebuild across `Stack.configure`, resetting
`redirect4_set = false` and `q'.paths.routes = []` and preserving `IpNativeStaticRoutes6Clean`. -/
theorem ipNativeRoutedInv_post_commit_rebuild
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hPrev : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (post : IpNativePostCommit before addrs6 addrs6_len routing out)
    (hOwedOut : Owes (ipMem R MB) out.ip.host.icmp
      (q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) []))) :
    let c' : Config := { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let q' : Whole.State :=
      { q with
        paths := { q.paths with routes := [] }
        owed := q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway, routerOf out.ip.host.six.router⟩ }
    IpNativeRoutedInv c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip) g4 g6 out.ip q' ∧
      IpNativeStaticRoutes6Clean (liveRoutes6 out.ip) q'.paths := by
  intro c' q'
  let beforeCleared : Stack R MB :=
    { before with ip := { before.ip with host := { before.ip.host with redirect4_set := false, last4 := (0#u32, none) } } }
  let qCleared : Whole.State := { q with paths := { q.paths with routes := [] } }
  have postCleared : IpNativePostCommit beforeCleared addrs6 addrs6_len routing out :=
    { aux := { stable := post.aux.stable, mtuEq := post.aux.mtuEq, hopLimitEq := post.aux.hopLimitEq
               reasmTimeoutEq := post.aux.reasmTimeoutEq, pmtuExpiryEq := post.aux.pmtuExpiryEq
               loopbackEq := post.aux.loopbackEq, anyIpEq := post.aux.anyIpEq
               groups4Eq := post.aux.groups4Eq, groups4LenEq := post.aux.groups4LenEq
               groups6Eq := post.aux.groups6Eq, groups6LenEq := post.aux.groups6LenEq
               limitEq := post.aux.limitEq, limit4Eq := post.aux.limit4Eq
               ident4Eq := post.aux.ident4Eq, ident4WakeEq := post.aux.ident4WakeEq
               pmtu6Eq := post.aux.pmtu6Eq, pathMtuEntriesEq := post.aux.pathMtuEntriesEq
               hasPmtu6Eq := post.aux.hasPmtu6Eq, linkMtu6Eq := post.aux.linkMtu6Eq
               addressLimitsEq := post.aux.addressLimitsEq, routeLimitsEq := post.aux.routeLimitsEq
               icmpCountEq := post.aux.icmpCountEq, icmpSizeEq := post.aux.icmpSizeEq
               icmpStartEq := post.aux.icmpStartEq, sixRouterEq := post.aux.sixRouterEq }
      bounds := post.bounds, configEq := post.configEq, v4Ok := post.v4Ok, v6Empty := post.v6Empty
      liveAddrs6Empty := post.liveAddrs6Empty, gateway4Eq := post.gateway4Eq, gateway6Eq := post.gateway6Eq
      sixLenEq := post.sixLenEq, sixGatewayEq := post.sixGatewayEq, sixChangesEq := post.sixChangesEq
      sixAddrsEq := post.sixAddrsEq, sixAssignedFalse := post.sixAssignedFalse
      sixDeprecatedFalse := post.sixDeprecatedFalse, sixValid := post.sixValid
      routes4LenEq := post.routes4LenEq, routes6LenEq := post.routes6LenEq
      routes4Eq := post.routes4Eq, routes6Eq := post.routes6Eq
      redirect4Cleared := post.redirect4Cleared, last4Cleared := post.last4Cleared
      last6Cleared := post.last6Cleared, pmtu4Cleared := post.pmtu4Cleared
      payloadMax4 := post.payloadMax4, payloadMax6 := post.payloadMax6 }
  have hEv := ipNativeEvolvedInv_post_commit_rebuild (before := beforeCleared) hPrev.toEvolvedCleared postCleared hOwedOut
  have hq' : ({ qCleared with
      paths := { qCleared.paths with routes := [] }
      owed := qCleared.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
      pmtu4 := ⟨qCleared.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
      six := ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway, routerOf out.ip.host.six.router⟩ } : Whole.State) = q' := rfl
  rw [hq'] at hEv
  exact ⟨hEv.toRouted, IpNativeStaticRoutes6Clean.of_routes_nil _ _ rfl⟩

/-- `Ip.set_acquiring4` preserves `IpNativeRoutedInv` verbatim (leaving routes,
Redirect state, and `q.paths` unchanged). -/
theorem ipNativeRoutedInv_set_acquiring4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      s' = { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' { q with acquiring4 := enabled } := by
  refine ⟨{ s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } },
    by unfold Ip.set_acquiring4; cases enabled <;> rfl, rfl,
    { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
      acquiring4 := by cases enabled <;> rfl }⟩

/-- `Ip.max_sizes4` on `IpNativeRoutedInv` (identical behavior, Redirect-blind). -/
theorem ipNativeRoutedInv_max_sizes4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ ans.1.val ans.2.val) q := by
  obtain ⟨ans, hrun, hstep⟩ := ipNativeEvolvedInv_max_sizes4 now query hinv.toEvolvedCleared aged
  refine ⟨ans, ?_, by simpa [Whole.Step, MaxSizesWithPmtu4, MaxSizes4, HostPaths.sendLimit, HostPaths.estimate, HostPaths.pmtuOf, HostPaths.pathOf] using hstep⟩
  unfold Ip.max_sizes4 at hrun ⊢; exact hrun

/-- `Ip.wake` on `IpNativeRoutedInv` (Redirect-blind). -/
theorem ipNativeRoutedInv_wake_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ w : U64, WakePost (ipMem R MB) s q w := by
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
  obtain ⟨rcfg, _, hreasm⟩ := hinv.reasm
  obtain ⟨_, hiff, _⟩ := reasm_wake_spec (ipMem R MB) rcfg s.reasm q.reasm hreasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (ipMem R MB) s
    (let ⟨o, read, _⟩ := front_spec (ipMem R MB) s.host.icmp q.owed hinv.owed; ⟨o, read⟩)
  have hnil_iff : q.owed = [] ↔ s.host.icmp.len.val = 0 := by rw [← hlen]; exact List.length_eq_zero_iff.symm
  have hmin : q.owed = [] →
      w.val = min (IpEffect.identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) :=
    fun h => hrun.quiet (hnil_iff.mp h)
  refine ⟨w, {
    wake_eq := hw_ok, effect := hrun
    owed_zero := fun h none hl => hrun.owed (fun hz => h (hnil_iff.mpr hz)) none hl
    owed_deferred := fun h none hl => hrun.deferred_le (fun hz => h (hnil_iff.mpr hz)) none hl
    want_zero := fun h0 => by
      have hw0 : s.host.want_wake.val = 0 := by rw [h0]; rfl
      have := hrun.bounded; rw [hw0] at this; omega
    le_earliest := hrun.le_earliest, min_eq := hmin
    earliest_eq := fun hnil hmax hidmax => by
      have hw := hmin hnil
      have h1 : s.host.want_wake.val = U64.max := by rw [hmax, hmax64]
      have hid : IpEffect.identificationWake s.host.ident4_wake = U64.max := by rw [hidmax]; rfl
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hwe : w = s.reasm.earliest := UScalar.eq_of_val_eq (by rw [hw, h1, hid]; omega)
      exact ⟨hwe, by rw [hwe]; exact hiff⟩
    max_idle := fun hnil hwmax => by
      have hw := hmin hnil; rw [hw] at hwmax
      have h1 : s.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hww_max : s.host.want_wake.val = U64.max := by omega
      have hea_max : s.reasm.earliest.val = U64.max := by omega
      exact ⟨hiff.mpr hea_max, UScalar.eq_of_val_eq (by rw [hww_max, hmax64])⟩ }⟩

/-- IPv4 `Ip.path_too_big` on `IpNativeRoutedInv`, preserving active IPv4
Redirect, static routes, `q.paths.routes`, and `IpNativeStaticRoutes6Clean`. -/
theorem ipNativeRoutedInv_path_report_v4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (hd : t.destination = .V4 d)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big (ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q' ∧
      q'.paths.routes = q.paths.routes ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged ∧
      redirOf s'.host = redirOf s.host := by
  have hrun := path_too_big_v4_unfold (ipMem R MB) s now t d hd hnow
  have hcfg := hinv.cfgEq
  obtain ⟨hmtuLo, hmtuHi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hexp4 : 600000 ≤ s.host.config.path_mtu_expiry_ms.1.val := by rw [hcfg]; exact hinv.expiry4Min
  have hpay : s.host.payload_max.1.val = s.host.config.mtu.val - 20 := by rw [hcfg]; exact hinv.pmax.payload4
  obtain ⟨entries, view, est, floor, times⟩ := hinv.pmtu4
  rw [aged] at est times
  have est0 : IpLayerPmtu.estimates4 q.pmtu4 =
      IpLayerPmtu.ipv4CacheAt entries s.host.path_mtu_entries.1.val s.host.now
        s.host.config.path_mtu_expiry_ms.1 := by rw [IpLayerPmtu.ipv4CacheAt_eq_N]; exact est
  set dst := core.num.U32.from_be_bytes d
  obtain ⟨p, learned, updated, hlower, view', cacheEq', bounds', -, htimes, hrows⟩ :=
    lower_path_observed (ipMem R MB) hinv.memLaws s.host dst t s.host.config.mtu.val
      (by rw [hcfg]; exact hmtuLo) (by rw [hcfg]; exact hmtuHi) hpay (by omega) entries view
      (fun row hm hne => floor row (List.mem_of_mem_take hm) hne)
  let c4 : Whole.Pmtu4Cache :=
    if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
    then q.pmtu4.learnAt s.host.config.mtu.val dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
      s.host.now.val
    else q.pmtu4
  have hr6 : (RfcFormIpReading.ipReportOf t).ipv6 = false := by simp [RfcFormIpReading.ipReportOf, hd]
  have hrm : (RfcFormIpReading.ipReportOf t).mtu = t.mtu.val % 65536 := by simp [RfcFormIpReading.ipReportOf, hd]
  have haddr : addr4 (RfcFormIpReading.ipReportOf t).destination = dst.bv := by
    simp only [RfcFormIpReading.ipReportOf, hd, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire d, addr4_natBytes]
  have hmtu4 : (hostOf c e4 e6 g4 g6).mtu4 = s.host.config.mtu.val := by rw [hcfg]; rfl
  refine ⟨{ s with host := { s.host with pmtu4 := p, has_pmtu4 := learned } },
    { q with paths := q.paths, pmtu4 := c4 }, by rw [hrun, hlower, bind_ok], rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · refine ⟨q.paths, c4, ?_, rfl⟩
    unfold Whole.PathReported; rw [hr6]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [haddr, hmtu4, hrm]
    by_cases hu : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
    · rw [ite_eq_left (show Whole.unicast4 dst.bv from hu)]; exact ite_eq_left hu
    · rw [ite_eq_right (show ¬ Whole.unicast4 dst.bv from hu)]; exact ite_eq_right hu
  · refine { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
      pmtu4 := ⟨updated, view', ?_, ?_, ?_⟩ }
    · show IpLayerPmtu.estimates4 c4 =
        IpLayerPmtu.ipv4CacheAtN updated s.host.path_mtu_entries.1.val q.aged s.host.config.path_mtu_expiry_ms.1
      rw [aged, ← IpLayerPmtu.ipv4CacheAt_eq_N, cacheEq']
      by_cases hu : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
      · show IpLayerPmtu.estimates4 (if _ then _ else _) = _
        rw [ite_eq_left hu, ite_eq_left hu, IpLayerPmtu.estimates4_learnAt, est0]
      · show IpLayerPmtu.estimates4 (if _ then _ else _) = _
        rw [ite_eq_right hu, ite_eq_right hu, est0]
    · intro row hrow hne
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hrow
      by_cases hic : i < s.host.path_mtu_entries.1.val
      · by_cases hslot : i = dst.val % s.host.path_mtu_entries.1.val
        · have hin : row ∈ updated.val.take s.host.path_mtu_entries.1.val := by
            apply List.mem_of_getElem?; rw [List.getElem?_take_of_lt hic]; exact hi
          exact bounds' row hin hne
        · rw [hrows i (Or.inr hslot)] at hi; exact floor row (List.mem_of_getElem? hi) hne
      · rw [hrows i (Or.inl (by omega))] at hi; exact floor row (List.mem_of_getElem? hi) hne
    · show IpLayerPmtu.Times4 updated s.host.path_mtu_entries.1.val q.aged s.host.config.path_mtu_expiry_ms.1 c4
      rw [aged]; exact htimes hexp4 q.pmtu4 est0 times

/-- IPv6 `Ip.path_too_big` on `IpNativeRoutedInv`, preserving active IPv4
Redirect, static routes, `q.paths.routes`, and `IpNativeStaticRoutes6Clean`. -/
theorem ipNativeRoutedInv_path_report_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (hd : t.destination = .V6 d)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big (ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q' ∧
      q'.paths.routes = q.paths.routes ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged ∧
      redirOf s'.host = redirOf s.host := by
  have hrun := path_too_big_v6_unfold (ipMem R MB) s now t d hd hnow
  have hcfg := hinv.cfgEq
  have hmtuLo := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1
  have hmtuHi := hinv.cfgOk.mtu_le
  have hexp6 : 0 < s.host.config.path_mtu_expiry_ms.2.val := by
    have := hinv.expiry6Min; rw [← hcfg] at this; omega
  have floor := hinv.pmax.mtu6_floor
  have bounded := hinv.pmax.mtu6_le
  have hmtu6 := hinv.pmax.mtu6_eq
  obtain ⟨entries, view, sameCount, records, bounds⟩ := hinv.pmtu
  rw [sameCount, aged] at records; rw [sameCount] at bounds
  have hkd0 : (Whole.reportKey6 (RfcFormIpReading.ipReportOf t)).destination =
      natBytes 16 (core.num.U128.from_be_bytes d).val := by
    simp only [Whole.reportKey6, RfcFormIpReading.ipReportOf, hd, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    exact (u128_from_be_bytes_wire d).symm
  have hr6 : (RfcFormIpReading.ipReportOf t).ipv6 = true := by simp [RfcFormIpReading.ipReportOf, hd]
  have hrm : (RfcFormIpReading.ipReportOf t).mtu = t.mtu.val := by simp [RfcFormIpReading.ipReportOf, hd]
  set dst := core.num.U128.from_be_bytes d
  set rep := RfcFormIpReading.ipReportOf t
  set k := Whole.reportKey6 rep
  set cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
  have hkd : k.destination = natBytes 16 dst.val := hkd0
  have hk6 : k.ipv6 = true := rfl
  set count := s.host.path_mtu_entries.2.val
  set expiry := s.host.config.path_mtu_expiry_ms.2
  set tbl := entries.val.take count
  set tH := IpLayerPmtu.held6 s.host.now.val expiry tbl
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths tH := records
  have hlenTbl : tbl.length = count := by rw [List.length_take, Nat.min_eq_left view.fits]
  have size' : tH.length = q.pmtu6Slots := by rw [IpLayerPmtu.held6_length, hlenTbl, sameCount]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds; rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  have hdisc : cfg.discover6 = true := rfl
  have hpath : cfg.pmtuPath6 = Whole.pmtuPath6For q.pmtu6Slots := cfg6_pmtuPath6 c e4 e6 g4 g6 q
  have boundsC : IpLayerPmtu.TableOk s.host.config.mtu.val tbl := by rw [hcfg]; exact bounds
  have hslotOf : IpLayerPmtu.slotOf q.pmtu6Slots k.destination = dst.val % count := by
    rw [hkd, IpLayerPmtu.slotOf_natBytes _ _ (by have := dst.hmax; simpa using this), sameCount]
  have hest : 0 < count → q.paths.estimate cfg k = IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst := by
    intro hpos
    have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hpos
    rw [(IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1, hslotOf]
    have hsl := IpLayerPmtu.slot_held6 s.host.now expiry tbl (dst.val % count)
    change IpLayerPmtu.slot tH (dst.val % count) = _ at hsl
    rw [hsl]; unfold IpLayerPmtu.activeEstimate6; dsimp only
    by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot tbl (dst.val % count)) s.host.now expiry
    · simp only [holds, ↓reduceIte, holds.1]; exact (ite_eq_left holds).symm
    · simp only [holds, ↓reduceIte]
      refine Eq.trans ?_ (ite_eq_right holds).symm
      simpa [IpLayerPmtu.none6] using hmtu6
  have keepRep : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val →
      Whole.PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val rep q.paths q.pmtu4 := by
    intro hcase
    unfold Whole.PathReported; rw [ite_eq_left hr6]; refine ⟨rfl, ?_⟩
    by_cases hle : q.paths.estimate cfg k ≤ t.mtu.val
    · rw [ite_eq_left ⟨rfl, by rw [hrm]; exact hle⟩]
    · rw [ite_eq_right (fun h => hle (by rw [← hrm]; exact h.2))]
      unfold Whole.cachedTooBig6
      by_cases hz : q.pmtu6Slots = 0
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz]
        have hsmall : t.mtu.val < 1280 := by
          rcases hcase with h | h | h
          · exact h
          · exact absurd h hz
          · exact absurd h hle
        unfold TooBigReceived6; rw [ite_eq_right (fun h => by rw [hrm] at h; omega)]
  have keep : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val →
      Ip.path_too_big (ipMem R MB) s now t = ok { s with host := s.host } →
      ∃ s' q', Ip.path_too_big (ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.pathTooBig s.host.now.val rep) q' ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q' ∧
        q'.paths.routes = q.paths.routes ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged ∧
      redirOf s'.host = redirOf s.host :=
    fun hcase hok => ⟨{ s with host := s.host }, { q with paths := q.paths, pmtu4 := q.pmtu4 },
      hok, rfl, ⟨q.paths, q.pmtu4, keepRep hcase, rfl⟩, hinv, rfl, rfl, rfl, rfl⟩
  by_cases hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
    have hge_v : 1280 ≤ t.mtu.val := by have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge; omega
    have hmtu32 : s.host.config.mtu.val < 2 ^ 32 := by rw [hcfg]; omega
    have hmtu6Le : IpLayerPmtu.hostMtu6 s.host ≤ s.host.config.mtu.val := by rw [hcfg, ← hmtu6]; exact bounded
    obtain ⟨out, updated, htb_run, hframe, view', tbl', hlow, -, hkeep, -⟩ :=
      host_too_big6_spec (ipMem R MB) hinv.memLaws s.host dst t.mtu hmtu32 hmtu6Le
        hge_v hexp6 entries view boundsC
    rw [ite_eq_left hge, htb_run, bind_ok] at hrun
    by_cases hlt : 0 < count ∧ t.mtu.val < IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst
    · obtain ⟨_, htake⟩ := hlow hlt.1 hlt.2
      obtain ⟨p6, b6, rfl⟩ : ∃ p b, out = { s.host with pmtu6 := p, has_pmtu6 := b } := ⟨_, _, hframe⟩
      let x : Pmtu6 := ⟨t.mtu, s.host.now⟩
      have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hlt.1
      have hestLt : t.mtu.val < q.paths.estimate cfg k := by rw [hest hlt.1]; exact hlt.2
      have hE := (IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1
      obtain ⟨hrecv, hok'⟩ := IpLayerPmtu.too_big6_received_effective cfg hpath hdisc floor bounded
        (by omega) size' hpos' width records' (tableOk_held6 bounds) hk6 s.host.now t.mtu hge_v t.mtu
        (by rw [← hE]; omega) true
      let P : HostPaths :=
        { q.paths with paths := IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) }
      have hrep : Whole.PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val rep P q.pmtu4 := by
        unfold Whole.PathReported; rw [ite_eq_left hr6]; refine ⟨rfl, ?_⟩
        rw [ite_eq_right (fun h => absurd h.2 (by rw [hrm]; exact Nat.not_le.mpr hestLt))]
        unfold Whole.cachedTooBig6; rw [ite_eq_right (by omega), hrm]; exact hrecv
      have hx : x.mtu.val ≠ 0 ∧ s.host.now.val - x.too_big_at.val < expiry.val :=
        ⟨by show t.mtu.val ≠ 0; omega, by show s.host.now.val - s.host.now.val < expiry.val; omega⟩
      have hinv' : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6
          { s with host := { s.host with pmtu6 := p6, has_pmtu6 := b6 } }
          { q with paths := P, pmtu4 := q.pmtu4 } :=
        { hinv with
          pmax := hinv.pmax.frame rfl rfl rfl
          routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
          paths := ⟨hinv.paths.1, IpLayerPmtu.shape_of_table hok', hinv.paths.2.2.1, hinv.paths.2.2.2⟩
          pmtu := ⟨updated, view', sameCount, by
            show IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) =
              IpLayerPmtu.pmtuPaths (IpLayerPmtu.held6 q.aged expiry (updated.val.take q.pmtu6Slots))
            rw [hslotOf, sameCount, htake, aged, held6_set _ _ _ hx],
            by show IpLayerPmtu.TableOk c.mtu.val (updated.val.take q.pmtu6Slots); rw [sameCount, ← hcfg]; exact tbl'⟩ }
      exact ⟨_, _, hrun, rfl, ⟨P, q.pmtu4, hrep, rfl⟩, hinv', rfl, rfl, rfl, rfl⟩
    · have hcase : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val := by
        by_cases hz : count = 0
        · exact Or.inr (Or.inl (by rw [sameCount]; exact hz))
        · refine Or.inr (Or.inr ?_); rw [hest (Nat.pos_of_ne_zero hz)]
          exact Nat.le_of_not_gt (fun h => hlt ⟨Nat.pos_of_ne_zero hz, h⟩)
      have hdisj : s.host.path_mtu_entries.2.val = 0 ∨
          IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst ≤ t.mtu.val := by
        by_cases hz : count = 0
        · exact Or.inl hz
        · exact Or.inr (Nat.le_of_not_gt (fun h => hlt ⟨Nat.pos_of_ne_zero hz, h⟩))
      obtain ⟨hout, -⟩ := hkeep hdisj; rw [hout] at hrun; exact keep hcase hrun
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
    have hlt_v : t.mtu.val < 1280 := by have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge; omega
    rw [ite_eq_right hge] at hrun; exact keep (Or.inl hlt_v) hrun

theorem IpNativeRoutedInv.routes4_empty_iff
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes4_len = 0#usize ↔ r4 = [] :=
  h.toEvolvedCleared.routes4_empty_iff

theorem IpNativeRoutedInv.routes6_empty_iff
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes6_len = 0#usize ↔ r6 = [] :=
  h.toEvolvedCleared.routes6_empty_iff

/-- Exact live IPv4 next-hop lookup on `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.next_hop4_lookup
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64) :
    ∃ hopOpt : Option U32,
      ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos hopOpt ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now = ok hopOpt := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := h.addr4
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop4_for_at_static_spec (ipMem R MB) s.host s4 s.host.routes4.to_slice
      hs4 hs4le rfl src dst tos now
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs4eq] at hres
  have hr4eq : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    simpa only [Array.val_to_slice, liveRoutes4] using h.routes4Take
  rw [hr4eq] at hlpm
  exact ⟨res, ⟨sg, hlpm, hres⟩, hrun⟩

/-- Exact live IPv6 next-hop lookup on `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.next_hop6_lookup
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) (now : U64) :
    ∃ hopOpt : Option U128,
      ConfiguredHop6 c e6 r6 now dst hopOpt ∧
      Host.next_hop6_at (ipMem R MB) s.host dst now =
        ok (hopOpt.map fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := h.addr6
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop6_at_static_spec (ipMem R MB) s.host s6 s.host.routes6.to_slice
      hs6 hs6le rfl dst now
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs6eq] at hres
  have hr6eq : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
    simpa only [Array.val_to_slice, liveRoutes6] using h.routes6Take
  rw [hr6eq] at hlpm
  exact ⟨hop6Of (sg.getD c.gateway6) e6 dst, ⟨sg, hlpm, rfl⟩, by rw [hrun, hres]⟩

/-- `Host.payload_max6` readback on `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem R MB) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos

/-- Monotonic `Host.set_now` preserves `IpNativeRoutedInv` and establishes `Last6Fresh r6`. -/
theorem IpNativeRoutedInv.set_now_monotone
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (hMono : s.host.now.val ≤ Machines.callTime now) :
    ∃ h',
      Host.set_now (ipMem R MB) s.host (callNow now) = ok h' ∧
      h'.now = callNow now ∧ h'.now.val = Machines.callTime now ∧
      Last6Fresh r6 { s with host := h' } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hcall_eq : callNow (callNow now) = callNow now := by
    apply UScalar.eq_of_val_eq; simp only [callNow_val, min_assoc, min_self]
  have hcall_val : (callNow now).val = Machines.callTime now := callNow_val now
  have hcall_lt : (callNow now).val < U64.max := by
    rw [hcall_val]; unfold Machines.callTime; have : 0 < U64.max := by rw [U64.max_eq]; omega
    omega
  have hle : s.host.now.val ≤ (callNow now).val := by rw [hcall_val]; exact hMono
  let h' := { s.host with
    now := callNow now
    last4 := if s.host.last4_until ≤ callNow now then (0#u32, none) else s.host.last4
    last4_until := if s.host.last4_until ≤ callNow now then core.num.U64.MAX else s.host.last4_until
    last6 := if s.host.last6_until ≤ callNow now then (0#u128, 0#u128, none) else s.host.last6
    last6_until := if s.host.last6_until ≤ callNow now then core.num.U64.MAX else s.host.last6_until }
  have hset : Host.set_now (ipMem R MB) s.host (callNow now) = ok h' := by
    rw [set_now_route_cache_eq, hcall_eq]
  have hfresh : Last6Fresh r6 { s with host := h' } := by
    intro _ hne
    by_cases hdue : s.host.last6_until ≤ callNow now
    · simp only [h', hdue, ↓reduceIte] at hne; exact (hne rfl).elim
    · simp only [h', hdue, ↓reduceIte]; have : ¬ s.host.last6_until.val ≤ (callNow now).val := hdue; omega
  refine ⟨h', hset, rfl, hcall_val, hfresh, {
    h with
    pmax := h.pmax.frame rfl rfl rfl
    last4 := fun d nh hl => by
      by_cases hdue : s.host.last4_until ≤ callNow now
      · simp only [h', hdue, ↓reduceIte] at hl; cases hl
      · simp only [h', hdue, ↓reduceIte] at hl; exact h.last4 d nh hl
    last4Redir := fun hsetr => by
      by_cases hdue : s.host.last4_until ≤ callNow now
      · simp only [h', hdue, ↓reduceIte]
      · simp only [h', hdue, ↓reduceIte]; exact h.last4Redir hsetr
    routeCache := {
      last4_empty := fun hne => by
        by_cases hdue : s.host.last4_until ≤ callNow now
        · simp only [h', hdue, ↓reduceIte]
        · simp only [h', hdue, ↓reduceIte]; exact h.routeCache.last4_empty hne
      last6_valid := fun src dst nh hl => by
        by_cases hdue6 : s.host.last6_until ≤ callNow now
        · simp only [h', hdue6, ↓reduceIte] at hl; cases hl
        · simp only [h', hdue6, ↓reduceIte] at hl ⊢
          obtain ⟨hHeld, t₀, ht₀, hhop, hlim⟩ := h.routeCache.last6_valid src dst nh hl
          exact ⟨hHeld, t₀, ht₀.trans hle, hhop, hlim⟩ }
    limitLeNow := h.limitLeNow.trans hle, nowBelowMax := hcall_lt
    ident4Clock := h.ident4Clock.advance hle
    ident4Deadline := h.ident4Deadline.trans (Nat.add_le_add_right hle _)
    sent4Ids := h.sent4Ids.advance hle, agedLe := h.agedLe.trans hle }⟩

/-- Unconditional `Sending.Later` clause on `IpNativeRoutedInv`. -/
theorem ipNativeRoutedInv_header_later_clause
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hLater : Host.header_for (ipMem R MB) s.host rq = ok .Later) :
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max := by
  intro m now s'' hWant _
  have hWantLayer : (ipLayer R MB).want s now rq = ok s'' := hWant
  obtain ⟨hArmed, w0, hWake0, hw0Ne⟩ :=
    header_spec_later (ipMem R MB) s rq hLater hinv.owed now s'' hWantLayer
  obtain ⟨s'', hWantSpec, hShape⟩ :=
    ip_want_of_header now rq hinv.cfgEq hinv.nowBelowMax hinv.ident4Clock hinv.ident4Deadline
      hinv.pmtu4 ⟨.Later, hLater⟩
  cases Library.ok_inj (hWantSpec.symm.trans hWant)
  have hNowEq : s''.host.now = s.host.now := by rcases hShape with rfl | ⟨_, _, _, rfl⟩ <;> rfl
  refine ⟨Or.inl ⟨w0, hWake0, hw0Ne⟩, fun s3 hPrep => ?_⟩
  exact ipNative_prepare_none_wake_finite_of_armed (by rw [hNowEq]; exact hinv.nowBelowMax)
    (by rw [hNowEq]; simpa [Machines.callTime] using hArmed) hPrep

end RoutedLiftOps

#print axioms IpNativeRoutedInv.routes4_empty_iff
#print axioms IpNativeRoutedInv.routes6_empty_iff
#print axioms IpNativeRoutedInv.next_hop4_lookup
#print axioms IpNativeRoutedInv.next_hop6_lookup
#print axioms IpNativeRoutedInv.payload_max6_at
#print axioms IpNativeRoutedInv.set_now_monotone
#print axioms ipNativeRoutedInv_header_later_clause

#print axioms IpNativeRoutedInv.toEvolvedCleared
#print axioms ipNativeRoutedInv_post_commit_rebuild
#print axioms ipNativeRoutedInv_set_acquiring4
#print axioms ipNativeRoutedInv_max_sizes4
#print axioms ipNativeRoutedInv_wake_native
#print axioms ipNativeRoutedInv_path_report_v4
#print axioms ipNativeRoutedInv_path_report_v6

end StackGlue.Poll
