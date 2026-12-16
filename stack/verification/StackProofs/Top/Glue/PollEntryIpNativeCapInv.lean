import StackProofs.Top.Glue.PollEntryIpNativeCapApply6
import StackProofs.Top.Glue.PollEntryIpNativeArrivalNotices
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSpec

/-! # Capacity-aware IPv6 invariant and `Parameters`/`Address` arrival proofs

Defines `SixCapRel`, `IpNativeCapInv`, `IpNativeCapEvolvedAt`,
`IpNativeCapEvolvedRel`, and `IpNativeEmptyRoutesCapRel` over the exact
existing `ipNativeEvolvedRfc` (zero new event alphabet or state type):
1. `SixCapRel cap`: retains the entire configured IPv6 table and status flags
   (`v.configured = configuredOf six`) while binding `v.held` to the exact
   preferred-then-deprecated native prefix `v.assigned.take cap`, coinciding
   with `SixRel` on every fitting state (`v.assigned.length ≤ cap`).
2. `IpNativeCapInv` embeds into `IpNativeEvolvedInv` via `shadowSixOf` on
   non-notice steps and recovers `IpNativeEvolvedInv` directly on fitting states.
3. Proves full `ToIp.Parameters` and `ToIp.Address` (all 5 `AddressReport`
   constructors) arrival theorems over `IpNativeCapEvolvedRel` with zero
   `SixFitBounds`, retaining native return, `Hands`, held delivery, refusals,
   `At`, and `OnTime` clock receipts under `1280 ≤ c₀.mtu.val`.
4. Proves weakened-premise arrival corollaries on the existing
   `IpNativeEmptyRoutesRel` (discharging `Parameters` whenever
   `assignedFrom six1 0 = []` at any MTU, and both notices whenever
   `(assignedFrom six1 0).length ≤ stackV6Cap s`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: `SixCapRel` and shadow `Configured6` construction -/

section CapSixRelation

/-- Capacity-aware relation between the native configured IPv6 table `six`
(capacity 8) and the RFC model's `Whole.Six`: retains the entire configured
list and status flags, binds the held list `e6` to the exact preferred-then-
deprecated prefix `v.assigned.take cap`, and matches the effective IPv6
default router (`gatewayOf six`). -/
structure SixCapRel (cap : Nat) (six : Configured6) (e6 : List Cidr6)
    (defaultRouter6 : U128) (v : Whole.Six) : Prop where
  configured : v.configured = configuredOf six
  held : v.held = e6.map cidr6Of
  held_assigned : v.held = v.assigned.take cap
  gateway : v.gateway = routerOf six.gateway
  router : v.router = routerOf six.router
  default : defaultRouter6 = if six.gateway = 0#u128 then six.router else six.gateway

/-- Every existing `SixRel` whose assigned list fits `cap` satisfies `SixCapRel cap`. -/
theorem sixRel_toCap {cap : Nat} {six : Configured6} {e6 : List Cidr6}
    {defaultRouter6 : U128} {v : Whole.Six}
    (h : SixRel six e6 defaultRouter6 v) (hFit : v.assigned.length ≤ cap) :
    SixCapRel cap six e6 defaultRouter6 v where
  configured := h.configured
  held := h.held
  held_assigned := by rw [h.held_assigned, List.take_of_length_le hFit]
  gateway := h.gateway
  router := h.router
  default := h.default

/-- Fitting-state recovery: whenever `v.assigned.length ≤ cap`, `SixCapRel cap`
recovers the original `SixRel` verbatim. -/
theorem SixCapRel.toSixRel {cap : Nat} {six : Configured6} {e6 : List Cidr6}
    {defaultRouter6 : U128} {v : Whole.Six}
    (h : SixCapRel cap six e6 defaultRouter6 v) (hFit : v.assigned.length ≤ cap) :
    SixRel six e6 defaultRouter6 v where
  configured := h.configured
  held := h.held
  held_assigned := by rw [h.held_assigned, List.take_of_length_le hFit]
  gateway := h.gateway
  router := h.router
  default := h.default

/-- Compact shadow `Configured6` holding exactly `e6` (for `e6.length ≤ 8`),
all marked assigned and preferred, with the same router fields and change counter. -/
def shadowSixOf (e6 : List Cidr6) (gw rt : U128) (chg : U64) : Configured6 where
  addresses := Array.make 8#usize (e6.take 8 ++ List.replicate (8 - min e6.length 8) NO_CIDR6) (by
    simp only [List.length_append, List.length_take, List.length_replicate,
      show (8#usize : Usize).val = 8 from rfl]
    omega)
  assigned := Array.make 8#usize (List.replicate (min e6.length 8) true ++ List.replicate (8 - min e6.length 8) false) (by
    simp only [List.length_append, List.length_replicate,
      show (8#usize : Usize).val = 8 from rfl]
    omega)
  deprecated := Array.make 8#usize (List.replicate 8 false) (by
    simp [show (8#usize : Usize).val = 8 from rfl])
  len := UScalar.ofNatCore (min e6.length 8) (by scalar_tac)
  gateway := gw
  router := rt
  changes := chg

theorem shadowSixOf_len {e6 : List Cidr6} (hLe : e6.length ≤ 8) (gw rt : U128) (chg : U64) :
    (shadowSixOf e6 gw rt chg).len.val = e6.length := by
  simp [shadowSixOf, Nat.min_eq_left hLe]

theorem shadowSixOf_addresses_take {e6 : List Cidr6} (hLe : e6.length ≤ 8) (gw rt : U128) (chg : U64) :
    (shadowSixOf e6 gw rt chg).addresses.val.take (shadowSixOf e6 gw rt chg).len.val = e6 := by
  rw [shadowSixOf_len hLe]
  simp [shadowSixOf, List.take_of_length_le hLe]

theorem shadowSixOf_assigned_take {e6 : List Cidr6} (hLe : e6.length ≤ 8) (gw rt : U128) (chg : U64) :
    (shadowSixOf e6 gw rt chg).assigned.val.take (shadowSixOf e6 gw rt chg).len.val =
      List.replicate e6.length true := by
  rw [shadowSixOf_len hLe]
  simp [shadowSixOf, Nat.min_eq_left hLe]

theorem shadowSixOf_deprecated_take {e6 : List Cidr6} (hLe : e6.length ≤ 8) (gw rt : U128) (chg : U64) :
    (shadowSixOf e6 gw rt chg).deprecated.val.take (shadowSixOf e6 gw rt chg).len.val =
      List.replicate e6.length false := by
  rw [shadowSixOf_len hLe]
  change (List.replicate 8 false).take e6.length = List.replicate e6.length false
  rw [List.take_replicate, Nat.min_eq_left hLe]

theorem shadowSixOf_placesOf {e6 : List Cidr6} (hLe : e6.length ≤ 8) (gw rt : U128) (chg : U64) :
    placesOf (shadowSixOf e6 gw rt chg) = e6.map (fun c => (c, true, false)) := by
  unfold placesOf
  rw [shadowSixOf_addresses_take hLe, shadowSixOf_assigned_take hLe, shadowSixOf_deprecated_take hLe]
  clear hLe gw rt chg
  induction e6 with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons]
    exact congrArg (List.cons (a, true, false)) ih

theorem shadowSixOf_assignedFrom {e6 : List Cidr6} (hLe : e6.length ≤ 8) (gw rt : U128) (chg : U64) :
    assignedFrom (shadowSixOf e6 gw rt chg) 0 = e6 := by
  unfold assignedFrom holdFrom
  rw [shadowSixOf_placesOf hLe]
  simp only [List.drop_zero]
  have hF : ∀ L : List Cidr6,
      ((L.map fun c => (c, true, false)).filter (fun e => e.2.1 && decide (e.2.2 = false))).map (·.1) = L := by
    intro L; induction L with
    | nil => rfl
    | cons a rest ih => simpa using congrArg (List.cons a) ih
  have hT : ∀ L : List Cidr6,
      ((L.map fun c => (c, true, false)).filter (fun e => e.2.1 && decide (e.2.2 = true))).map (·.1) = [] := by
    intro L; induction L with
    | nil => rfl
    | cons _ rest _ => simp
  rw [hF e6, hT e6, List.append_nil]

/-- Shadow RFC `Whole.Six` matching `shadowSixOf e6`. -/
def shadowQSixOf (e6 : List Cidr6) (six : Configured6) : Whole.Six where
  configured := configuredOf (shadowSixOf e6 six.gateway six.router six.changes)
  held := e6.map cidr6Of
  gateway := routerOf six.gateway
  router := routerOf six.router

theorem shadowSixOf_sixRel {e6 : List Cidr6} (hLe : e6.length ≤ 8)
    {six : Configured6} {defaultRouter6 : U128}
    (hDef : defaultRouter6 = if six.gateway = 0#u128 then six.router else six.gateway) :
    SixRel (shadowSixOf e6 six.gateway six.router six.changes) e6 defaultRouter6
      (shadowQSixOf e6 six) where
  configured := rfl
  held := rfl
  held_assigned := by
    have hA := assigned_configuredOf (shadowSixOf e6 six.gateway six.router six.changes)
      (shadowQSixOf e6 six) rfl
    rw [hA, shadowSixOf_assignedFrom hLe]
    rfl
  gateway := rfl
  router := rfl
  default := hDef

/-- Replace only `s.host.six` by the compact shadow table for `e6`. -/
def withShadowSix {R MB : Usize} (s : StackDriven.IpState R MB) (e6 : List Cidr6) :
    StackDriven.IpState R MB :=
  { s with host := { s.host with six := shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes } }

/-- Replace only `q.six` by the compact shadow `Whole.Six` for `e6`. -/
def withShadowQSix (q : Whole.State) (six : Configured6) (e6 : List Cidr6) : Whole.State :=
  { q with six := shadowQSixOf e6 six }

end CapSixRelation

/-! ## Section 2: `IpNativeCapInv`, `IpNativeCapEvolvedAt`, `IpNativeEmptyRoutesCapRel` -/

section CapInvariant

variable {R MB : Usize}

/-- Capacity-aware native evolved IP invariant over `68..65535`: coincides with
`IpNativeEvolvedInv` on every field except `six`, where `SixRel` is replaced by
`SixCapRel (stackV6Cap s)` (retaining the full configured table and status flags
while bounding the held list by `stackV6Cap s = min 4 s.host.address_limits.2`). -/
structure IpNativeCapInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  shadowInv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
    (withShadowSix s e6) (withShadowQSix q s.host.six e6)
  sixLen : s.host.six.len.val ≤ 8
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  six : SixCapRel (stackV6Cap s) s.host.six e6 c.gateway6 q.six

theorem IpNativeEvolvedInv.e6_length_le_four
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    e6.length ≤ 4 := by
  obtain ⟨s6, hs6, hle, htake⟩ := h.addr6
  have hs6Eq : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
  subst hs6Eq
  have hLen : s.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  rw [← htake, List.length_take]
  omega

/-- Embed any `IpNativeEvolvedInv` whose assigned list fits `stackV6Cap s` into
`IpNativeCapInv` (holds automatically when `e6 = []` or `4 ≤ s.host.address_limits.2`). -/
theorem IpNativeEvolvedInv.toCap
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hFit : q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeCapInv c e4 e6 r4 r6 g4 g6 s q := by
  have hLe4 : e6.length ≤ 4 := h.e6_length_le_four
  have hLe8 : e6.length ≤ 8 := by omega
  refine
    { shadowInv :=
        { memLaws := h.memLaws, cfgEq := h.cfgEq, cfgOk := h.cfgOk
          pmax := h.pmax.frame rfl rfl rfl
          addr4 := h.addr4, addr6 := h.addr6
          groups4Len := h.groups4Len, groups4Take := h.groups4Take
          groups6Len := h.groups6Len, groups6Take := h.groups6Take
          last4 := h.last4, last4Redir := h.last4Redir, redirGateway := h.redirGateway
          routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩
          reasm := h.reasm, owed := h.owed
          icmpCountHalf := h.icmpCountHalf, icmpSizeMtu := h.icmpSizeMtu, icmpSizeMax := h.icmpSizeMax
          owedWire := h.owedWire, limit := h.limit, limit4 := h.limit4
          limitLeNow := h.limitLeNow, nowBelowMax := h.nowBelowMax, paths := h.paths
          ident4Valid := h.ident4Valid, ident4Clock := h.ident4Clock
          ident4Deadline := h.ident4Deadline, sent4Ids := h.sent4Ids, heldNone := h.heldNone
          anyIpOff := h.anyIpOff, routes4Len := h.routes4Len, routes4Take := h.routes4Take
          routes6Len := h.routes6Len, routes6Take := h.routes6Take
          expiry6Min := h.expiry6Min, expiry4Min := h.expiry4Min, agedLe := h.agedLe
          slotsFrozen := h.slotsFrozen, ringFrozen := h.ringFrozen, dataRoom := h.dataRoom
          reassemblyData4 := h.reassemblyData4, sound := h.sound, v4Live := h.v4Live
          pmtu := h.pmtu, pmtu4 := h.pmtu4, acquiring4 := h.acquiring4
          sixLen := by show (shadowSixOf e6 _ _ _).len.val ≤ 8; rw [shadowSixOf_len hLe8]; exact hLe8
          six := shadowSixOf_sixRel hLe8 h.six.default
          sixValid := by
            intro e he
            have hmem : e ∈ e6 := by
              change e ∈ (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes).addresses.val.take
                (shadowSixOf e6 s.host.six.gateway s.host.six.router s.host.six.changes).len.val at he
              rw [shadowSixOf_addresses_take hLe8] at he; exact he
            exact h.cfgOk.addrs6_ok e hmem
          holdNone := h.holdNone }
      sixLen := h.sixLen
      sixValid := h.sixValid
      six := sixRel_toCap h.six hFit }

/-- Fitting-state recovery: whenever `q.six.assigned.length ≤ stackV6Cap s`,
`IpNativeCapInv` recovers `IpNativeEvolvedInv` verbatim. -/
theorem IpNativeCapInv.toNativeInv
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hFit : q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q :=
  { memLaws := h.shadowInv.memLaws, cfgEq := h.shadowInv.cfgEq, cfgOk := h.shadowInv.cfgOk
    pmax := h.shadowInv.pmax.frame rfl rfl rfl, addr4 := h.shadowInv.addr4, addr6 := h.shadowInv.addr6
    groups4Len := h.shadowInv.groups4Len, groups4Take := h.shadowInv.groups4Take
    groups6Len := h.shadowInv.groups6Len, groups6Take := h.shadowInv.groups6Take
    last4 := h.shadowInv.last4, last4Redir := h.shadowInv.last4Redir
    redirGateway := h.shadowInv.redirGateway
    routeCache := ⟨h.shadowInv.routeCache.last4_empty, h.shadowInv.routeCache.last6_valid⟩
    reasm := h.shadowInv.reasm, owed := h.shadowInv.owed
    icmpCountHalf := h.shadowInv.icmpCountHalf, icmpSizeMtu := h.shadowInv.icmpSizeMtu
    icmpSizeMax := h.shadowInv.icmpSizeMax, owedWire := h.shadowInv.owedWire
    limit := h.shadowInv.limit, limit4 := h.shadowInv.limit4
    limitLeNow := h.shadowInv.limitLeNow, nowBelowMax := h.shadowInv.nowBelowMax
    paths := h.shadowInv.paths, ident4Valid := h.shadowInv.ident4Valid
    ident4Clock := h.shadowInv.ident4Clock, ident4Deadline := h.shadowInv.ident4Deadline
    sent4Ids := h.shadowInv.sent4Ids, heldNone := h.shadowInv.heldNone
    anyIpOff := h.shadowInv.anyIpOff, routes4Len := h.shadowInv.routes4Len
    routes4Take := h.shadowInv.routes4Take, routes6Len := h.shadowInv.routes6Len
    routes6Take := h.shadowInv.routes6Take, expiry6Min := h.shadowInv.expiry6Min
    expiry4Min := h.shadowInv.expiry4Min, agedLe := h.shadowInv.agedLe
    slotsFrozen := h.shadowInv.slotsFrozen, ringFrozen := h.shadowInv.ringFrozen
    dataRoom := h.shadowInv.dataRoom, reassemblyData4 := h.shadowInv.reassemblyData4
    sound := h.shadowInv.sound, v4Live := h.shadowInv.v4Live
    pmtu := h.shadowInv.pmtu, pmtu4 := h.shadowInv.pmtu4, acquiring4 := h.shadowInv.acquiring4
    sixLen := h.sixLen, six := h.six.toSixRel hFit, sixValid := h.sixValid
    holdNone := h.shadowInv.holdNone }

theorem IpNativeCapInv.with_retry
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (deferAt : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeCapInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := deferAt, retry := retry } q :=
  { shadowInv := h.shadowInv.with_retry deferAt retry
    sixLen := h.sixLen, sixValid := h.sixValid, six := h.six }

theorem IpNativeCapInv.with_failed_v6
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (fv6 : U64) :
    IpNativeCapInv c e4 e6 r4 r6 g4 g6 { s with failed_v6 := fv6 } q :=
  { shadowInv := h.shadowInv.with_failed_v6 fv6
    sixLen := h.sixLen, sixValid := h.sixValid, six := h.six }

theorem IpNativeCapInv.lower_progress
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (ipMem R MB) s = ok s' ∧ s'.host = s.host ∧
      IpNativeCapInv c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rfl, h⟩
  · exact ⟨_, cleared, rfl, h.with_retry _ _⟩

theorem IpNativeCapInv.nativeBounds
    {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeLiveBounds s :=
  { h.shadowInv.nativeBounds with sixLen := h.sixLen }

theorem IpNativeCapInv.egressMtu
    {mtu : Usize} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (hFixed : s.host.config.mtu = mtu) : IpEgressMtu mtu s :=
  let hSh := IpEgressMtu.of_nativeInv h.shadowInv hFixed
  ⟨hSh.device, hSh.ipv6, hSh.payload⟩

/-- Native `Host.link_parameters` on `IpNativeCapInv` across `68..65535`. -/
theorem ipNativeCapInv_link_parameters
    {c e4 e6 r4 r6 g4 g6 s q}
    (hinv : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (p : fictionet_interface_packets.LinkParameters) :
    let seen := RfcFormIpReading.ipLinkParametersOf p
    let q' := { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 seen }
    ∃ host,
      Host.link_parameters (ipMem R MB) s.host p = ok host ∧
      host.now = s.host.now ∧ host.six = s.host.six ∧
      host.address_limits = s.host.address_limits ∧ host.config = s.host.config ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' ∧
      IpNativeCapInv c e4 e6 r4 r6 g4 g6 { s with host := host } q' := by
  intro seen q'
  have hCfgEq : s.host.config = c := hinv.shadowInv.cfgEq
  obtain ⟨lo, hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.shadowInv.cfgOk
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec_ge_68 (ipMem R MB) s.host p
    (by rw [hCfgEq]; exact lo) (by rw [hCfgEq]; exact hi)
  obtain ⟨shHost, shRun, _, _, _, _, _, shInv'⟩ :=
    ipNativeEvolvedInv_link_parameters hinv.shadowInv p
  have hStep' : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' := rfl
  by_cases valid : 1280 ≤ p.link_mtu.val
  · obtain ⟨mtu, payload, shape⟩ := ite_eq_left valid ▸ fields
    obtain ⟨h1, r1, f1⟩ := host_link_parameters_spec_ge_68 (ipMem R MB) (withShadowSix s e6).host p
      (by change 68 ≤ s.host.config.mtu.val; rw [hCfgEq]; exact lo)
      (by change s.host.config.mtu.val ≤ 65535; rw [hCfgEq]; exact hi)
    have hEq1 : h1 = shHost := Result.ok_injective (r1.symm.trans shRun)
    subst hEq1
    obtain ⟨shMtu, shPay, shShape⟩ := ite_eq_left valid ▸ f1
    have hMtuSame : host.link_mtu6 = h1.link_mtu6 := UScalar.eq_of_val_eq (mtu.trans shMtu.symm)
    have hMtuDef : (withShadowSix s e6).host.config.mtu.val = s.host.config.mtu.val := rfl
    have hPaySame : host.payload_max.2 = h1.payload_max.2 :=
      UScalar.eq_of_val_eq (by omega)
    have hShadowEq : withShadowSix { s with host := host } e6 = { withShadowSix s e6 with host := h1 } := by
      rw [shape, shShape, hMtuSame, hPaySame]; rfl
    have hSixEq : host.six = s.host.six := by rw [shape]
    refine ⟨host, run, by rw [shape], hSixEq, by rw [shape], by rw [shape], hStep', ?_⟩
    exact
      { shadowInv := by
          rw [hShadowEq]
          show IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { withShadowSix s e6 with host := h1 }
            (withShadowQSix q' host.six e6)
          rw [hSixEq]
          exact shInv'
        sixLen := by rw [shape]; exact hinv.sixLen
        sixValid := by rw [shape]; exact hinv.sixValid
        six := by
          have hLim : stackV6Cap { s with host := host } = stackV6Cap s := by
            show min 4 host.address_limits.2.val = min 4 s.host.address_limits.2.val
            rw [shape]
          rw [hLim, hSixEq]; exact hinv.six }
  · have same : host = s.host := by simpa only [ite_eq_right valid] using fields
    subst host
    have unchanged : q' = q := by
      simp only [q', linkMtuAfter, seen, RfcFormIpReading.ipLinkParametersOf, ite_eq_right valid]
    exact ⟨s.host, run, rfl, rfl, rfl, rfl, hStep', unchanged.symm ▸ hinv⟩

/-- Capacity-aware `Ip.apply6` invariant preservation (zero `SixFitBounds`):
retains the full configured IPv6 table and status flags, binds the held list to
the exact preferred-then-deprecated prefix `installedAssigned6 s six1`, and
requires `1280 ≤ c.mtu.val` ONLY when `installedAssigned6 s six1 ≠ []`. -/
theorem ipNativeCapInv_reconfig_static
    {c e4 e6 r4 r6 g4 g6 s q}
    (hinv : IpNativeCapInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (six1 : Configured6) (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hMtuOk : installedAssigned6 s six1 ≠ [] → 1280 ≤ c.mtu.val)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (now : U64) {s' : StackDriven.IpState R MB}
    (post : Apply6StaticTruncPost { s with host := { s.host with six := six1 } } now r6 q.owed s') :
    let e6' := installedAssigned6 s six1
    IpNativeCapInv { c with gateway6 := gatewayOf six1 } e4 e6' r4 r6 g4 g6 s'
      { q with
        six := { v with held := v.assigned.take (stackV6Cap s) }
        paths := strip6 q.paths
        owed := q.owed.filterMap (revalidate_frame6_static (gatewayOf six1) e6'
          r6 (core.cmp.impls.OrdU64.max now s.host.now)) } := by
  intro e6'
  obtain ⟨-, shape, addrs, hcount, hsize, howes⟩ := post
  generalize hV : s'.host.v6 = V at shape addrs
  generalize hN : s'.host.v6_len = N at shape addrs
  generalize hI : s'.host.icmp = I at shape hcount hsize howes
  generalize hC : s'.host.six.changes = C at shape
  subst shape
  dsimp only at addrs hcount hsize howes ⊢
  have hCapEq : stackV6Cap { s with host := { s.host with six := six1 } } = stackV6Cap s := rfl
  have hInstEq : installedAssigned6 { s with host := { s.host with six := six1 } } six1 = e6' := rfl
  rw [hInstEq] at addrs howes
  have hMtuGe : (if e6' = [] then 68 else 1280) ≤ c.mtu.val := by
    split
    · exact (nativeConfigOk_mtu4_ge_68 hinv.shadowInv.cfgOk).1
    · rename_i hne; exact hMtuOk hne
  have hCfgOk' : NativeConfigOk { c with gateway6 := gatewayOf six1 } e4 e6' g4 g6 :=
    { mtu_ge := hMtuGe, mtu_le := hinv.shadowInv.cfgOk.mtu_le
      hop_limit_pos := hinv.shadowInv.cfgOk.hop_limit_pos
      reassembly_timeout_pos := hinv.shadowInv.cfgOk.reassembly_timeout_pos
      any_ip_off := hinv.shadowInv.cfgOk.any_ip_off
      addrs4_ok := hinv.shadowInv.cfgOk.addrs4_ok
      addrs6_ok := fun e he => by
        have hm := mem_installedAssigned6 he
        rw [haddr, hlen] at hm
        exact hinv.sixValid e hm
      groups4_ok := hinv.shadowInv.cfgOk.groups4_ok
      groups6_ok := hinv.shadowInv.cfgOk.groups6_ok }
  have hOwedWire' : ∀ f ∈ q.owed.filterMap (revalidate_frame6_static (gatewayOf six1)
      e6' r6 (core.cmp.impls.OrdU64.max now s.host.now)),
      f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 := by
    intro f hf
    obtain ⟨a, ha, hSurv⟩ := List.mem_filterMap.mp hf
    have hbt : f.bytes = a.bytes ∧ f.tos = a.tos := by
      unfold revalidate_frame6_static at hSurv; dsimp only at hSurv
      split at hSurv
      · cases hSurv; exact ⟨rfl, rfl⟩
      · split at hSurv
        · split at hSurv
          · cases hhop : hop6Of ((selectRoute6 r6 ⟨BitVec.ofNat 128 (v6Dst a.bytes)⟩
                (core.cmp.impls.OrdU64.max now s.host.now)).getD (gatewayOf six1))
                e6' ⟨BitVec.ofNat 128 (v6Dst a.bytes)⟩ with
            | none => simp only [hhop, Option.map_none, reduceCtorEq] at hSurv
            | some hop =>
              simp only [hhop, Option.map_some, Option.some.injEq] at hSurv
              rw [← hSurv]; exact ⟨rfl, rfl⟩
          · cases hSurv
        · cases hSurv
    rw [hbt.1, hbt.2]; exact hinv.shadowInv.owedWire a ha
  have hLe8 : e6'.length ≤ 8 := (installedAssigned6_length_le_four s six1).trans (by decide)
  have hHeldCap : v.assigned.take (stackV6Cap s) = e6'.map cidr6Of := by
    rw [assigned_configuredOf six1 v hconf, ← List.map_take]; rfl
  have hSixCap' : SixCapRel (stackV6Cap s) { six1 with changes := C } e6' (gatewayOf six1)
      { v with held := v.assigned.take (stackV6Cap s) } :=
    { configured := hconf, held := hHeldCap, held_assigned := rfl
      gateway := hvgw, router := hvrt, default := gatewayOf_eq six1 }
  have hCfgEq : s.host.config = c := hinv.shadowInv.cfgEq
  obtain ⟨s6', hRef6, hLe6, _, hTake6⟩ := addrs
  exact
    { shadowInv :=
        { memLaws := hinv.shadowInv.memLaws
          cfgEq := by show { s.host.config with gateway6 := gatewayOf six1 } = _; rw [hCfgEq]
          cfgOk := hCfgOk'
          pmax :=
            { payload4 := hinv.shadowInv.pmax.payload4
              payload6 := hinv.shadowInv.pmax.payload6
              mtu6_eq := hinv.shadowInv.pmax.mtu6_eq
              mtu6_floor := hinv.shadowInv.pmax.mtu6_floor
              mtu6_le := hinv.shadowInv.pmax.mtu6_le }
          addr4 := hinv.shadowInv.addr4
          addr6 := ⟨s6', hRef6, hLe6, hTake6⟩
          groups4Len := hinv.shadowInv.groups4Len, groups4Take := hinv.shadowInv.groups4Take
          groups6Len := hinv.shadowInv.groups6Len, groups6Take := hinv.shadowInv.groups6Take
          last4 := hinv.shadowInv.last4, last4Redir := hinv.shadowInv.last4Redir
          redirGateway := hinv.shadowInv.redirGateway
          routeCache := ⟨hinv.shadowInv.routeCache.last4_empty, fun _ _ _ h => by cases h⟩
          reasm := by
            obtain ⟨rCfg, hTo, hR⟩ := hinv.shadowInv.reasm
            exact ⟨rCfg, fun k => by rw [hTo]; cases k <;> rfl, hR⟩
          owed := howes
          icmpCountHalf := by
            show I.count.val + I.count.val ≤ Usize.max; rw [hcount]; exact hinv.shadowInv.icmpCountHalf
          icmpSizeMtu := by
            show c.mtu.val ≤ I.size.val; rw [hsize]; exact hinv.shadowInv.icmpSizeMtu
          icmpSizeMax := by
            show I.size.val ≤ 65535; rw [hsize]; exact hinv.shadowInv.icmpSizeMax
          owedWire := hOwedWire'
          limit := hinv.shadowInv.limit, limit4 := hinv.shadowInv.limit4
          limitLeNow := hinv.shadowInv.limitLeNow, nowBelowMax := hinv.shadowInv.nowBelowMax
          paths := pathsInv_strip6 (c := c) (c' := { c with gateway6 := gatewayOf six1 })
            rfl rfl hinv.shadowInv.paths
          ident4Valid := hinv.shadowInv.ident4Valid, ident4Clock := hinv.shadowInv.ident4Clock
          ident4Deadline := hinv.shadowInv.ident4Deadline, sent4Ids := hinv.shadowInv.sent4Ids
          heldNone := hinv.shadowInv.heldNone, anyIpOff := hinv.shadowInv.anyIpOff
          routes4Len := hinv.shadowInv.routes4Len, routes4Take := hinv.shadowInv.routes4Take
          routes6Len := hinv.shadowInv.routes6Len, routes6Take := hinv.shadowInv.routes6Take
          expiry6Min := hinv.shadowInv.expiry6Min, expiry4Min := hinv.shadowInv.expiry4Min
          agedLe := hinv.shadowInv.agedLe, slotsFrozen := hinv.shadowInv.slotsFrozen
          ringFrozen := by show q.ring = I.count.val; rw [hcount]; exact hinv.shadowInv.ringFrozen
          dataRoom := hinv.shadowInv.dataRoom, reassemblyData4 := hinv.shadowInv.reassemblyData4
          sound := hinv.shadowInv.sound, v4Live := hinv.shadowInv.v4Live
          pmtu := by
            obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hinv.shadowInv.pmtu
            exact ⟨e6s, v6, hcnt, hpth, hok⟩
          pmtu4 := hinv.shadowInv.pmtu4, acquiring4 := hinv.shadowInv.acquiring4
          sixLen := by show (shadowSixOf e6' _ _ _).len.val ≤ 8; rw [shadowSixOf_len hLe8]; exact hLe8
          six := shadowSixOf_sixRel hLe8 (gatewayOf_eq six1)
          sixValid := fun e he => by
            change e ∈ (shadowSixOf e6' six1.gateway six1.router C).addresses.val.take
              (shadowSixOf e6' six1.gateway six1.router C).len.val at he
            rw [shadowSixOf_addresses_take hLe8] at he
            exact hCfgOk'.addrs6_ok e he
          holdNone := hinv.shadowInv.holdNone }
      sixLen := by rw [hlen]; exact hinv.sixLen
      sixValid := by
        show ∀ e ∈ six1.addresses.val.take six1.len.val, _
        rw [haddr, hlen]; exact hinv.sixValid
      six := hSixCap' }

/-- State-level capacity-aware relation running under the exact existing
`ipNativeEvolvedRfc` across `68..65535`. -/
structure IpNativeCapEvolvedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st
  inv : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

/-- Capacity-aware native evolved IP relation over `ipNativeEvolvedRfc`. -/
def IpNativeCapEvolvedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

/-- Empty-route capacity-aware native IP relation over `ipNativeEvolvedRfc`.
Also records that below the 1280-byte IPv6 minimum MTU no configured IPv6
address is assigned (established at construction and empty-route configure,
and preserved by link-notice MTU reachability). -/
def IpNativeEmptyRoutesCapRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h ∧
    IpNativeEmptyRoutes s ∧
    (c₀.mtu.val < 1280 → assignedFrom s.host.six 0 = [])

theorem IpNativeCapEvolvedAt.runsInit
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st}
    (atSt : IpNativeCapEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
    atSt.runs

theorem IpNativeCapEvolvedAt.hostConfig_eq
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st}
    (atSt : IpNativeCapEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  have hSh := @hostsOfConfig_now c₀ c st.gateway4 e4 e6 st.groups4 st.groups6 six₀
    (withShadowSix s e6).host.six (withShadowQSix st.q s.host.six e6).six
    atSt.cfgBase atSt.inv.shadowInv.six
  have hHeld : st.q.six.held = (shadowQSixOf e6 s.host.six).held := atSt.inv.six.held
  have hDef : st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter := by
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
  unfold Whole.Hosts.now at hSh
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
  rw [atSt.addrs4Eq, hHeld, hDef]
  exact hSh

theorem IpNativeEvolvedAt.toCap
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st}
    (atSt : IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFit : st.q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st :=
  { cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := atSt.runs, inv := atSt.inv.toCap hFit, v6_entries := atSt.v6_entries
    kept := atSt.kept, now_eq := atSt.now_eq, aged := atSt.aged }

theorem IpNativeCapEvolvedAt.toNativeAt
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st}
    (atSt : IpNativeCapEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFit : st.q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st :=
  { cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := atSt.runs, inv := atSt.inv.toNativeInv hFit, v6_entries := atSt.v6_entries
    kept := atSt.kept, now_eq := atSt.now_eq, aged := atSt.aged }

/-- Fitting-state recovery on the public relation: whenever
`(assignedFrom s.host.six 0).length ≤ stackV6Cap s`, `IpNativeEmptyRoutesCapRel`
recovers the original `IpNativeEmptyRoutesRel` verbatim. -/
theorem IpNativeEmptyRoutesCapRel.toEmptyRoutesRel
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hFit : (assignedFrom s.host.six 0).length ≤ stackV6Cap s) :
    IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, hEmpty, _⟩ := rel
  have hAssLen : st.q.six.assigned.length ≤ stackV6Cap s := by
    rw [assigned_configuredOf s.host.six st.q.six atSt.inv.six.configured, List.length_map]
    exact hFit
  exact ⟨⟨c, e4, e6, r4, r6, st, atSt.toNativeAt hAssLen⟩, hEmpty⟩

theorem IpNativeEmptyRoutesCapRel.toEmptyRoutesRel_of_lt_1280
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hLt : c₀.mtu.val < 1280) :
    IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h :=
  rel.toEmptyRoutesRel (by rw [rel.2.2 hLt]; exact Nat.zero_le _)

end CapInvariant


end StackGlue.Poll
