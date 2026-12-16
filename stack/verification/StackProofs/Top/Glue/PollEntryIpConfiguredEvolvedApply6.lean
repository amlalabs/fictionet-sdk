import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Effect.Apply6Loop
import IpLayer.Lemmas.Reconfig.Inv
import IpLayer.Top.Rfc.NoticeReconfig

/-! Static-route `Ip.apply6` (`apply6_static_spec`) and `IpEvolvedInv`
preservation across IPv6 reconfiguration (`ipEvolvedInv_reconfig_static`) and
link parameter updates (`ipEvolvedInv_link_parameters`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section StaticApply6

variable {R MB : Usize}

/-- Postcondition of `Ip.apply6` with arbitrary installed IPv6 static routes `r6`. -/
structure Apply6StaticPost
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (fs : List StackBoundary.Frame) (s' : StackDriven.IpState R MB) : Prop where
  run : Ip.apply6 (StackEffect.Tx.ipMem R MB) s now = ok s'
  shape : s' = { s with host :=
    { s.host with
      v6 := s'.host.v6
      v6_len := s'.host.v6_len
      config := { s.host.config with gateway6 := gatewayOf s.host.six }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX
      icmp := s'.host.icmp
      six := { s.host.six with changes := s'.host.six.changes } } }
  addresses : ∃ s6',
    (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s'.host.v6 = ok s6' ∧
    s'.host.v6_len.val ≤ s6'.length ∧ s6'.val.take s'.host.v6_len.val = assignedFrom s.host.six 0
  count : s'.host.icmp.count = s.host.icmp.count
  size : s'.host.icmp.size = s.host.icmp.size
  owes : Owes (StackEffect.Tx.ipMem R MB) s'.host.icmp
    (fs.filterMap (revalidate_frame6_static (gatewayOf s.host.six) (assignedFrom s.host.six 0)
      r6 (core.cmp.impls.OrdU64.max now s.host.now)))

/-- Native `Ip.apply6` with arbitrary live IPv6 static routes `r6` under `SixFitBounds`. -/
theorem apply6_static_spec
    (s : StackDriven.IpState R MB) (now : U64) (r6 : List routes.Route6)
    (hlaws : MemLaws (StackEffect.Tx.ipMem R MB))
    (hsmall : s.host.six.len.val ≤ 8) (hfit : SixFitBounds s)
    (hvalid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hr6 : liveRoutes6 s = r6) (anyOff : s.host.config.any_ip = false) (fs : List StackBoundary.Frame)
    (howed : Owes (StackEffect.Tx.ipMem R MB) s.host.icmp fs)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max) :
    ∃ s', Apply6StaticPost s now r6 fs s' := by
  let mem := StackEffect.Tx.ipMem R MB
  have hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s.host.v6.to_slice := rfl
  have harena : s.host.six.len.val ≤ s.host.v6.to_slice.length := by
    simpa [Array.to_slice, Slice.length] using hfit.arena
  have hlens := assignedFrom_length_le s.host.six hsmall
  obtain ⟨v6a, na, s6a, loopA, a1, a2, a3, a4⟩ := hold6_spec mem hlaws false
    ({ s.host with v6_len := 0#usize }) s.host.v6.to_slice hsmall hvalid
    (by show 0 + (holdFrom s.host.six false 0).length ≤ s.host.six.len.val; omega)
    hfit.limit hs6 harena
  dsimp only at a3 a4
  simp only [show ((0#usize : Usize).val) = 0 from rfl, Nat.zero_add, List.take_zero, List.nil_append] at a3 a4
  obtain ⟨v6', n, s6', loopB, r1, r2b, r3b, r4b⟩ := hold6_spec mem hlaws true
    { s.host with v6 := v6a, v6_len := na } s6a hsmall hvalid
    (by show na.val + (holdFrom s.host.six true 0).length ≤ s.host.six.len.val; omega)
    hfit.limit a1 (by rw [a2]; exact harena)
  dsimp only at r3b r4b
  have r2 : s6'.length = s.host.v6.to_slice.length := r2b.trans a2
  have r3 : n.val ≤ s6'.length := by rw [r2, r3b, a3]; omega
  have r4 : s6'.val.take n.val = assignedFrom s.host.six 0 := by rw [r4b, a4]; rfl
  let hA :=
    { s.host with
      v6 := v6', v6_len := n
      config := { s.host.config with gateway6 := gatewayOf s.host.six }
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have hgw : (if s.host.six.gateway != 0#u128 then ok s.host.six.gateway else ok s.host.six.router :
      Result U128) = ok (gatewayOf s.host.six) := by unfold gatewayOf; split <;> rfl
  by_cases hz : s.host.icmp.len = 0#usize
  · have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [howed.frames_len, hz]; rfl)
    subst hfs
    refine ⟨{ s with host := { hA with six := { hA.six with
      changes := core.num.U64.wrapping_add s.host.six.changes 1#u64 } } },
      { run := ?_, shape := rfl, addresses := ⟨s6', r1, r3, r4⟩, count := rfl, size := rfl, owes := howed }⟩
    unfold Ip.apply6; rw [loopA, bind_ok, loopB, bind_ok]
    simp only [bind_ok, hgw, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift]; rfl
  · have htab : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref hA.routes6 = ok hA.routes6.to_slice := rfl
    obtain ⟨updated, hR⟩ := revalidate_owed6_static_spec mem hlaws hA now s6' hA.routes6.to_slice r1 r3 htab
      anyOff fs howed hcnt
    have hr6A : hA.routes6.to_slice.val.take hA.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, hA, liveRoutes6] using hr6
    refine ⟨{ s with host := { updated with six := { updated.six with
      changes := core.num.U64.wrapping_add s.host.six.changes 1#u64 } } },
      { run := ?_, shape := ?_, addresses := ?_, count := hR.count_eq, size := hR.size_eq, owes := ?_ }⟩
    · unfold Ip.apply6; rw [loopA, bind_ok, loopB, bind_ok]
      have hz' : (s.host.icmp.len != 0#usize) = true := by simpa using hz
      simp only [bind_ok, hgw, hz', ↓reduceIte, lift]
      rw [hR.revalidate_eq, bind_ok]
      have h6 : updated.six = s.host.six := by rw [hR.icmp_only]
      rw [h6]
    · have hu := hR.icmp_only; generalize updated.icmp = ic at hu; subst hu; rfl
    · have hu := hR.icmp_only
      refine ⟨s6', ?_, ?_, ?_⟩
      · show mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref updated.v6 = ok s6'; rw [hu]; exact r1
      · show updated.v6_len.val ≤ s6'.length; rw [hu]; exact r3
      · show s6'.val.take updated.v6_len.val = _; rw [hu]; exact r4
    · have ho := hR.owes; rw [r4, hr6A] at ho; exact ho

/-- `IpEvolvedInv` after `Ip.apply6` with arbitrary live IPv6 static routes `r6`. -/
theorem ipEvolvedInv_reconfig_static
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (six1 : Configured6) (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hfit : SixFitBounds { s with host := { s.host with six := six1 } })
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (now : U64) {s' : StackDriven.IpState R MB}
    (post : Apply6StaticPost { s with host := { s.host with six := six1 } } now r6 q.owed s') :
    IpEvolvedInv { c with gateway6 := gatewayOf six1 } e4 (assignedFrom six1 0) r4 r6 g4 g6 s'
      { q with
        six := { v with held := v.assigned }
        paths := strip6 q.paths
        owed := q.owed.filterMap (revalidate_frame6_static (gatewayOf six1) (assignedFrom six1 0)
          r6 (core.cmp.impls.OrdU64.max now s.host.now)) } := by
  obtain ⟨-, shape, addrs, hcount, hsize, howes⟩ := post
  generalize hV : s'.host.v6 = V at shape addrs
  generalize hN : s'.host.v6_len = N at shape addrs
  generalize hI : s'.host.icmp = I at shape hcount hsize howes
  generalize hC : s'.host.six.changes = C at shape
  subst shape
  dsimp only at addrs hcount hsize howes ⊢
  have hMtuGe : (if assignedFrom six1 0 = [] then 576 else 1280) ≤ c.mtu.val := by
    split
    · exact (hostOf_mtu4_ge_576 hinv.cfgOk).1
    · rename_i hne
      have hl : six1.len.val ≠ 0 := fun h0 => hne (assignedFrom_nil h0)
      have := hfit.mtu hl; rw [hinv.cfgEq] at this; exact this
  have hCfgOk' : ConfigOk { c with gateway6 := gatewayOf six1 } e4 (assignedFrom six1 0) g4 g6 :=
    { mtu_ge := hMtuGe, mtu_le := hinv.cfgOk.mtu_le, hop_limit_pos := hinv.cfgOk.hop_limit_pos,
      reassembly_timeout_pos := hinv.cfgOk.reassembly_timeout_pos, any_ip_off := hinv.cfgOk.any_ip_off,
      addrs4_ok := hinv.cfgOk.addrs4_ok,
      addrs6_ok := fun e he => by have := mem_assignedFrom he; rw [haddr, hlen] at this; exact hinv.sixValid e this,
      groups4_ok := hinv.cfgOk.groups4_ok, groups6_ok := hinv.cfgOk.groups6_ok }
  have hOwedWire' : ∀ f ∈ q.owed.filterMap (revalidate_frame6_static (gatewayOf six1)
      (assignedFrom six1 0) r6 (core.cmp.impls.OrdU64.max now s.host.now)),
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
                (assignedFrom six1 0) ⟨BitVec.ofNat 128 (v6Dst a.bytes)⟩ with
            | none => simp only [hhop, Option.map_none, reduceCtorEq] at hSurv
            | some hop => simp only [hhop, Option.map_some, Option.some.injEq] at hSurv; rw [← hSurv]; exact ⟨rfl, rfl⟩
          · cases hSurv
        · cases hSurv
    rw [hbt.1, hbt.2]; exact hinv.owedWire a ha
  have hSix' : SixRel { six1 with changes := C } (assignedFrom six1 0) (gatewayOf six1) { v with held := v.assigned } :=
    { configured := hconf, held := assigned_configuredOf six1 v hconf, held_assigned := rfl,
      gateway := hvgw, router := hvrt, default := gatewayOf_eq six1 }
  exact {
    memLaws := hinv.memLaws, cfgEq := by show { s.host.config with gateway6 := gatewayOf six1 } = _; rw [hinv.cfgEq]
    cfgOk := hCfgOk'
    pmax :=
      { payload4 := hinv.pmax.payload4
        payload6 := hinv.pmax.payload6
        mtu6_eq := hinv.pmax.mtu6_eq
        mtu6_floor := hinv.pmax.mtu6_floor
        mtu6_le := hinv.pmax.mtu6_le }
    addr4 := hinv.addr4, addr6 := addrs
    groups4Len := hinv.groups4Len, groups4Take := hinv.groups4Take
    groups6Len := hinv.groups6Len, groups6Take := hinv.groups6Take
    last4 := hinv.last4, last4Redir := hinv.last4Redir, redirGateway := hinv.redirGateway
    routeCache := ⟨hinv.routeCache.last4_empty, fun _ _ _ h => by cases h⟩
    reasm := by
      obtain ⟨rCfg, hTo, hR⟩ := hinv.reasm
      exact ⟨rCfg, fun k => by rw [hTo]; cases k <;> rfl, hR⟩
    owed := howes, icmpCountHalf := by rw [hcount]; exact hinv.icmpCountHalf
    icmpSizeMtu := by rw [hsize]; exact hinv.icmpSizeMtu
    icmpSizeMax := by rw [hsize]; exact hinv.icmpSizeMax
    owedWire := hOwedWire'
    limit := hinv.limit, limit4 := hinv.limit4, limitLeNow := hinv.limitLeNow, nowBelowMax := hinv.nowBelowMax
    paths := .strip6 (c := c) (c' := { c with gateway6 := gatewayOf six1 }) rfl rfl hinv.paths
    ident4Valid := hinv.ident4Valid, ident4Clock := hinv.ident4Clock
    ident4Deadline := hinv.ident4Deadline, sent4Ids := hinv.sent4Ids, heldNone := hinv.heldNone
    anyIpOff := hinv.anyIpOff
    routes4Len := hinv.routes4Len, routes4Take := hinv.routes4Take
    routes6Len := hinv.routes6Len, routes6Take := hinv.routes6Take
    expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min, agedLe := hinv.agedLe
    slotsFrozen := hinv.slotsFrozen, ringFrozen := by show q.ring = I.count.val; rw [hcount]; exact hinv.ringFrozen
    dataRoom := hinv.dataRoom, reassemblyData4 := hinv.reassemblyData4
    sound := hinv.sound, v4Live := hinv.v4Live
    pmtu := by
      obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hinv.pmtu
      exact ⟨e6s, v6, hcnt, by simpa [strip6] using hpth, hok⟩
    pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4
    sixLen := by rw [hlen]; exact hinv.sixLen, six := .of_sixRel_held hSix' (by
      have held := assignedFrom_length_le six1 (by rw [hlen]; exact hinv.sixLen)
      have room : six1.len.val ≤ s.host.address_limits.2.val := hfit.limit
      have arena : six1.len.val ≤ 4 := hfit.arena
      rw [assignedFrom, List.length_append]
      refine Nat.le_min.mpr ⟨by omega, ?_⟩
      change _ ≤ s.host.address_limits.2.val
      omega)
    sixValid := by show ∀ e ∈ six1.addresses.val.take six1.len.val, _; rw [haddr, hlen]; exact hinv.sixValid
    holdNone := hinv.holdNone }

/-- `any_ip` is off on the host of the invariant. -/
theorem IpEvolvedInv.anyOff
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : s.host.config.any_ip = false :=
  (congrArg Config.any_ip hinv.cfgEq).trans hinv.anyIpOff

/-- Native `Host.link_parameters` on `IpEvolvedInv`. -/
theorem ipEvolvedInv_link_parameters
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (p : fictionet_interface_packets.LinkParameters) :
    let seen := RfcFormIpReading.ipLinkParametersOf p
    let q' := { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 seen }
    ∃ host,
      Host.link_parameters (StackEffect.Tx.ipMem R MB) s.host p = ok host ∧
      host.now = s.host.now ∧ host.six = s.host.six ∧
      host.address_limits = s.host.address_limits ∧ host.config = s.host.config ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host } q' := by
  intro seen q'
  obtain ⟨lo, hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec (StackEffect.Tx.ipMem R MB) s.host p
    (by rw [hinv.cfgEq]; exact lo) (by rw [hinv.cfgEq]; exact hi)
  have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' := rfl
  by_cases valid : 1280 ≤ p.link_mtu.val
  · obtain ⟨mtu, payload, shape⟩ := ite_eq_left valid ▸ fields
    rw [hinv.cfgEq] at mtu
    have current : (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = host.link_mtu6.val := by
      simp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6, linkMtuAfter, seen,
        RfcFormIpReading.ipLinkParametersOf, hostOf_mtu6, valid, ↓reduceIte, Option.getD_some, mtu, Nat.min_comm]
    have nonzero : host.link_mtu6 ≠ 0#u32 := by
      intro eq; rw [eq] at mtu; have z : (0#u32 : U32).val = 0 := rfl; rw [z] at mtu; omega
    have limit : host.payload_max.2.val = min ((q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := by
      rw [current, payload, mtu]; omega
    have bound : min c.mtu.val 1280 ≤ (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ∧
        (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val := by rw [current, mtu]; omega
    refine ⟨host, run, by rw [shape], by rw [shape], by rw [shape], by rw [shape], hStep, ?_⟩
    rw [shape]
    exact { hinv with
      pmax :=
        { payload4 := hinv.pmax.payload4
          payload6 := limit
          mtu6_eq := by
            change (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 =
              if host.link_mtu6 = 0#u32 then s.host.config.mtu.val else host.link_mtu6.val
            rw [ite_eq_right nonzero]; exact current
          mtu6_floor := bound.1
          mtu6_le := bound.2 }
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩ }
  · have same : host = s.host := by simpa only [ite_eq_right valid] using fields
    subst host
    have unchanged : q' = q := by
      simp only [q', linkMtuAfter, seen, RfcFormIpReading.ipLinkParametersOf, ite_eq_right valid]
    exact ⟨s.host, run, rfl, rfl, rfl, rfl, hStep, unchanged.symm ▸ hinv⟩

end StaticApply6

#print axioms apply6_static_spec
#print axioms ipEvolvedInv_reconfig_static
#print axioms ipEvolvedInv_link_parameters

end StackGlue.Poll
