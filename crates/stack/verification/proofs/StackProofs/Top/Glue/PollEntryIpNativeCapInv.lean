import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6

/-! # `Ip.apply6` when the assigned IPv6 addresses exceed the native capacity

The host holds the assigned addresses cut at its capacity, the preferred before the
deprecated, and the RFC state holds the same ones. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Native `Ip.apply6` on the native invariant. The held addresses are the
assigned ones cut at the native capacity; IPv6 route cache entries go, and the
owed ICMPv6 frames are checked against the new addresses. The IPv4 Redirect and
the static routes stay. -/
theorem IpNativeEvolvedInv.reconfig_static {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q)
    (six1 : Configured6) (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hMtuOk : installedAssigned6 s six1 ≠ [] → 1280 ≤ c.mtu.val)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (now : U64) {s' : StackDriven.IpState im}
    (post : Apply6StaticTruncPost { s with host := { s.host with six := six1 } } now r6 q.owed s') :
    let e6' : Addresses6 := ⟨installedAssigned6 s six1, configuredCidrs six1, duplicateCidrs six1⟩
    redirOf s'.host = redirOf s.host ∧ assignedFrom s'.host.six 0 = assignedFrom six1 0 ∧
    IpNativeEvolvedInv { c with gateway6 := gatewayOf six1 } e4 e6' r4 r6 g4 g6 s'
      { q with
        six := { v with held := v.assigned.take (stackV6Cap s) }
        paths := strip6 q.paths
        owed := recheckAll ((ipAdmissionView s'.host).recheck .V6
          (core.cmp.impls.OrdU64.max now s.host.now)) q.owed } := by
  intro e6'
  generalize hCheck : (ipAdmissionView s'.host).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now) = check
  have hKeeps : ∀ {begun} a f, check begun a = some f → f.bytes = a.bytes ∧ f.tos = a.tos := fun a f kept =>
    IpAdmissionView.recheck_six_keeps (hCheck ▸ kept)
  have howes : Owes (ipMem im) s'.host.icmp (recheckAll check q.owed) := hCheck ▸ post.owes
  clear hCheck
  obtain ⟨-, shape, addrs, hcount, hmost, hsize, -, -⟩ := post
  generalize hV : s'.host.v6 = V at shape addrs
  generalize hN : s'.host.v6_len = N at shape addrs
  generalize hI : s'.host.icmp = I at shape hcount hmost hsize howes
  generalize hC : s'.host.six.changes = C at shape
  subst shape
  dsimp only at addrs hcount hmost hsize howes ⊢
  have hInstEq : installedAssigned6 { s with host := { s.host with six := six1 } } six1 = e6'.held := rfl
  rw [hInstEq] at addrs
  have hCfgEq : s.host.config = c := inv.cfgEq
  have hCfgOk' : RoutedConfigOk { c with gateway6 := gatewayOf six1 } e4 e6' g4 g6 :=
    { inv.cfgOk with
      mtu_ge := by
        show (if e6'.held = [] then 68 else 1280) ≤ c.mtu.val
        split
        · exact (nativeConfigOk_mtu4_ge_68 inv.cfgOk).1
        · rename_i hne; exact hMtuOk hne
      addrs6_ok := fun e he => by
        have hm := mem_installedAssigned6 he
        rw [haddr, hlen] at hm
        exact inv.sixValid e hm }
  have hOwedWire' : ∀ f ∈ recheckAll check q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
    IpLayerSend.OwedHeader f.bytes := by
    intro f hf
    obtain ⟨_, a, ha, -, hSurv⟩ := recheckAll_mem hf
    have hbt := hKeeps a f hSurv
    rw [hbt.1, hbt.2]; exact inv.owedWire a ha
  have hHeld : v.assigned.take (stackV6Cap s) = e6'.held.map cidr6Of := by
    rw [assigned_configuredOf six1 v hconf, ← List.map_take]; rfl
  obtain ⟨s6', hRef6, hLe6, -, hTake6⟩ := addrs
  refine ⟨rfl, rfl, ?_⟩
  exact
    { inv with
      cfgEq := by
        show { s.host.config with gateway6 := gatewayOf six1 } = _
        rw [hCfgEq]
      cfgOk := hCfgOk'
      pmax := { inv.pmax with }
      addr6 := ⟨s6', hRef6, hLe6, hTake6⟩
      redirGateway := fun set => { inv.redirGateway set with }
      routeCache := ⟨inv.routeCache.last4_empty, fun _ _ _ h => by cases h⟩
      owed := howes
      icmpCountHalf := by
        show I.count.val + I.count.val ≤ Usize.max; rw [hcount]; exact inv.icmpCountHalf
      icmpSizeData := by show I.size.val = _; rw [hsize]; exact inv.icmpSizeData
      owedWire := hOwedWire'
      paths := .strip6 (c := c) (c' := { c with gateway6 := gatewayOf six1 }) rfl rfl inv.paths
      ringFrozen := by show q.ring = I.most.val; rw [hmost]; exact inv.ringFrozen
      placesFrozen := by show I.count.val = _; rw [hcount]; exact inv.placesFrozen
      waits := (IpLayerQueue.taken_kept (IpLayerTop.recheckAll_bytes (check := check) fun _ a f kept => (hKeeps a f kept).1)).trans inv.waits
      sixLen := by rw [hlen]; exact inv.sixLen
      sixValid := by
        show ∀ e ∈ six1.addresses.val.take six1.len.val, _
        rw [haddr, hlen]; exact inv.sixValid
      six :=
        { configured := hconf, networks := rfl, duplicates := rfl, held := hHeld, held_assigned := rfl
          gateway := hvgw, router := hvrt, default := gatewayOf_eq six1 } }

/-- A host with an IPv6 address installed is on a link of 1280 octets or more. -/
theorem IpNativeEvolvedInv.mtu_of_installed {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q)
    (some_ : installedAssigned6 s s.host.six ≠ []) : 1280 ≤ c.mtu.val := by
  have least := inv.cfgOk.mtu_ge
  have ne : e6.held ≠ [] := fun none => some_ (by
    have h : (installedAssigned6 s s.host.six).map cidr6Of = [] := by
      rw [installedAssigned6, List.map_take, ← assigned_configuredOf _ _ inv.six.configured, stackV6Cap,
        ← inv.six.held_assigned, inv.six.held, none, List.map_nil]
    exact List.map_eq_nil_iff.mp h)
  rwa [ite_eq_right ne] at least

end StackGlue.Poll
