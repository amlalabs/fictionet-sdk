import IpLayer.Effect.Apply6
import IpLayer.Lemmas.Queue.OwedRecheck
import IpLayer.Lemmas.Reconfig.Ipv4
import IpLayer.Lemmas.Reconfig.Revalidated
import IpLayer.Inv.IpInv.Frame

/-! # IP's invariant after `Ip::apply6`

`ipInv_reconfig`: when `Ip::apply6` reconfigures IP from a table `six1` that differs from IP's only
in its marks or the router the link named, the invariant holds for the configuration with the new
IPv6 gateway (`gatewayOf six1`) and addresses (`assignedFrom six1 0`), against the RFC state
`Whole.Reconfigured` leaves: the addresses the link reported unique held, the IPv6 route cache
entries dropped (`strip6`), and the owed messages revalidated. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerReconfig

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The addresses `Ip::apply6` installs are configured ones. -/
theorem mem_assignedFrom {six : Configured6} {k : Nat} {e : Cidr6} (h : e ∈ assignedFrom six k) :
    e ∈ six.addresses.val.take six.len.val := by
  unfold assignedFrom holdFrom at h
  rcases List.mem_append.mp h with h | h <;>
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact List.of_mem_zip (List.mem_of_mem_drop (List.mem_filter.mp hp).1) |>.1

/-- With no configured address, `Ip::apply6` installs none. -/
theorem assignedFrom_nil {six : Configured6} (h : six.len.val = 0) : assignedFrom six 0 = [] := by
  unfold assignedFrom holdFrom placesOf
  simp [h]

/-- The configured entries the link reported unique and deprecated (`dep`) or not are the places
`Host::hold6` installs. -/
theorem held_places : ∀ (dep : Bool) (L : List (Cidr6 × Bool × Bool × Bool)),
    (((L.map fun e => (⟨cidr6Of e.1, e.2.1, e.2.2.1, e.2.2.2⟩ : Whole.SixEntry)).filter
        (fun e => e.assigned && decide (e.deprecated = dep))).map (·.cidr)) =
      ((L.filter (fun e => e.2.1 && decide (e.2.2.1 = dep))).map (·.1)).map cidr6Of
  | _, [] => rfl
  | dep, e :: L => by
    have ih := held_places dep L
    rcases e with ⟨c, a, d, u⟩
    cases a <;> cases d <;> cases dep <;> simp_all

/-- The addresses `rfc/ip`'s host holds after a reconfiguration are those `Ip::apply6` installs:
the preferred ones, then the deprecated ones. -/
theorem assigned_configuredOf (six : Configured6) (v : Whole.Six) (hconf : v.configured = configuredOf six) :
    v.assigned = (assignedFrom six 0).map cidr6Of := by
  unfold Whole.Six.assigned assignedFrom holdFrom
  rw [hconf, List.map_append, List.map_append]
  unfold configuredOf
  simp only [List.drop_zero]
  have h1 := held_places false (placesOf six)
  have h2 := held_places true (placesOf six)
  have e1 : (fun e : Whole.SixEntry => e.assigned && !e.deprecated) =
      (fun e => e.assigned && decide (e.deprecated = false)) := by
    funext e; cases e.deprecated <;> rfl
  have e2 : (fun e : Whole.SixEntry => e.assigned && e.deprecated) =
      (fun e => e.assigned && decide (e.deprecated = true)) := by
    funext e; cases e.deprecated <;> rfl
  rw [e1, e2, h1, h2]

/-- The default router `Ip::apply6` sets is the one `rfc/ip` reads. -/
theorem gatewayOf_eq (six : Configured6) :
    gatewayOf six = if six.gateway = 0#u128 then six.router else six.gateway := by
  unfold gatewayOf
  by_cases h : six.gateway = 0#u128 <;> simp [h]

/-- A frame that the IPv6 check leaves is ready to go with the IPv6 addresses `after` and the router `gateway`. -/
private theorem revalidate_frame6_owed_ok (c : Config) (e4 : List Cidr4) (before after : Addresses6) (g4 : List U32)
    (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (gateway : U128) {packet updated : StackBoundary.Frame}
    (valid : OwedFrameOk c e4 before g4 g6 redir packet) (survives : revalidate_frame6 gateway after false packet = some updated) :
    OwedFrameOk { c with gateway6 := gateway } e4 after g4 g6 redir updated := by
  by_cases family : packet.nextHop.length = 4
  · simp only [revalidate_frame6, family, ↓reduceIte, Option.some.injEq] at survives
    exact survives ▸ owedFrameOk_reconfig4 c gateway e4 before after g4 g6 redir packet (valid.1.family.mp family) valid
  have six := Bool.not_eq_false _ ▸ valid.1.family.not.mp family
  obtain ⟨dst, key, runs⟩ := revalidate_frame6_six { c with gateway6 := gateway } e4 after g4 g6 family (of_decide_eq_true six)
  by_cases held : Whole.SourceHeld6 (hostOf { c with gateway6 := gateway } e4 after g4 g6) packet.bytes
  · obtain ⟨hop, selected, rfl⟩ := Option.map_eq_some_iff.mp (((runs false).1 held).symm.trans survives)
    refine ⟨valid.1.goes6 six hop, fun current currentPaths => ?_⟩
    have route := firstHop6_of_hop6 { c with gateway6 := gateway } e4 after g4 g6 redir current currentPaths (source6 packet.bytes)
        dst
      (trafficClass6 packet.bytes)
    rw [selected] at route
    simpa only [six, ↓reduceIte, key] using route
  · cases ((runs false).2 held).symm.trans survives

theorem ipInv_reconfig (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (six1 : Configured6) (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1) (hvgw : v.gateway = routerOf six1.gateway)
    (hvrt : v.router = routerOf six1.router)
    (now : U64) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (post : Apply6Post mem { s with host := { s.host with six := six1 } } now q.owed s') :
    IpInv mem { c with gateway6 := gatewayOf six1 } e4
      ⟨assignedFrom six1 0, configuredCidrs six1, duplicateCidrs six1⟩ g4 g6 s'
      { q with six := { v with held := v.assigned }, paths := strip6 q.paths,
               owed := IpLayerTop.recheckAll (revalidate_frame6 (gatewayOf six1)
                   ⟨assignedFrom six1 0, configuredCidrs six1, duplicateCidrs six1⟩) q.owed } := by
  obtain ⟨-, shape, addrs, hcount, hmost, hsize, howes⟩ := post
  generalize hV : s'.host.v6 = V at shape addrs
  generalize hN : s'.host.v6_len = N at shape addrs
  generalize hI : s'.host.icmp = I at shape hcount hmost hsize howes
  generalize hC : s'.host.six.changes = C at shape
  subst shape
  dsimp only at addrs hcount hmost hsize howes ⊢
  have paths := pathsInv_strip6 (c := c) (c' := { c with gateway6 := gatewayOf six1 }) rfl rfl hinv.paths
  refine (IpInvFrame.inv_iff mem _ e4 _ g4 g6 _ _).2 fun f => ?_
  rcases f with f | _
  · cases f
    case memLaws => exact hinv.memLaws
    case cfgEq => show { s.host.config with gateway6 := gatewayOf six1 } = _; rw [hinv.cfgEq]
    case loopback => exact hinv.loopback
    case gateway4 => exact hinv.gateway4
    case timeout4 => exact hinv.timeout4
    case timeoutHalf => exact hinv.timeoutHalf
    case cfgOk =>
      have h := hinv.cfgOk
      refine { mtu_ge := ?_, mtu_le := h.mtu_le, hop_limit_pos := h.hop_limit_pos,
               reassembly_timeout_pos := h.reassembly_timeout_pos,
               addrs4_ok := h.addrs4_ok, addrs6_ok := ?_, groups4_ok := h.groups4_ok,
               groups6_ok := h.groups6_ok }
      · show (if assignedFrom six1 0 = [] then 576 else 1280) ≤ c.mtu.val
        split
        · exact (hostOf_mtu4_ge_576 h).1
        · rename_i hne
          have hl : s.host.six.len.val ≠ 0 := fun h0 => hne (assignedFrom_nil (by rw [hlen]; exact h0))
          have := hinv.sixFit.mtu hl
          rw [hinv.cfgEq] at this
          exact this
      · intro e he
        have := mem_assignedFrom he
        rw [haddr, hlen] at this
        exact hinv.sixFit.valid e this
    case pmax =>
      exact
        { payload4 := hinv.pmax.payload4
          payload6 := hinv.pmax.payload6
          mtu6_eq := hinv.pmax.mtu6_eq
          mtu6_floor := hinv.pmax.mtu6_floor
          mtu6_le := hinv.pmax.mtu6_le }
    case addr4 => exact hinv.addr4
    case addr6 => obtain ⟨s6', h1, h2, h3, -⟩ := addrs; exact ⟨s6', h1, h2, h3⟩
    case groups4Len => exact hinv.groups4Len
    case groups4Take => exact hinv.groups4Take
    case groups6Len => exact hinv.groups6Len
    case groups6Take => exact hinv.groups6Take
    case last4 => exact hinv.last4
    case last4Redir => exact hinv.last4Redir
    case redirGateway => exact hinv.redirGateway
    case redirStands => exact fun set => { hinv.redirStands set with }
    case last6 => intro src dst nh h; cases h
    case reasm => exact reasmInv_same4 hinv.reasm rfl
    case reasmV4Ok =>
      exact fun k r hk hv4 redir st hp hru =>
        v4Expirable_reconfig c _ e4 e6 _ g4 g6 redir r (hinv.reasmV4Ok k r hk hv4 redir) st hp hru
    case owed => exact howes
    case icmpCountHalf => show I.count.val + I.count.val ≤ _; rw [hcount]; exact hinv.icmpCountHalf
    case icmpSizeData => show I.size.val = _; rw [hsize]; exact hinv.icmpSizeData
    case owedOk =>
      exact hinv.owedOk.recheck rfl paths
        (fun f there f' made => ⟨revalidate_frame6_begun made, legal_hostOf.mp (hinv.owedOk.legal f there)⟩) fun f there f' made =>
        revalidate_frame6_owed_ok c e4 e6 _ g4 g6 _ _ (hinv.owedOk.ready f there) made
    case limit => exact hinv.limit
    case limit4 => exact hinv.limit4
    case limitLeNow => exact hinv.limitLeNow
    case nowBelowMax => exact hinv.nowBelowMax
    case paths => exact paths
    case ident4Key => exact hinv.ident4Key
    case counts6 => exact hinv.counts6
    case heldNone => exact hinv.heldNone
    case anyIp => exact hinv.anyIp
    case routes4Empty => exact hinv.routes4Empty
    case routes6Empty => exact hinv.routes6Empty
    case noReports => exact hinv.noReports
    case expiry6Min => exact hinv.expiry6Min
    case expiry4Min => exact hinv.expiry4Min
    case agedLe => exact hinv.agedLe
    case slotsFrozen => exact hinv.slotsFrozen
    case ringFrozen => show _ = I.most.val; rw [hmost]; exact hinv.ringFrozen
    case placesFrozen => show I.count.val = _; rw [hcount]; exact hinv.placesFrozen
    case ringPos => exact hinv.ringPos
    case waits => exact (taken_kept (IpLayerTop.recheckAll_bytes revalidate_frame6_bytes)).trans hinv.waits
    case dataRoom => exact hinv.dataRoom
    case reassemblyData4 => exact hinv.reassemblyData4
    case sound => exact hinv.sound
    case v4Live => exact hinv.v4Live
    case pmtu => exact hinv.pmtu
    case pmtu4 => exact hinv.pmtu4
    case acquiring4 => exact hinv.acquiring4
    case sixLen => show six1.len.val ≤ 8; rw [hlen]; exact hinv.sixLen
    case six =>
      exact
        { configured := hconf
          networks := rfl
          duplicates := rfl
          held := assigned_configuredOf six1 v hconf
          held_assigned := rfl
          gateway := hvgw
          router := hvrt
          default := gatewayOf_eq six1 }
    case sixFit =>
      have fit := hinv.sixFit
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ∀ e ∈ six1.addresses.val.take six1.len.val, _
        rw [haddr, hlen]; exact fit.valid
      · show six1.len.val ≤ s.host.address_limits.2.val
        rw [hlen]; exact fit.limit
      · intro s6' hs6'
        obtain ⟨s6x, hx, -, -, hsame⟩ := addrs
        obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
        change mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref V = ok s6' at hs6'
        rw [hx, Result.ok.injEq] at hs6'
        subst hs6'
        show six1.len.val ≤ s6x.length
        rw [hsame s6 hs6, hlen]
        exact fit.arena s6 hs6
      · show six1.len.val ≠ 0 → 1280 ≤ s.host.config.mtu.val
        rw [hlen]; exact fit.mtu
  · exact hinv.holdNone

end IpLayerReconfig
