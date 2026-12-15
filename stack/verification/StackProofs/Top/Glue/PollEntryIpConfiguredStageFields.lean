import StackProofs.Top.Glue.PollEntryIpConfigure6StaticOwed

/-! Per-stage auxiliary `Host`/`Ip` field preservation across all 6 native
`applyIpRoutesCall` operations (Lane 33, Slice 1a).

Exports `IpConfigAuxPreserved` (all untouched `Config`, multicast-group,
ICMP-limiter/ring-geometry, IPv4-ident, IPv6-PMTU, limit, and `six.router`
fields), `configure6_preserves_aux_and_caches`, `applyIpRoutesCall_preserves_aux`,
and `applyIpRoutesCall_ipConfigRel_and_aux` (reusing
`applyIpRoutesCall_ipRoutesStep_unconditional`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section AuxPreservation

variable {R MB : Usize}

/-- All fields of `StackDriven.IpState` untouched across every stage of
`applyIpRoutesCall` and `Stack.configure`. -/
structure IpConfigAuxPreserved (a b : StackDriven.IpState R MB) : Prop where
  stable : IpConfigStable a b
  mtuEq : b.host.config.mtu = a.host.config.mtu
  hopLimitEq : b.host.config.hop_limit = a.host.config.hop_limit
  reasmTimeoutEq : b.host.config.reassembly_timeout_ms = a.host.config.reassembly_timeout_ms
  pmtuExpiryEq : b.host.config.path_mtu_expiry_ms = a.host.config.path_mtu_expiry_ms
  loopbackEq : b.host.config.loopback = a.host.config.loopback
  anyIpEq : b.host.config.any_ip = a.host.config.any_ip
  groups4Eq : b.host.groups4 = a.host.groups4
  groups4LenEq : b.host.groups4_len = a.host.groups4_len
  groups6Eq : b.host.groups6 = a.host.groups6
  groups6LenEq : b.host.groups6_len = a.host.groups6_len
  limitEq : b.host.limit = a.host.limit
  limit4Eq : b.host.limit4 = a.host.limit4
  ident4Eq : b.host.ident4 = a.host.ident4
  ident4WakeEq : b.host.ident4_wake = a.host.ident4_wake
  pmtu6Eq : b.host.pmtu6 = a.host.pmtu6
  pathMtuEntriesEq : b.host.path_mtu_entries = a.host.path_mtu_entries
  hasPmtu6Eq : b.host.has_pmtu6 = a.host.has_pmtu6
  linkMtu6Eq : b.host.link_mtu6 = a.host.link_mtu6
  addressLimitsEq : b.host.address_limits = a.host.address_limits
  routeLimitsEq : b.host.route_limits = a.host.route_limits
  icmpCountEq : b.host.icmp.count = a.host.icmp.count
  icmpSizeEq : b.host.icmp.size = a.host.icmp.size
  icmpStartEq : b.host.icmp.start = a.host.icmp.start
  sixRouterEq : b.host.six.router = a.host.six.router

theorem IpConfigAuxPreserved.refl (a : StackDriven.IpState R MB) :
    IpConfigAuxPreserved a a :=
  ⟨.refl a, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IpConfigAuxPreserved.trans {a b c : StackDriven.IpState R MB}
    (h1 : IpConfigAuxPreserved a b) (h2 : IpConfigAuxPreserved b c) :
    IpConfigAuxPreserved a c :=
  ⟨h1.stable.trans h2.stable,
    h2.mtuEq.trans h1.mtuEq, h2.hopLimitEq.trans h1.hopLimitEq,
    h2.reasmTimeoutEq.trans h1.reasmTimeoutEq, h2.pmtuExpiryEq.trans h1.pmtuExpiryEq,
    h2.loopbackEq.trans h1.loopbackEq, h2.anyIpEq.trans h1.anyIpEq,
    h2.groups4Eq.trans h1.groups4Eq, h2.groups4LenEq.trans h1.groups4LenEq,
    h2.groups6Eq.trans h1.groups6Eq, h2.groups6LenEq.trans h1.groups6LenEq,
    h2.limitEq.trans h1.limitEq, h2.limit4Eq.trans h1.limit4Eq,
    h2.ident4Eq.trans h1.ident4Eq, h2.ident4WakeEq.trans h1.ident4WakeEq,
    h2.pmtu6Eq.trans h1.pmtu6Eq, h2.pathMtuEntriesEq.trans h1.pathMtuEntriesEq,
    h2.hasPmtu6Eq.trans h1.hasPmtu6Eq, h2.linkMtu6Eq.trans h1.linkMtu6Eq,
    h2.addressLimitsEq.trans h1.addressLimitsEq, h2.routeLimitsEq.trans h1.routeLimitsEq,
    h2.icmpCountEq.trans h1.icmpCountEq, h2.icmpSizeEq.trans h1.icmpSizeEq,
    h2.icmpStartEq.trans h1.icmpStartEq, h2.sixRouterEq.trans h1.sixRouterEq⟩

theorem IpConfigAuxPreserved.configEq_of_gateways {a b : StackDriven.IpState R MB}
    (h : IpConfigAuxPreserved a b) :
    b.host.config =
      { a.host.config with gateway4 := b.host.config.gateway4, gateway6 := b.host.config.gateway6 } := by
  have h1 := h.hopLimitEq; have h2 := h.mtuEq; have h3 := h.pmtuExpiryEq
  have h4 := h.reasmTimeoutEq; have h5 := h.anyIpEq; have h6 := h.loopbackEq
  cases ha : a.host.config; cases hb : b.host.config
  simp only [ha, hb] at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6; rfl

theorem IpConfigAuxPreserved.hostMtu6Eq {a b : StackDriven.IpState R MB}
    (h : IpConfigAuxPreserved a b) :
    IpLayerPmtu.hostMtu6 b.host = IpLayerPmtu.hostMtu6 a.host := by
  simp only [IpLayerPmtu.hostMtu6, h.mtuEq, h.linkMtu6Eq]

theorem add4_preserves_aux {ip : StackDriven.IpState R MB} {host' : StackHost R MB}
    {cidr : Cidr4} {added : Bool}
    (hrun : Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (added, host')) :
    IpConfigAuxPreserved ip { ip with host := host' } := by
  rw [IpEffect.add4_eq] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  change ite _ _ _ = _ at hrun
  split at hrun
  · obtain ⟨-, hEq⟩ := Prod.mk.inj (Result.ok_injective hrun)
    rw [← hEq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨-, hEq⟩ := Prod.mk.inj (Result.ok_injective hrun)
      rw [← hEq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨-, hEq⟩ := Prod.mk.inj (Result.ok_injective hrun)
      rw [← hEq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private structure HostAuxCaches (a b : StackHost R MB) : Prop where
  configEq : b.config = a.config
  nowEq : b.now = a.now
  acqEq : b.acquiring4 = a.acquiring4
  groups4Eq : b.groups4 = a.groups4
  groups4LenEq : b.groups4_len = a.groups4_len
  groups6Eq : b.groups6 = a.groups6
  groups6LenEq : b.groups6_len = a.groups6_len
  limitEq : b.limit = a.limit
  limit4Eq : b.limit4 = a.limit4
  ident4Eq : b.ident4 = a.ident4
  ident4WakeEq : b.ident4_wake = a.ident4_wake
  pmtu6Eq : b.pmtu6 = a.pmtu6
  pathMtuEntriesEq : b.path_mtu_entries = a.path_mtu_entries
  hasPmtu6Eq : b.has_pmtu6 = a.has_pmtu6
  linkMtu6Eq : b.link_mtu6 = a.link_mtu6
  addressLimitsEq : b.address_limits = a.address_limits
  routeLimitsEq : b.route_limits = a.route_limits
  icmpEq : b.icmp = a.icmp
  sixEq : b.six = a.six
  redirect4SetEq : b.redirect4_set = a.redirect4_set
  redirect4GwEq : b.redirect4_gw = a.redirect4_gw
  last4Eq : b.last4 = a.last4
  hasPmtu4Eq : b.has_pmtu4 = a.has_pmtu4
  pmtu4Eq : b.pmtu4 = a.pmtu4
  payloadMaxEq : b.payload_max = a.payload_max

private theorem HostAuxCaches.refl (a : StackHost R MB) : HostAuxCaches a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem HostAuxCaches.trans {a b c : StackHost R MB}
    (h1 : HostAuxCaches a b) (h2 : HostAuxCaches b c) : HostAuxCaches a c :=
  ⟨h2.configEq.trans h1.configEq, h2.nowEq.trans h1.nowEq, h2.acqEq.trans h1.acqEq,
    h2.groups4Eq.trans h1.groups4Eq, h2.groups4LenEq.trans h1.groups4LenEq,
    h2.groups6Eq.trans h1.groups6Eq, h2.groups6LenEq.trans h1.groups6LenEq,
    h2.limitEq.trans h1.limitEq, h2.limit4Eq.trans h1.limit4Eq,
    h2.ident4Eq.trans h1.ident4Eq, h2.ident4WakeEq.trans h1.ident4WakeEq,
    h2.pmtu6Eq.trans h1.pmtu6Eq, h2.pathMtuEntriesEq.trans h1.pathMtuEntriesEq,
    h2.hasPmtu6Eq.trans h1.hasPmtu6Eq, h2.linkMtu6Eq.trans h1.linkMtu6Eq,
    h2.addressLimitsEq.trans h1.addressLimitsEq, h2.routeLimitsEq.trans h1.routeLimitsEq,
    h2.icmpEq.trans h1.icmpEq, h2.sixEq.trans h1.sixEq,
    h2.redirect4SetEq.trans h1.redirect4SetEq, h2.redirect4GwEq.trans h1.redirect4GwEq,
    h2.last4Eq.trans h1.last4Eq, h2.hasPmtu4Eq.trans h1.hasPmtu4Eq,
    h2.pmtu4Eq.trans h1.pmtu4Eq, h2.payloadMaxEq.trans h1.payloadMaxEq⟩

private theorem add6_preserves_aux_caches {h h1 : StackHost R MB} {c : Cidr6} {added : Bool}
    (hv6 : h.v6_len.val ≤ 4)
    (run : Host.add6 (StackEffect.Tx.ipMem R MB) h c = ok (added, h1)) :
    HostAuxCaches h h1 ∧ h1.v6_len.val ≤ 4 := by
  unfold Host.add6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨valid, _, run⟩ := Library.bind_ok_inv run
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨.refl h, hv6⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨sl, _⟩, hsl, run⟩ := Library.bind_ok_inv run
    have hslLen : sl.length = 4 := by
      have : sl = h.v6.to_slice := by
        unfold Array.Insts.CoreConvertAsMutSlice.as_mut at hsl
        exact (Prod.mk.inj (Result.ok_injective hsl)).1.symm
      rw [this]; simp [Array.to_slice, Slice.length]
    rcases hal : h.address_limits with ⟨lim4, lim6⟩
    simp only [hal] at run
    change ite _ _ _ = _ at run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hal.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hv6⟩
    · rename_i hnot
      have hlt : h.v6_len.val < 4 := by
        have h1 : ¬ (h.v6_len >= Slice.len sl) := fun hc => hnot (by simp [hc])
        scalar_tac
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨i2, hi2, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have hi2v : i2.val = h.v6_len.val + 1 := by
        obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
          (Usize.add_spec (x := h.v6_len) (y := 1#usize) (by scalar_tac))
        have := Result.ok_injective (hi2.symm.trans hv)
        subst this; simpa using hvv
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hal.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by show i2.val ≤ 4; omega⟩

private def unpackHold6Aux
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize ×
      U64 × U64 × U64 × Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Array Cidr6 8#usize × Usize × Array Bool 8#usize × Array Bool 8#usize × U128 × U128 × U64 ×
      Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) : StackHost R MB :=
  match t with
  | (c, t, i, t1, i1, p, t2, l, l1, i2, p1, i3, i4, i5, i6, i7, t3, t4, i8,
     i9, i10, i11, b, i12, i13, i14, a, a1, t5, p2, b1, b2, i15, i16, i17, a2,
     i18, a3, a4, i19, i20, i21, a5, t6, p3, p4) =>
    { config := c, v4 := t, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
      limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
      routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
      routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
      redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
      groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
      has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
      six := Configured6.mk a2 i18 a3 a4 i19 i20 i21,
      acquiring4 := a5, pmtu4 := t6, address_limits := p3, route_limits := p4 }

private theorem hold6_preserves_aux_caches {host host' : StackHost R MB} {dep : Bool}
    (hv6 : host.v6_len.val ≤ 4)
    (run : Host.hold6 (StackEffect.Tx.ipMem R MB) host dep = ok host') :
    HostAuxCaches host host' ∧ host'.v6_len.val ≤ 4 := by
  unfold Host.hold6 at run
  obtain ⟨t, hl, run⟩ := Library.bind_ok_inv run
  have hh : host' = unpackHold6Aux t := by cases t; exact (Result.ok_injective run).symm
  rw [hh]
  have hMain : ∀ (h : StackHost R MB) i res,
      Host.hold6_loop (StackEffect.Tx.ipMem R MB) h dep i = ok res →
      h.v6_len.val ≤ 4 →
      HostAuxCaches h (unpackHold6Aux res) ∧ (unpackHold6Aux res).v6_len.val ≤ 4 := by
    refine Host.hold6_loop.fixpoint_induct (StackEffect.Tx.ipMem R MB) dep
      (motive := fun f => ∀ (h : StackHost R MB) i res, f h i = ok res → h.v6_len.val ≤ 4 →
        HostAuxCaches h (unpackHold6Aux res) ∧ (unpackHold6Aux res).v6_len.val ≤ 4)
      (Loop.answers_admissible2 _) ?_
    intro rec ih h i res hloop hv6h
    dsimp only at hloop
    split at hloop
    · obtain ⟨_, _, hloop⟩ := Library.bind_ok_inv hloop
      obtain ⟨_, _, hloop⟩ := Library.bind_ok_inv hloop
      obtain ⟨h1, hs1, hloop⟩ := Library.bind_ok_inv hloop
      obtain ⟨i1, _, hloop⟩ := Library.bind_ok_inv hloop
      have kh1 : HostAuxCaches h h1 ∧ h1.v6_len.val ≤ 4 := by
        split at hs1
        · obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
          obtain ⟨⟨_, h2⟩, hadd6, hs1⟩ := Library.bind_ok_inv hs1
          cases Result.ok_injective hs1
          exact add6_preserves_aux_caches hv6h hadd6
        · cases Result.ok_injective hs1
          exact ⟨.refl h, hv6h⟩
      obtain ⟨k2, hv62⟩ := ih h1 i1 res hloop kh1.2
      exact ⟨kh1.1.trans k2, hv62⟩
    · cases Result.ok_injective hloop
      exact ⟨.refl h, hv6h⟩
  exact hMain host 0#usize t hl hv6

/-- Exact auxiliary-field and cleared-cache preservation across `Ip.configure6`
(unconditional on `routes6_len` and `icmp.len`). -/
theorem configure6_preserves_aux_and_caches {floor : Nat} {ip ip' : StackDriven.IpState R MB}
    (hb : IpLiveBounds ip floor)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    {now : U64} {addrs6 : Slice Cidr6} {router6 : U128}
    (hrun : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip now addrs6 router6 = ok ip') :
    IpConfigAuxPreserved ip ip' ∧
    ip'.host.redirect4_set = ip.host.redirect4_set ∧
    ip'.host.redirect4_gw = ip.host.redirect4_gw ∧
    ip'.host.last4 = ip.host.last4 ∧
    ip'.host.has_pmtu4 = ip.host.has_pmtu4 ∧
    ip'.host.pmtu4 = ip.host.pmtu4 ∧
    ip'.host.payload_max = ip.host.payload_max := by
  obtain ⟨ip1, h1, _, _, _, _, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    apply_configure6_exact_static hb howed now addrs6 router6
  have hIpEq : ip' = ip1 := Result.ok_injective (hrun.symm.trans h1)
  have hRouterEq : ip'.host.six.router = ip.host.six.router := by rw [hIpEq]; exact hrt
  unfold Ip.configure6 at hrun
  obtain ⟨⟨six1, at_⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  unfold Ip.apply6 at hrun
  let six2 : Configured6 := { six1 with len := at_, gateway := router6 }
  set h0 : StackHost R MB := { ip.host with v6_len := 0#usize, six := six2 }
  obtain ⟨h1', hh0, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨h2', hh1, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨gw, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨h3', hh2, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨ch, _, hrun⟩ := Library.bind_ok_inv hrun
  cases Result.ok_injective hrun
  obtain ⟨k0, hv60⟩ := hold6_preserves_aux_caches (host := h0) (Nat.zero_le 4) hh0
  obtain ⟨k1, hv61⟩ := hold6_preserves_aux_caches hv60 hh1
  have k01 : HostAuxCaches h0 h2' := k0.trans k1
  let cfgA : Config := { h2'.config with gateway6 := gw }
  set hA : StackHost R MB :=
    { h2' with config := cfgA, last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have hk3 : HostAuxCaches hA { h3' with icmp := hA.icmp } ∧
      h3'.icmp.count = hA.icmp.count ∧ h3'.icmp.size = hA.icmp.size ∧
      h3'.icmp.start = hA.icmp.start := by
    split at hh2
    · have howA : Owes (StackEffect.Tx.ipMem R MB) hA.icmp fs := by
        show Owes (StackEffect.Tx.ipMem R MB) h2'.icmp fs
        rw [k01.icmpEq]; exact howed
      have hcntA : hA.icmp.count.val + hA.icmp.count.val ≤ Usize.max := by
        show h2'.icmp.count.val + h2'.icmp.count.val ≤ Usize.max
        rw [k01.icmpEq]; exact hb.icmpCountHalf
      obtain ⟨updated, hRev⟩ := revalidate_owed6_static_spec (StackEffect.Tx.ipMem R MB)
        hb.memLaws hA now hA.v6.to_slice hA.routes6.to_slice rfl
        (by simpa [Array.to_slice, Slice.length, hA] using hv61) rfl fs howA hcntA
      have hEq : h3' = updated := Result.ok_injective (hh2.symm.trans hRev.revalidate_eq)
      subst h3'
      have hBack : ({ updated with icmp := hA.icmp } : StackHost R MB) = hA := by
        rw [hRev.icmp_only]
      exact ⟨by rw [hBack]; exact .refl hA, hRev.count_eq, hRev.size_eq, hRev.start_eq⟩
    · have hEq : h3' = hA := (Result.ok_injective hh2).symm
      rw [hEq]
      exact ⟨.refl hA, rfl, rfl, rfl⟩
  obtain ⟨k3, hcnt3, hsz3, hst3⟩ := hk3
  have hCfg3 : h3'.config = hA.config := k3.configEq
  have hCfgA : hA.config = { ip.host.config with gateway6 := gw } := by
    show { h2'.config with gateway6 := gw } = _
    rw [k01.configEq]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, k3.nowEq.trans k01.nowEq, k3.acqEq.trans k01.acqEq⟩,
      by show h3'.config.mtu = _; rw [hCfg3, hCfgA],
      by show h3'.config.hop_limit = _; rw [hCfg3, hCfgA],
      by show h3'.config.reassembly_timeout_ms = _; rw [hCfg3, hCfgA],
      by show h3'.config.path_mtu_expiry_ms = _; rw [hCfg3, hCfgA],
      by show h3'.config.loopback = _; rw [hCfg3, hCfgA],
      by show h3'.config.any_ip = _; rw [hCfg3, hCfgA],
      k3.groups4Eq.trans k01.groups4Eq, k3.groups4LenEq.trans k01.groups4LenEq,
      k3.groups6Eq.trans k01.groups6Eq, k3.groups6LenEq.trans k01.groups6LenEq,
      k3.limitEq.trans k01.limitEq, k3.limit4Eq.trans k01.limit4Eq,
      k3.ident4Eq.trans k01.ident4Eq, k3.ident4WakeEq.trans k01.ident4WakeEq,
      k3.pmtu6Eq.trans k01.pmtu6Eq, k3.pathMtuEntriesEq.trans k01.pathMtuEntriesEq,
      k3.hasPmtu6Eq.trans k01.hasPmtu6Eq, k3.linkMtu6Eq.trans k01.linkMtu6Eq,
      k3.addressLimitsEq.trans k01.addressLimitsEq, k3.routeLimitsEq.trans k01.routeLimitsEq,
      hcnt3.trans (congrArg icmp.Icmp.count k01.icmpEq),
      hsz3.trans (congrArg icmp.Icmp.size k01.icmpEq),
      hst3.trans (congrArg icmp.Icmp.start k01.icmpEq),
      hRouterEq⟩,
    k3.redirect4SetEq.trans k01.redirect4SetEq,
    k3.redirect4GwEq.trans k01.redirect4GwEq,
    k3.last4Eq.trans k01.last4Eq,
    k3.hasPmtu4Eq.trans k01.hasPmtu4Eq,
    k3.pmtu4Eq.trans k01.pmtu4Eq,
    k3.payloadMaxEq.trans k01.payloadMaxEq⟩

/-- Every constructor of `applyIpRoutesCall` preserves `IpConfigAuxPreserved`
unconditionally (reusing the exact native specs across all 6 stages). -/
theorem applyIpRoutesCall_preserves_aux {floor : Nat} {ip ip' : StackDriven.IpState R MB}
    {fs : List StackBoundary.Frame}
    (hb : IpLiveBounds ip floor) (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    {ic : IpRoutesCall} (hrun : applyIpRoutesCall ip ic = ok ip') :
    IpConfigAuxPreserved ip ip' := by
  cases ic with
  | clearAddrs4 =>
    cases Result.ok_injective hrun
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | add4 cidr =>
    unfold applyIpRoutesCall at hrun
    obtain ⟨⟨added, host'⟩, hadd, hrun⟩ := Library.bind_ok_inv hrun
    cases Result.ok_injective hrun
    exact add4_preserves_aux hadd
  | setRouter4 gw4 =>
    cases Result.ok_injective hrun
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | installRoutes routing =>
    unfold applyIpRoutesCall at hrun
    obtain ⟨host', hinst, hrun⟩ := Library.bind_ok_inv hrun
    cases Result.ok_injective hrun
    obtain ⟨t4, c4, t6, c6, hread, -⟩ := StackEffect.install_routes_readback ip.host routing
    have hEq : host' = StackEffect.withRoutes6 (StackEffect.withRoutes4 ip.host t4 c4) t6 c6 :=
      Result.ok_injective (hinst.symm.trans hread)
    rw [hEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | configured =>
    obtain ⟨_, rC⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip ip' hrun
    rw [rC.outEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | configure6 now addrs6 router6 =>
    exact (configure6_preserves_aux_and_caches hb howed hrun).1

/-- Combined unconditional `IpConfigRel` + `IpConfigAuxPreserved` step across
all 6 `applyIpRoutesCall` constructors (reusing `applyIpRoutesCall_ipRoutesStep_unconditional`). -/
theorem applyIpRoutesCall_ipConfigRel_and_aux
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (ic : IpRoutesCall) (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ∃ ip' es₂,
      applyIpRoutesCall ip ic = ok ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧
      IpConfigAuxPreserved ip ip' := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨ip', es₂, hrun, rel'⟩ :=
    applyIpRoutesCall_ipRoutesStep_unconditional hosts ctor ip g₂ h₂ ic ⟨q, liveOwed, body⟩
  exact ⟨ip', es₂, hrun, rel', applyIpRoutesCall_preserves_aux body.bounds body.live_owed hrun⟩

end AuxPreservation

#print axioms IpConfigAuxPreserved.refl
#print axioms IpConfigAuxPreserved.trans
#print axioms IpConfigAuxPreserved.configEq_of_gateways
#print axioms IpConfigAuxPreserved.hostMtu6Eq
#print axioms add4_preserves_aux
#print axioms configure6_preserves_aux_and_caches
#print axioms applyIpRoutesCall_preserves_aux
#print axioms applyIpRoutesCall_ipConfigRel_and_aux

end StackGlue.Poll
