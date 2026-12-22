import IpLayer.Top.Inv.AddrFrame

/-! # `IpInv` after the stack replaced IP's IPv4 addresses and gateway (`inv_reconfigured4`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

namespace IpInvFrame

/-- Clean `IpInv` re-entry after IPv4 address / default-router replacement +
`.configured`: re-establishes full `IpInv` at the **new** IPv4 config
`(ip'.host.config, baseE4')` when static routes/`owed`/`reasm` are empty
and `baseE4'` is valid. -/
theorem inv_reconfigured4
    {baseC : Config} {baseE4 : List Cidr4} {baseE6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {baseE4' : List Cidr4}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {baseIp ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hBase : IpInv mem baseC baseE4 baseE6 g4 g6 baseIp q)
    (hReasm : ip'.reasm = baseIp.reasm) (hDef : ip'.deferred_at = baseIp.deferred_at)
    (hNow : ip'.host.now = baseIp.host.now) (hAcq : ip'.host.acquiring4 = baseIp.host.acquiring4)
    (hCfg : ip'.host.config = baseC)
    (hAddr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip'.host.v4 = ok s4 ∧
      ip'.host.v4_len.val ≤ s4.length ∧ s4.val.take ip'.host.v4_len.val = baseE4') (hV4Ok : ∀ e ∈ baseE4', Addr4Ok baseE4' e)
    (hR4 : ip'.host.routes4_len = 0#usize) (hR6 : ip'.host.routes6_len = 0#usize)
    (hRed : ip'.host.redirect4_set = false)
    (hLast4 : ip'.host.last4 = (0#u32, none)) (hLast6 : ip'.host.last6 = (0#u128, 0#u128, none))
    (hHasP4 : ip'.host.has_pmtu4 = baseIp.host.has_pmtu4) (hPmtu4 : ip'.host.pmtu4 = baseIp.host.pmtu4)
    (hPay4 : ip'.host.payload_max.1.val = baseC.mtu.val - 20)
    (hPay6 : ip'.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 baseIp.host - 40) 65535)
    (hV6 : ip'.host.v6 = baseIp.host.v6) (hV6l : ip'.host.v6_len = baseIp.host.v6_len)
    (hG4 : ip'.host.groups4 = baseIp.host.groups4) (hG4l : ip'.host.groups4_len = baseIp.host.groups4_len)
    (hG6 : ip'.host.groups6 = baseIp.host.groups6) (hG6l : ip'.host.groups6_len = baseIp.host.groups6_len)
    (hIcmp : ip'.host.icmp = baseIp.host.icmp)
    (hLim : ip'.host.limit = baseIp.host.limit) (hLim4 : ip'.host.limit4 = baseIp.host.limit4)
    (hId4 : ip'.host.ident4 = baseIp.host.ident4) (hId4w : ip'.host.ident4_wake = baseIp.host.ident4_wake)
    (hPmtu6 : ip'.host.pmtu6 = baseIp.host.pmtu6) (hPmtuE : ip'.host.path_mtu_entries = baseIp.host.path_mtu_entries)
    (hHasP6 : ip'.host.has_pmtu6 = baseIp.host.has_pmtu6) (hLinkMtu6 : ip'.host.link_mtu6 = baseIp.host.link_mtu6)
    (hSix : ip'.host.six = baseIp.host.six) (hAddrLim : ip'.host.address_limits = baseIp.host.address_limits)
    (hOwedNil : q.owed = []) (hReasmNil : q.reasm = []) :
    let q' : Whole.State :=
      { q with paths := { q.paths with routes := [] } }
    IpInv mem ip'.host.config baseE4' baseE6 g4 g6 ip' q' := by
  intro q'
  have hMtu : ip'.host.config.mtu = baseC.mtu := by rw [hCfg]
  have hTimeout : ip'.host.config.reassembly_timeout_ms = baseC.reassembly_timeout_ms := by rw [hCfg]
  have hLoopback : ip'.host.config.loopback = baseC.loopback := by rw [hCfg]
  have hPmtuExp : ip'.host.config.path_mtu_expiry_ms = baseC.path_mtu_expiry_ms := by rw [hCfg]
  have hMtu6Eq : IpLayerPmtu.hostMtu6 ip'.host = IpLayerPmtu.hostMtu6 baseIp.host := by
    simp only [IpLayerPmtu.hostMtu6, hMtu, hLinkMtu6, hBase.cfgEq]
  have hCfg6Eq : (q'.cfg6 (hostOf ip'.host.config baseE4' baseE6 g4 g6)).mtu6 =
      (q.cfg6 (hostOf baseC baseE4 baseE6 g4 g6)).mtu6 := by
    dsimp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6]; cases q.linkMtu6 <;> simp [hostOf, RfcFormIpReading.ipHostOf, hMtu]
  refine IpInvFrame.inv_frame_addrs hBase
    [.config, .v4, .v4Len, .last4, .last6, .payloadMax, .routes4Len, .routes6Len, .last4Until,
      .last6Until, .routes4, .routes6, .wantWake, .redirect4Src, .redirect4Dst, .redirect4Tos,
      .redirect4Set, .redirect4Gw] [.paths]
    (by ip_frame_same [hV6, hV6l, hLim, hLim4, hIcmp, hG4, hG4l, hG6, hG6l, hPmtu6, hPmtuE, hHasP4,
      hHasP6, hLinkMtu6, hAcq, hPmtu4, hReasm, hDef, hId4, hId4w, hSix, hAddrLim, hNow])
    (by ip_frame_same) ?_
  ip_frame_rest
  case base.cfgOk =>
    exact {
      mtu_ge := by rw [hMtu]; exact hBase.cfgOk.mtu_ge, mtu_le := by rw [hMtu]; exact hBase.cfgOk.mtu_le
      hop_limit_pos := by rw [hCfg]; exact hBase.cfgOk.hop_limit_pos
      reassembly_timeout_pos := by rw [hTimeout]; exact hBase.cfgOk.reassembly_timeout_pos
      addrs4_ok := hV4Ok, addrs6_ok := hBase.cfgOk.addrs6_ok
      groups4_ok := hBase.cfgOk.groups4_ok
      groups6_ok := by rw [hMtu]; exact hBase.cfgOk.groups6_ok }
  case base.pmax =>
    exact {
      payload4 := by rw [hMtu]; exact hPay4, payload6 := by rw [hCfg6Eq, hBase.pmax.mtu6_eq]; exact hPay6
      mtu6_eq := by rw [hCfg6Eq, hMtu6Eq]; exact hBase.pmax.mtu6_eq
      mtu6_floor := by rw [hCfg6Eq, hMtu]; exact hBase.pmax.mtu6_floor
      mtu6_le := by rw [hCfg6Eq, hMtu]; exact hBase.pmax.mtu6_le }
  case base.addr4 =>
    exact hAddr4
  case base.addr6 => rw [hV6, hV6l]; exact hBase.addr6
  case base.last4 => intro _ _ h; simp [hLast4] at h
  case base.last4Redir => intro h; simp [hRed] at h
  case base.redirGateway => intro h; simp [hRed] at h
  case base.redirStands => intro h; simp [hRed] at h
  case base.last6 => intro _ _ _ h; simp [hLast6] at h
  case base.reasm =>
    have hr := hBase.reasm; rw [hReasmNil] at hr
    change IpLayerReassemble.ReasmInv _ _ _ q.reasm; rw [hReasmNil]
    refine ⟨by rw [hReasm]; exact hr.wf, List.Pairwise.nil, fun ss bs hss hbs => ?_⟩
    rw [hReasm] at hss hbs ⊢; obtain ⟨hE, hAct, _⟩ := hr.matchSlices ss bs hss hbs
    exact ⟨hE, fun i hi hilen hA => by obtain ⟨_, hm, _⟩ := hAct i hi hilen hA; simp at hm,
      fun _ _ hm => by simp at hm⟩
  case base.reasmV4Ok => intro _ _ hm; simp [q', hReasmNil] at hm
  case base.icmpSizeMtu => rw [hMtu, hIcmp]; exact hBase.icmpSizeMtu
  case base.owedOk => intro _ hm; simp [q', hOwedNil] at hm
  case base.paths =>
    exact ⟨hBase.paths.1, by rw [hMtu]; exact hBase.paths.2.1,
      fun _ hm => by simp [q'] at hm, fun _ _ _ _ hr => by simp [redirOf, hRed] at hr⟩
  case base.ident4Clock => rw [hId4, hNow]; exact hBase.ident4Clock
  case base.ident4Deadline => rw [hId4w, hNow]; exact hBase.ident4Deadline
  case base.sent4Ids => rw [hId4, hNow]; exact hBase.sent4Ids
  case base.anyIp => rw [hCfg]; exact hBase.anyIp
  case base.routes4Empty => exact hR4
  case base.routes6Empty => exact hR6
  case base.expiry6Min => rw [hPmtuExp]; exact hBase.expiry6Min
  case base.expiry4Min => rw [hPmtuExp]; exact hBase.expiry4Min
  case base.dataRoom =>
    rw [hReasm]; simpa [FictionetSpec.Ip.Host.limit4, hostOf, RfcFormIpReading.ipHostOf, hMtu] using hBase.dataRoom
  case base.pmtu =>
    obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hBase.pmtu
    exact ⟨e6s, ⟨by rw [hPmtu6]; exact v6.read, by rw [hPmtuE]; exact v6.fits,
      by rw [hHasP6, hPmtuE]; exact v6.empty⟩, by rw [hPmtuE]; exact hcnt,
      by rw [hPmtuExp, ← hBase.cfgEq]; exact hpth, by rw [hMtu]; exact hok⟩
  case base.pmtu4 =>
    obtain ⟨rows, view, estimates, locked, times⟩ := hBase.pmtu4
    exact ⟨rows, ⟨by rw [hPmtu4]; exact view.read, by rw [hPmtuE]; exact view.fits,
      by rw [hHasP4, hPmtuE]; exact view.enabled, by rw [hHasP4, hPmtuE]; exact view.empty⟩,
      by rw [hPmtuE, hPmtuExp, ← hBase.cfgEq]; exact estimates,
      by rw [hMtu, ← hBase.cfgEq]; exact locked,
      by rw [hPmtuE, hPmtuExp, ← hBase.cfgEq]; exact times⟩
  case base.loopback => exact hBase.loopback.trans hLoopback.symm
  case base.gateway4 => rw [hCfg]; exact hBase.gateway4
  case base.timeout4 => rw [hTimeout]; exact hBase.timeout4
  case base.timeoutHalf => rw [hTimeout]; exact hBase.timeoutHalf
  case base.six => rw [hSix, hCfg]; exact hBase.six
  case base.sixFit =>
    exact ⟨by rw [hSix]; exact hBase.sixFit.valid, by rw [hSix, hAddrLim]; exact hBase.sixFit.limit,
      by rw [hSix, hV6]; exact hBase.sixFit.arena, by rw [hSix, hMtu, ← hBase.cfgEq]; exact hBase.sixFit.mtu⟩

end IpInvFrame
