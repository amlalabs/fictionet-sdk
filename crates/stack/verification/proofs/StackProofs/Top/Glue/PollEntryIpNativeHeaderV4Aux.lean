import StackProofs.Top.Glue.PollEntryIpNativeHeaderWrap
import IpLayer.Lemmas.Send.HeaderSpecV4
import IpLayer.Lemmas.Id4.Sends

/-! Helper lemmas for native `68..65535` IPv4 header admission, IPv4
identification history, and `IpNativeEvolvedInv`-preserving `Ip.wrap` core. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderV4Aux

variable {R MB : Usize}

/-- Core IPv4 `Ip.wrap` step on `IpNativeEvolvedInv` across `68..65535`, returning
the wrapped host, datagram, what it does to the counters of Identifications, the kept Redirect, and
parametric `IpNativeEvolvedInv` rebuild for any compatible `paths_fin`. -/
theorem ipNativeEvolvedInv_wrap4_core
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {entries : Slice PathMtu4}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (pmtuView : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hle_pay : rq.payload.val ≤ c.mtu.val - 20)
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val) :
    let dst32 := core.num.U32.from_be_bytes da
    let eff := if callNow now > s.host.now then callNow now else s.host.now
    let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      dst32 eff s.host.config.path_mtu_expiry_ms.1
    ∃ host_new out' dg,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧
      out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.now.val = eff.val ∧
      host_new.icmp = s.host.icmp ∧
      Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
      Ipv4Encodes dg (wire out'.val) ∧
      dg.header.totalLength.toNat = out'.length ∧
      dg.header.tos.toNat = rq.tos.val ∧
      (∀ req hop fr, IpLayerId4.IdsStep c q (IpLayerId4.hostIds s.host)
        (.send4 host_new.now.val 0 req (.sent hop [dg]) [fr] .sent)
        { q with sent4 := q.sent4 ++ [(host_new.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] } (IpLayerId4.hostIds host_new)) ∧
      redirOf host_new = redirOf s.host ∧
      (∀ paths_fin, RoutedPaths c (redirOf s.host) s.host.redirect4_router paths_fin → paths_fin.paths = q.paths.paths →
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
          { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  have hcfg := hinv.cfgEq
  obtain ⟨hmtu_lo, hmtu_hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨life, duration, bounded⟩ := identification_lifetime_spec (ipMem R MB) s.host
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
    dst32 eff s.host.config.path_mtu_expiry_ms.1
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have hlater : s.host.now.val ≤ eff.val := by omega
  have hsafe : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
  obtain ⟨identification, after, allocation⟩ := allocation4 (ipMem R MB) s.host rq src32 dst32 eff
    ((sendOf rq []).df4 floorHeld) duration bounded
  rw [show s.host.config.reassembly_timeout_ms = c.reassembly_timeout_ms by rw [hcfg]] at allocation
  obtain ⟨out', dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da out 0
    hsrc_eq hdst_eq (by omega) (by omega) httl_nz hsrc_ok hdst0 hdst_nlb floorHeld identification
  obtain ⟨host_new, hwrap, hnow_new, hcfg_n, hv4_n, hv4l_n, hv6_n, hv6l_n,
      hr4_n, hr4l_n, hr6_n, hr6l_n, hd4_n, hd6_n, hg4_n, hg4l_n, hg6_n, hg6l_n, _, _,
      hicmp_n, hpmax_n, hlim_n, hlim4_n, hpm6_n, hpme_n, hhp4_n, hhp6_n, hlm6_n, hpm4_n,
      hsix_n, hacq_n, hlims_n, hid_sel, hl4_n, hcache_n, hl4r_n, hredir_n, hrouter_n⟩ :=
    ipNativeEvolvedInv_wrap4_exact hinv entries pmtuView floorHeld rfl hsrc_eq hdst_eq
      hsrc_ok identification after allocation hwb.write_eq
  have hnow_eff : host_new.now.val = eff.val := by rw [hnow_new, heff_val]
  have hids (req : Send) (hop : List UInt8) (fr : StackBoundary.Frame) := IpLayerId4.idsStep_send4 (c := c) (q := q)
    (q' := { q with sent4 := q.sent4 ++ [(host_new.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }) (clockMs := 0) (req := req)
    (r := .sent hop [dg]) (frames := [fr]) (u := .sent) (tuple := ⟨src32, dst32, rq.protocol⟩)
    (by rw [hnow_eff]; exact hlater) (by rw [hnow_eff]; exact hsafe) hinv.ident4Key rfl (hostOf_mdl_pos c e4 e6 g4 g6)
    (IpLayerId4.waiting_told hinv.owed) hwb.df_eq hwb.atomic hwb.key_eq hwb.identification_eq hid_sel
  have hkey' : host_new.ident4.key = s.host.ident4.key := by
    rcases hid_sel with ⟨_, same⟩ | ⟨_, _, _, issue⟩
    · rw [same]
    · exact issue.key
  refine ⟨host_new, out', dg, hwrap, hwb.length_eq, hwb.drop_eq, hnow_new, hnow_eff,
    hicmp_n, hwb.built, hwb.encodes, by rw [hwb.total_length, hwb.length_eq],
    hwb.tos_eq, fun req hop fr => (hids req hop fr).2, hredir_n, fun paths_fin hpaths_fin hpmtu_paths_eq => ?_⟩
  exact { hinv with
    cfgEq := hcfg_n.trans hcfg
    pmax := {
    payload4 := by show host_new.payload_max.1.val = _; rw [hpmax_n]; exact hinv.pmax.payload4
    payload6 := by show host_new.payload_max.2.val = _; rw [hpmax_n]; exact hinv.pmax.payload6
    mtu6_eq := by
        show (({ q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] } : Whole.State).cfg6
          (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 host_new
        simp only [IpLayerPmtu.hostMtu6, hlm6_n, hcfg_n]; exact hinv.pmax.mtu6_eq
    mtu6_floor := hinv.pmax.mtu6_floor, mtu6_le := hinv.pmax.mtu6_le }
    addr4 := by rw [hv4_n, hv4l_n]; exact hinv.addr4
    addr6 := by rw [hv6_n, hv6l_n]; exact hinv.addr6
    groups4Len := by show host_new.groups4_len.val ≤ 8; rw [hg4l_n]; exact hinv.groups4Len
    groups4Take := by show host_new.groups4.val.take host_new.groups4_len.val = g4; rw [hg4_n, hg4l_n]; exact hinv.groups4Take
    groups6Len := by show host_new.groups6_len.val ≤ 8; rw [hg6l_n]; exact hinv.groups6Len
    groups6Take := by show host_new.groups6.val.take host_new.groups6_len.val = g6; rw [hg6_n, hg6l_n]; exact hinv.groups6Take
    last4 := hl4_n
    last4Redir := hl4r_n
    redirGateway := fun hset => by
      have hR : redirOf s.host = some (host_new.redirect4_src, host_new.redirect4_dst, host_new.redirect4_tos,
          host_new.redirect4_gw) := hredir_n.symm.trans (by simp [redirOf, show host_new.redirect4_set = true from hset])
      unfold redirOf at hR
      split_ifs at hR with hset0
      simp only [Option.some.injEq, Prod.mk.injEq] at hR
      obtain ⟨hsrc, hdst, -, hgw⟩ := hR
      show RoutedRedirect c e4 r4 host_new.redirect4_src host_new.redirect4_dst host_new.redirect4_gw
        host_new.redirect4_router
      rw [← hsrc, ← hdst, ← hgw, hrouter_n]
      exact hinv.redirGateway hset0
    routeCache := hcache_n
    owed := by show Owes (ipMem R MB) host_new.icmp q.owed; rw [hicmp_n]; exact hinv.owed
    icmpCountHalf := by show host_new.icmp.count.val + host_new.icmp.count.val ≤ Usize.max; rw [hicmp_n]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ host_new.icmp.size.val; rw [hicmp_n]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show host_new.icmp.size.val ≤ 65535; rw [hicmp_n]; exact hinv.icmpSizeMax
    limit := by show LimitInv host_new.limit q.errors6; rw [hlim_n]; exact hinv.limit
    limit4 := by show host_new.limit4.tokens.val ≤ 10; rw [hlim4_n]; exact hinv.limit4
    limitLeNow := by show host_new.limit.last.val ≤ host_new.now.val; rw [hlim_n, hnow_eff]; exact hinv.limitLeNow.trans hlater
    nowBelowMax := by show host_new.now.val < U64.max; rw [hnow_eff]; exact hsafe
    paths := by show RoutedPaths c (redirOf host_new) host_new.redirect4_router _; rw [hredir_n, hrouter_n]; exact hpaths_fin
    ident4Key := hkey'.trans hinv.ident4Key
    routes4Len := by show host_new.routes4_len.val ≤ 8; rw [hr4l_n]; exact hinv.routes4Len
    routes4Take := by rw [← hinv.routes4Take, triedRoutes4, triedRoutes4, liveRoutes4, liveRoutes4, hr4_n, hr4l_n, hd4_n]
    routes6Len := by show host_new.routes6_len.val ≤ 8; rw [hr6l_n]; exact hinv.routes6Len
    routes6Take := by rw [← hinv.routes6Take, triedRoutes6, triedRoutes6, liveRoutes6, liveRoutes6, hr6_n, hr6l_n, hd6_n]
    agedLe := by show q.aged ≤ host_new.now.val; rw [hnow_eff]; exact hinv.agedLe.trans hlater
    ringFrozen := by show q.ring = host_new.icmp.count.val; rw [hicmp_n]; exact hinv.ringFrozen
    pmtu := by
      show Pmtu6Related (ipMem R MB) host_new q.pmtu6Slots c.mtu.val q.aged paths_fin.paths
      rw [hpmtu_paths_eq]
      simpa only [Pmtu6Related, IpLayerPmtu.Pmtu6View, hpm6_n, hpme_n, hhp6_n, hcfg_n] using hinv.pmtu
    pmtu4 := by
      show Pmtu4Related (ipMem R MB) host_new q.aged q.pmtu4
      simpa only [Pmtu4Related, IpLayerPmtu.Pmtu4View, hpm4_n, hpme_n, hhp4_n, hcfg_n] using hinv.pmtu4
    acquiring4 := by show q.acquiring4 = _; rw [hacq_n]; exact hinv.acquiring4
    sixLen := by show host_new.six.len.val ≤ 8; rw [hsix_n]; exact hinv.sixLen
    six := by
      show ConfiguredSix host_new.six e6 c.gateway6 (min 4 host_new.address_limits.2.val) q.six
      rw [hsix_n, hlims_n]; exact hinv.six
    sixValid := by rw [hsix_n]; exact hinv.sixValid }

end NativeHeaderV4Aux

#print axioms ipNativeEvolvedInv_wrap4_core

end StackGlue.Poll
