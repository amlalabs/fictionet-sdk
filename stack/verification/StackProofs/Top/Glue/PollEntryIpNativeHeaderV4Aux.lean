import StackProofs.Top.Glue.PollEntryIpNativeHeaderWrap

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

theorem native_wrapped4_history
    {before after : id4.Identifications} {clock : U64} {t previous mdl most : Nat}
    {history : List (Nat × Ipv4Datagram)} {d : Ipv4Datagram} {id : U16}
    {tuple : id4.Tuple} {df : Bool}
    (valid : IpLayerId4.Valid before)
    (saved : Ipv4IdHistory mdl previous (IpLayerId4.windows before) history)
    (time : t = clock.val) (later : previous ≤ t)
    (atomic : df = true → Ipv4Atomic d)
    (key : Ipv4IdKey d = IpLayerId4.key tuple)
    (read : d.header.identification.toNat = id.val)
    (selected : (df = true ∧ after = before) ∨
      ∃ (lifetime : U64) (issued : Nat), lifetime.val = mdl ∧
        IpLayerId4.Issue before after tuple clock lifetime id issued most) :
    IpLayerId4.Valid after ∧ Ipv4IdHistory mdl clock.val (IpLayerId4.windows after)
      (history ++ [(t, d)]) := by
  subst t
  have current := saved.advance later
  rcases selected with ⟨set, rfl⟩ | ⟨lifetime, issued, rfl, issue⟩
  · exact ⟨valid, current.append_atomic _ (atomic set)⟩
  · have equality : d.header.identification = id.bv := BitVec.eq_of_toNat_eq read
    refine ⟨issue.valid, current.issue issue.positive issue.bounded
      (equality.trans issue.identification) (by rw [key]; exact issue.written)
      (by rw [key]; exact issue.increment) (by rw [key]; exact issue.other)⟩

theorem native_admit4
    (h : StackDriven.IpState R MB) (rq : IpSend U32 Unit) (src dst : U32)
    {address : Option addresses.Address} {most : U32} {hd : layer.Header (Frame U32)}
    (safe : h.host.now.val < U64.max) (limit : Host.payload_max4 (ipMem R MB) h.host dst = ok most)
    (header : header_to rq v4.HEADER most address = ok (.Now hd))
    {df : Bool} (selected : Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok (if df then Df.Set else Df.Clear)) :
    (∃ deadline, Host.header4 (ipMem R MB) h.host rq src dst address = ok .Later ∧
      Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok .Clear ∧
      id4.Identifications.wait h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now = ok (some deadline)) ∨
    IpEffect.Ready4 (ipMem R MB) h.host rq src dst := by
  cases df with
  | true => exact Or.inr (Or.inl selected)
  | false =>
    change Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok .Clear at selected
    obtain ⟨result, wait⟩ := IpLayerId4.wait_total h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now
      (by simpa [U64.max_eq] using safe)
    cases result with
    | none => exact Or.inr (Or.inr ⟨selected, wait⟩)
    | some deadline =>
      refine Or.inl ⟨deadline, ?_, selected, wait⟩
      unfold fictionet_layer_ip.Host.header4; rw [limit, bind_ok, header, bind_ok]
      simp [bind_ok, selected, wait, core.option.Option.is_some]

theorem native_allocation4
    (h : StackDriven.IpState R MB) (rq : IpSend U32 Unit) (src dst : U32)
    (ready : IpEffect.Ready4 (ipMem R MB) h.host rq src dst)
    (valid : IpLayerId4.Valid h.host.ident4) (oldSafe : h.host.now.val < U64.max)
    (eff : U64) (safe : eff.val < U64.max) (later : h.host.now.val ≤ eff.val)
    {df : Bool} (selected : Host.send_df4 (ipMem R MB) { h.host with now := eff } rq.df_mode dst =
      ok (if df then Df.Set else Df.Clear))
    {life : U64} (duration : Host.identification_lifetime (ipMem R MB) h.host = ok life)
    {mdl most : Nat} (least : mdl ≤ life.val) (greatest : life.val ≤ most)
    (timed : IpLayerId4.TableAt h.host.ident4 h.host.now.val mdl most) :
    ∃ (id : U16) (after : id4.Identifications),
      let tuple : id4.Tuple := ⟨src, dst, rq.protocol⟩
      if df then id = 0#u16 ∧ after = h.host.ident4
      else ∃ (lifetime held : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) h.host = ok lifetime ∧ held.val = mdl ∧
        id4.Identifications.take h.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue h.host.ident4 after tuple eff held id issued most := by
  cases df with
  | true => exact ⟨0#u16, h.host.ident4, rfl, rfl⟩
  | false =>
    rcases ready with set | ⟨_, wait⟩
    · exact False.elim (IpEffect.send_df4_not_cleared (ipMem R MB) later set selected)
    obtain ⟨held, rfl⟩ : ∃ held : U64, held.val = mdl :=
      ⟨U64.ofNat mdl (by scalar_tac), by simp⟩
    obtain ⟨id, after, issued, take, issue⟩ :=
      IpLayerId4.take_issued_within h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now eff held life
        (by simpa [U64.max_eq] using oldSafe) (by simpa [U64.max_eq] using safe)
        later wait valid least greatest timed
    exact ⟨id, after, life, held, issued, duration, rfl, take, issue⟩

/-- Core IPv4 `Ip.wrap` step on `IpNativeEvolvedInv` across `68..65535`, returning
the wrapped host, datagram, identification uniqueness, redirect status, and
parametric `IpNativeEvolvedInv` rebuild for any compatible `paths_fin`. -/
theorem ipNativeEvolvedInv_wrap4_core {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {entries : Slice PathMtu4}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (pmtuView : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hle_pay : rq.payload.val ≤ c.mtu.val - 20)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val) :
    let src32 := core.num.U32.from_be_bytes sa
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
      Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(host_new.now.val, dg)]) ∧
      (redirOf host_new = redirOf s.host ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧
          ¬ (rs = src32 ∧ rd = dst32 ∧ rt = rq.tos))) ∧
      (∀ paths_fin, ConfiguredPaths c (redirOf host_new) paths_fin → paths_fin.paths = q.paths.paths →
        IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new }
          { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] }) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  have hcfg := hinv.stored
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
  obtain ⟨identification, after, allocation⟩ := native_allocation4 s rq src32 dst32
    ready hinv.ident4Valid hinv.nowBelowMax eff hsafe hlater
    (select_df4 (ipMem R MB) { s.host with now := eff } rq entries pmtuView dst32)
    duration
    (by
      rw [bounded, hcfg]
      exact max_le_max_left _ (max_le (le_max_left _ _) hinv.within.least))
    (by
      rw [bounded, hcfg]
      exact max_le_max_left _ (max_le_max_left _ hinv.within.greatest))
    hinv.ident4Clock
  obtain ⟨out', dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da out 0
    hsrc_eq hdst_eq (by omega) (by omega) httl_nz hsrc_ok hdst0 hdst_nlb floorHeld identification
  obtain ⟨host_new, hwrap, hnow_new, hcfg_n, hv4_n, hv4l_n, hv6_n, hv6l_n,
      hr4_n, hr4l_n, hr6_n, hr6l_n, hg4_n, hg4l_n, hg6_n, hg6l_n, _, _,
      hicmp_n, hpmax_n, hlim_n, hlim4_n, hpm6_n, hpme_n, hhp4_n, hhp6_n, hlm6_n, hpm4_n,
      hidw_n, hsix_n, hacq_n, hlims_n, hid_sel, hl4_n, hcache_n, hl4r_n, hredir_n⟩ :=
    ipNativeEvolvedInv_wrap4_exact hinv entries pmtuView floorHeld rfl hsrc_eq hdst_eq
      hsrc_ok identification after allocation hwb.write_eq
  have hnow_eff : host_new.now.val = eff.val := by rw [hnow_new, heff_val]
  obtain ⟨hvalid', hsaved'⟩ := native_wrapped4_history
    (tuple := ⟨src32, dst32, rq.protocol⟩) (df := (sendOf rq []).df4 floorHeld) (id := identification)
    hinv.ident4Valid hinv.sent4Ids rfl (by omega) hwb.atomic hwb.key_eq hwb.identification_eq hid_sel
  refine ⟨host_new, out', dg, hwrap, hwb.length_eq, hwb.drop_eq, hnow_new, hnow_eff,
    hicmp_n, hwb.built, hwb.encodes, by rw [hwb.total_length, hwb.length_eq],
    hwb.tos_eq, hsaved'.unique, hredir_n, fun paths_fin hpaths_fin hpmtu_paths_eq => ?_⟩
  exact {
    memLaws := hinv.memLaws, within := hinv.within, stored := hcfg_n.trans hcfg, cfgOk := hinv.cfgOk
    pmax := {
      payload4 := by show host_new.payload_max.1.val = _; rw [hpmax_n]; exact hinv.pmax.payload4
      payload6 := by show host_new.payload_max.2.val = _; rw [hpmax_n]; exact hinv.pmax.payload6
      mtu6_eq := by
        show (({ q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] } : Whole.State).cfg6
          (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 host_new
        simp only [IpLayerPmtu.hostMtu6, hlm6_n, hcfg_n]; exact hinv.pmax.mtu6_eq
      mtu6_floor := hinv.pmax.mtu6_floor, mtu6_le := hinv.pmax.mtu6_le }
    addr4 := by rw [hv4_n, hv4l_n]; exact hinv.addr4
    addr6 := by rw [hv6_n, hv6l_n]; exact hinv.addr6
    groups4Len := by show host_new.groups4_len.val ≤ 8; rw [hg4l_n]; exact hinv.groups4Len
    groups4Take := by show host_new.groups4.val.take host_new.groups4_len.val = g4; rw [hg4_n, hg4l_n]; exact hinv.groups4Take
    groups6Len := by show host_new.groups6_len.val ≤ 8; rw [hg6l_n]; exact hinv.groups6Len
    groups6Take := by show host_new.groups6.val.take host_new.groups6_len.val = g6; rw [hg6_n, hg6l_n]; exact hinv.groups6Take
    last4 := hl4_n, last4Redir := hl4r_n
    redirGateway := fun hset => by
      have hset' : host_new.redirect4_set = true := hset
      have hR : redirOf host_new = some (host_new.redirect4_src, host_new.redirect4_dst,
          host_new.redirect4_tos, host_new.redirect4_gw) := by simp [redirOf, hset']
      rcases hredir_n with hsame | ⟨_, _, _, _, _, hnone, _, _⟩
      · rw [hsame] at hR
        have hset0 : s.host.redirect4_set = true := by
          cases h1 : s.host.redirect4_set <;> simp [redirOf, h1] at hR ⊢
        have hgw_eq : host_new.redirect4_gw = s.host.redirect4_gw := by
          simp only [redirOf, hset0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hR
          exact hR.2.2.2.symm
        rw [hgw_eq]; exact hinv.redirGateway hset0
      · rw [hnone] at hR; cases hR
    routeCache := hcache_n, slots := hinv.slots
    owed := by show Owes (ipMem R MB) host_new.icmp q.owed; rw [hicmp_n]; exact hinv.owed
    icmpCountHalf := by show host_new.icmp.count.val + host_new.icmp.count.val ≤ Usize.max; rw [hicmp_n]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ host_new.icmp.size.val; rw [hicmp_n]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show host_new.icmp.size.val ≤ 65535; rw [hicmp_n]; exact hinv.icmpSizeMax
    owedWire := hinv.owedWire
    limit := by show LimitInv host_new.limit q.errors6; rw [hlim_n]; exact hinv.limit
    limit4 := by show host_new.limit4.tokens.val ≤ 10; rw [hlim4_n]; exact hinv.limit4
    limitLeNow := by show host_new.limit.last.val ≤ host_new.now.val; rw [hlim_n, hnow_eff]; exact hinv.limitLeNow.trans hlater
    nowBelowMax := by show host_new.now.val < U64.max; rw [hnow_eff]; exact hsafe
    paths := hpaths_fin, ident4Valid := hvalid'
    ident4Clock := by
      show IpLayerId4.TableAt host_new.ident4 host_new.now.val (hostOf c e4 e6 g4 g6).mdl times.longestHold
      have htimed : IpLayerId4.TableAt _ _ (hostOf c e4 e6 g4 g6).mdl times.longestHold := hinv.ident4Clock.advance
        (by show s.host.now.val ≤ host_new.now.val; rw [hnow_eff]; exact hlater)
      rcases hid_sel with ⟨_, hsame⟩ | ⟨life', _, hmdl, hissue⟩
      · rw [hsame]; exact htimed
      · change life'.val = (hostOf c e4 e6 g4 g6).mdl at hmdl
        rw [← hmdl] at htimed ⊢; exact hissue.tableAt htimed
    ident4Deadline := by
      show host_new.ident4_wake.val ≤ host_new.now.val + times.longestHold
      rw [hidw_n, hnow_eff]; exact hinv.ident4Deadline.trans (Nat.add_le_add_right hlater _)
    sent4Ids := hsaved', heldNone := hinv.heldNone
    routes4Len := by show host_new.routes4_len.val ≤ 8; rw [hr4l_n]; exact hinv.routes4Len
    routes4Take := by show liveRoutes4 { s with host := host_new } = r4; simp only [liveRoutes4, hr4_n, hr4l_n]; exact hinv.routes4Take
    routes6Len := by show host_new.routes6_len.val ≤ 8; rw [hr6l_n]; exact hinv.routes6Len
    routes6Take := by show liveRoutes6 { s with host := host_new } = r6; simp only [liveRoutes6, hr6_n, hr6l_n]; exact hinv.routes6Take
    expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min
    agedLe := by show q.aged ≤ host_new.now.val; rw [hnow_eff]; exact hinv.agedLe.trans hlater
    slotsFrozen := hinv.slotsFrozen
    ringFrozen := by show q.ring = host_new.icmp.count.val; rw [hicmp_n]; exact hinv.ringFrozen
    dataRoom := hinv.dataRoom, reassemblyData4 := hinv.reassemblyData4
    sound := hinv.sound, v4Live := hinv.v4Live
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
    sixValid := by rw [hsix_n]; exact hinv.sixValid, holdNone := hinv.holdNone }

end NativeHeaderV4Aux

#print axioms native_wrapped4_history
#print axioms native_admit4
#print axioms native_allocation4
#print axioms ipNativeEvolvedInv_wrap4_core

end StackGlue.Poll
