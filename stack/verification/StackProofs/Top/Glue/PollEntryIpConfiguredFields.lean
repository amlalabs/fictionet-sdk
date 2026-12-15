import StackProofs.Top.Glue.PollEntryIpConfiguredStageFields

/-! Full-commit native post-commit field snapshot and ICMP FIFO tracking for
`Stack.configure self ... = ok (true, out)` (Lane 33, Slice 1b).

Exports `IpConfiguredPostCommit`, `stack_configure_post_commit_native`,
`stack_configure_post_commit_body`, and `stack_configure_post_commit_fields`,
proving all post-commit addresses, gateways, static routes, cleared caches,
payload limits, `SixFit.valid`, auxiliary field preservation, exact revalidated
ICMP FIFO (`revalidate_frame6` and `revalidate_frame6_static`), and preserved
`IpConfigRel` / `Kept (ipConfigRfc ...)` reading history unconditionally. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section PostCommitFields

variable {R MB : Usize}

private theorem iface_max_addr_count_eq : IFACE_MAX_ADDR_COUNT = ok 8#usize := by
  unfold IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
  obtain ⟨v, hv, hval⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hval)

private theorem address_count_spec {count len : Usize}
    (h : address_count count = ok len) : len.val = min count.val 8 := by
  unfold address_count at h
  rw [iface_max_addr_count_eq, bind_ok] at h
  by_cases hlt : count < 8#usize
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h; have : count.val < 8 := hlt; omega
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h; have : ¬ (count.val < 8) := hlt; show 8 = min count.val 8; omega

private theorem array_take_slice_spec {α : Type} {arr : Array α 8#usize} {len : Usize} {sl : Slice α}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) arr { «end» := len } = ok sl)
    (hlen : len.val ≤ 8) :
    sl.val = arr.val.take len.val ∧ sl.length = len.val := by
  have hLenArr : arr.to_slice.length = 8 := by simp [Array.to_slice, Slice.length]
  obtain ⟨sl', hsl', hslv, hsllen⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } arr.to_slice
      (by show len.val ≤ arr.to_slice.length; omega))
  have hArrEq : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) arr { «end» := len } = ok sl' := hsl'
  have hEq : sl = sl' := Result.ok_injective (h.symm.trans hArrEq)
  subst hEq
  refine ⟨?_, by simpa [Slice.length] using hsllen⟩
  simpa [List.slice, Array.val_to_slice] using hslv

private theorem ipConfig_kept_append_silent_list {hosts : Whole.Hosts}
    {g₂ es₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hSilent : ∀ ev ∈ es₂, ∀ e, ev ≠ .normal e)
    (hKept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂) :
    Kept (ipConfigRfc hosts ipChoices) ipControlReading (g₂ ++ es₂) h₂ ∧
    ipConfigHostLog (g₂ ++ es₂) = ipConfigHostLog g₂ := by
  induction es₂ generalizing g₂ with
  | nil => simp [hKept]
  | cons ev rest ih =>
    have hEv : ∀ e, ev ≠ .normal e := hSilent ev (by simp)
    have hK1 := ipConfig_kept_append_silent hEv hKept
    have hLog1 : ipConfigHostLog (g₂ ++ [ev]) = ipConfigHostLog g₂ := by
      cases ev with
      | normal e => exact absurd rfl (hEv e)
      | clearAddrs4 | add4 _ _ | setRouter4 _ | installRoutes _ _ | configured _ _ | configure6 _ _ _ =>
        simp [ipConfigHostLog]
    obtain ⟨hK2, hLog2⟩ := ih (fun x hx => hSilent x (by simp [hx])) hK1
    exact ⟨by simpa only [List.append_assoc, List.singleton_append] using hK2,
      by simpa only [List.append_assoc, List.singleton_append, hLog1] using hLog2⟩

private theorem ipConfig_step_staged_list {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip ip' : StackDriven.IpState R MB} {g₂ es₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed liveOwed' : List StackBoundary.Frame}
    (r : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed)
    (hSilent : ∀ ev ∈ es₂, ∀ e, ev ≠ .normal e)
    (hStable : IpConfigStable ip ip')
    (hBounds : IpLiveBounds ip')
    (hOwed : Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp liveOwed') :
    IpConfigRelBody hosts ctor ip' (g₂ ++ es₂) h₂ q liveOwed' := by
  obtain ⟨hKept', hLog'⟩ := ipConfig_kept_append_silent_list hSilent r.kept
  refine ⟨?_, hKept'⟩; rw [hLog']
  cases r.mode with
  | stable c e4 e6 g4 g6 atIp _ => exact .staged c e4 e6 g4 g6 ip atIp hStable hBounds hOwed
  | staged c e4 e6 g4 g6 baseIp baseAt hSt _ _ =>
    exact .staged c e4 e6 g4 g6 baseIp baseAt (hSt.trans hStable) hBounds hOwed

private theorem configure_loop1_native_aux_and_v4_ok
    {floor : Nat}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hHost : ip.host = host) (hb : IpLiveBounds ip floor)
    (hV4Ok : ∀ e ∈ liveAddrs4 ip, Addr4Ok (liveAddrs4 ip) e) :
    let ip' : StackDriven.IpState R MB := { ip with host := host' }
    ∃ es₁ : List IpConfigEv,
      (∀ ev ∈ es₁, ∀ e, ev ≠ .normal e) ∧
      IpLiveBounds ip' floor ∧ IpConfigAuxPreserved ip ip' ∧
      (∀ e ∈ liveAddrs4 ip', Addr4Ok (liveAddrs4 ip') e) ∧
      ip'.host.icmp = ip.host.icmp := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ (ip : StackDriven.IpState R MB), ip.host = host → IpLiveBounds ip floor →
        (∀ e ∈ liveAddrs4 ip, Addr4Ok (liveAddrs4 ip) e) →
        let ip' : StackDriven.IpState R MB := { ip with host := r.1 }
        ∃ es₁ : List IpConfigEv,
          (∀ ev ∈ es₁, ∀ e, ev ≠ .normal e) ∧
          IpLiveBounds ip' floor ∧ IpConfigAuxPreserved ip ip' ∧
          (∀ e ∈ liveAddrs4 ip', Addr4Ok (liveAddrs4 ip') e) ∧
          ip'.host.icmp = ip.host.icmp := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ (ip : StackDriven.IpState R MB), ip.host = host → IpLiveBounds ip floor →
          (∀ e ∈ liveAddrs4 ip, Addr4Ok (liveAddrs4 ip) e) →
          let ip' : StackDriven.IpState R MB := { ip with host := r.1 }
          ∃ es₁ : List IpConfigEv,
            (∀ ev ∈ es₁, ∀ e, ev ≠ .normal e) ∧
            IpLiveBounds ip' floor ∧ IpConfigAuxPreserved ip ip' ∧
            (∀ e ∈ liveAddrs4 ip', Addr4Ok (liveAddrs4 ip') e) ∧
            ip'.host.icmp = ip.host.icmp)
      (Loop.answers_admissible5 _) ?_
    intro rec ih host link bcasts cnt i r h ip hH hbi hOk
    dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, hbr, h⟩ := Library.bind_ok_inv h
      have hh2 : host2 = host1 := by
        cases added with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
        | true =>
          simp only [↓reduceIte] at hbr
          obtain ⟨⟨h0, _, _⟩, hsub, hbr⟩ := Library.bind_ok_inv hbr
          have hh0 : h0 = host1 := by
            split at hsub
            · obtain ⟨_, _, hsub⟩ := Library.bind_ok_inv hsub
              obtain ⟨⟨_, _⟩, _, hsub⟩ := Library.bind_ok_inv hsub
              exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm.trans hh0
      obtain ⟨link1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨added', ip1, -, hcall1, -, hb1, hicmp1, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hT1, hF1, -⟩ := apply_add4_exact hbi cidr
      have hIpStep : applyIpRoutesCall ip (.add4 cidr) = ok { ip with host := host1 } := by
        simp only [applyIpRoutesCall, hH, hadd, Std.bind_ok]; rfl
      have hIp1Eq : ip1 = { ip with host := host1 } := Result.ok_injective (hcall1.symm.trans hIpStep)
      subst hIp1Eq
      have hAux1 : IpConfigAuxPreserved ip { ip with host := host1 } := by
        rw [← hH] at hadd; exact add4_preserves_aux hadd
      have hOk1 : ∀ e ∈ liveAddrs4 { ip with host := host1 },
          Addr4Ok (liveAddrs4 { ip with host := host1 }) e := by
        cases added' with
        | true => exact (hT1 rfl).2
        | false => rw [hF1 rfl]; exact hOk
      obtain ⟨es2, hSil2, hb2, hAux2, hOk2, hicmp2⟩ :=
        ih host2 link1 bcasts1 cnt1 i1 r h { ip with host := host1 } hh2.symm hb1 hOk1
      refine ⟨.add4 cidr added' :: es2, ?_, hb2, hAux1.trans hAux2, hOk2, hicmp2.trans hicmp1⟩
      intro ev hev e
      rcases List.mem_cons.mp hev with rfl | hmem
      · exact fun hc => IpConfigEv.noConfusion hc
      · exact hSil2 ev hmem e
    · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
      have hEq : ({ ip with host := host } : StackDriven.IpState R MB) = ip := by
        cases ip; simp only [← hH]
      exact ⟨[], by simp, by rw [hEq]; exact hbi, by rw [hEq]; exact .refl ip,
        by rw [hEq]; exact hOk, by rw [hEq]⟩
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run ip hHost hb hV4Ok

/-- Complete unconditional post-commit native snapshot of `out.ip` after
`Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out)`. -/
structure IpConfiguredPostCommit
    (before : Stack R MB) (addrs6 : Array Cidr6 8#usize) (addrs6_len : Usize)
    (routing : Routing) (out : Stack R MB) (floor : Nat := 576) : Prop where
  aux : IpConfigAuxPreserved before.ip out.ip
  bounds : IpLiveBounds out.ip floor
  configEq : out.ip.host.config =
    { before.ip.host.config with
      gateway4 := routing.gateway4
      gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
  v4Ok : ∀ e ∈ liveAddrs4 out.ip, Addr4Ok (liveAddrs4 out.ip) e
  v6Empty : out.ip.host.v6_len = 0#usize
  liveAddrs6Empty : liveAddrs6 out.ip = []
  gateway4Eq : liveGateway4 out.ip = routing.gateway4
  gateway6Eq : liveGateway6 out.ip = IpLayerSix.gatewayOf out.ip.host.six
  sixLenEq : out.ip.host.six.len.val = min addrs6_len.val 8
  sixGatewayEq : out.ip.host.six.gateway = routing.gateway6
  sixChangesEq : out.ip.host.six.changes = core.num.U64.wrapping_add before.ip.host.six.changes 1#u64
  sixAddrsEq : out.ip.host.six.addresses.val.take out.ip.host.six.len.val =
    addrs6.val.take out.ip.host.six.len.val
  sixAssignedFalse : out.ip.host.six.assigned.val.take out.ip.host.six.len.val =
    List.replicate out.ip.host.six.len.val false
  sixDeprecatedFalse : out.ip.host.six.deprecated.val.take out.ip.host.six.len.val =
    List.replicate out.ip.host.six.len.val false
  sixValid : ∀ e ∈ out.ip.host.six.addresses.val.take out.ip.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  routes4LenEq : out.ip.host.routes4_len.val =
    min routing.routes4_len.val (min 8 before.ip.host.route_limits.1.val)
  routes6LenEq : out.ip.host.routes6_len.val =
    min routing.routes6_len.val (min 8 before.ip.host.route_limits.2.val)
  routes4Eq : liveRoutes4 out.ip = routing.routes4.val.take out.ip.host.routes4_len.val
  routes6Eq : liveRoutes6 out.ip = routing.routes6.val.take out.ip.host.routes6_len.val
  redirect4Cleared : out.ip.host.redirect4_set = false ∧ out.ip.host.redirect4_gw = 0#u32
  last4Cleared : out.ip.host.last4 = (0#u32, none)
  last6Cleared : out.ip.host.last6 = (0#u128, 0#u128, none) ∧
    out.ip.host.last6_until = core.num.U64.MAX
  pmtu4Cleared : out.ip.host.has_pmtu4 = false ∧ ∀ row ∈ out.ip.host.pmtu4.val, row = NO_PMTU4
  payloadMax4 : out.ip.host.payload_max.1.val = before.ip.host.config.mtu.val - 20
  payloadMax6 : out.ip.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 before.ip.host - 40) 65535

private theorem stack_configure_post_commit_native_with_events
    {floor : Nat} {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {fs : List StackBoundary.Frame}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (hb : IpLiveBounds before.ip floor)
    (howed : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp fs) :
    ∃ es₂ : List IpConfigEv,
      (∀ ev ∈ es₂, ∀ e, ev ≠ .normal e) ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out floor ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
        (fs.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])) ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
        (fs.filterMap (revalidate_frame6_static (liveGateway6 out.ip) [] (liveRoutes6 out.ip)
          (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now))) := by
  obtain ⟨⟨steps⟩, -, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨_, len6, s4Slice, s6Slice, _, host1, _, _, _, _, _, _, _, host2, ip1, ip2, _,
    _, hLen6, _, hS6, hValid, _, hLoop1, _, _, _, _, hRoutes, hConfigured, hConfigure6, _, _, _, hIpEq⟩
  rw [← hIpEq] at hConfigure6
  have hLen6Val : len6.val = min addrs6_len.val 8 := address_count_spec hLen6
  obtain ⟨hS6Val, hS6Len⟩ := array_take_slice_spec hS6 (by omega)
  have hS6Valid : ∀ e ∈ s6Slice.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
    obtain ⟨b, hbV, hSpec⟩ := Library.ok_of_spec (addrs_valid_spec (StackEffect.Tx.ipMem R MB) s4Slice s6Slice)
    have hEqB : b = true := Result.ok_injective (hbV.symm.trans hValid)
    exact (hSpec hEqB).2
  obtain ⟨_, hv0, -, -, -, -, -, hicmp0, -, hb0⟩ := apply_clearAddrs4_exact hb
  set ip0 : StackDriven.IpState R MB := { before.ip with host := { before.ip.host with v4_len := 0#usize } }
  have hAux0 : IpConfigAuxPreserved before.ip ip0 :=
    applyIpRoutesCall_preserves_aux hb howed (ic := .clearAddrs4) rfl
  obtain ⟨es1, hSil1, hb1, hAux1, hV4Ok1, hicmp1⟩ :=
    configure_loop1_native_aux_and_v4_ok hLoop1 rfl hb0 (by rw [hv0]; intro _ hm; cases hm)
  set ipL1 : StackDriven.IpState R MB := { ip0 with host := host1 }
  obtain ⟨_, hgwVal, hv4Gw, -, -, -, -, hicmpGw, -, hbGw⟩ := apply_setRouter4_exact hb1 routing.gateway4
  set ipGw : StackDriven.IpState R MB :=
    { ipL1 with host := { host1 with config := { host1.config with gateway4 := routing.gateway4 } } }
  have hAuxGw : IpConfigAuxPreserved ipL1 ipGw :=
    applyIpRoutesCall_preserves_aux hb1 (by rw [hicmp1, hicmp0]; exact howed)
      (ic := .setRouter4 routing.gateway4) rfl
  obtain ⟨ipR, hR, -, hbR, hr4lR, hr6lR, hr4R, hr6R, hicmpR, hcfgR, hv4R, hv4lR, -, -, -, -, -, -, -⟩ :=
    apply_installRoutes_exact hbGw routing
  have hInstCall : applyIpRoutesCall ipGw (.installRoutes routing) = ok { before.ip with host := host2 } := by
    unfold applyIpRoutesCall
    change Std.bind (install_routes _ routing) (fun h' => ok { before.ip with host := h' }) = _
    rw [hRoutes, Std.bind_ok]
  have hipR : ipR = { before.ip with host := host2 } := Result.ok_injective (hR.symm.trans hInstCall)
  subst hipR
  have hAuxR : IpConfigAuxPreserved ipGw { before.ip with host := host2 } :=
    applyIpRoutesCall_preserves_aux hbGw (by rw [hicmpGw, hicmp1, hicmp0]; exact howed) hInstCall
  obtain ⟨ipC, hC, -, hbC, hredC, hredGwC, hpmC, hlast4C, _, hAllNoC, hpay4C, hpay6C, hicmpC, hcfgC,
    hv4C, hv4lC, -, -, hr4C, hr4lC, hr6C, hr6lC, hsixC⟩ := apply_configured_exact hbR
  have hipC : ipC = ip1 := Result.ok_injective (hC.symm.trans hConfigured)
  subst ipC
  have hAuxC : IpConfigAuxPreserved { before.ip with host := host2 } ip1 :=
    applyIpRoutesCall_preserves_aux hbR (by rw [hicmpR, hicmpGw, hicmp1, hicmp0]; exact howed)
      (ic := .configured) hConfigured
  have hAux4 : IpConfigAuxPreserved before.ip { before.ip with host := host2 } :=
    ((hAux0.trans hAux1).trans hAuxGw).trans hAuxR
  have hAux5 : IpConfigAuxPreserved before.ip ip1 := hAux4.trans hAuxC
  have how1 : Owes (StackEffect.Tx.ipMem R MB) ip1.host.icmp fs := by
    rw [hicmpC, hicmpR, hicmpGw, hicmp1, hicmp0]; exact howed
  obtain ⟨ip6, h6, -, hb6, hSixLen6, hSixGw6, -, hSixCh6, hSixAddrs6, hSixAs6, hSixDp6, hv6Empty6,
    hgw6Eq6, hLast6_6, hLast6U6, hv4_6, hgw4_6, hr4_6, hr6_6, howStatic6, howLegacy6⟩ :=
    apply_configure6_exact_static hbC how1 before.last_now s6Slice routing.gateway6
  have hip6 : ip6 = out.ip := Result.ok_injective (h6.symm.trans hConfigure6)
  subst ip6
  obtain ⟨hAux6, hRedSet6, hRedGw6, hLast4_6, hHasP4_6, hPmtu4_6, hPay6⟩ :=
    configure6_preserves_aux_and_caches hbC how1 hConfigure6
  have hAuxAll : IpConfigAuxPreserved before.ip out.ip := hAux5.trans hAux6
  have hSixLenOut : out.ip.host.six.len.val = min addrs6_len.val 8 := by
    rw [hSixLen6, hS6Len, hLen6Val]; omega
  have hSixAddrsOut : out.ip.host.six.addresses.val.take out.ip.host.six.len.val =
      addrs6.val.take out.ip.host.six.len.val := by
    rw [hSixAddrs6, hS6Val, List.take_take, Nat.min_eq_left (by omega)]
  have hV4EqOut : liveAddrs4 out.ip = liveAddrs4 ipL1 := by
    rw [hv4_6]; change ip1.host.v4.val.take ip1.host.v4_len.val = _
    rw [hv4C, hv4lC, hv4R, hv4lR]; exact hv4Gw
  have hGw4Out : liveGateway4 out.ip = routing.gateway4 := by
    rw [hgw4_6]; change ip1.host.config.gateway4 = _; rw [hcfgC, hcfgR]
  have hV6Zero : out.ip.host.v6_len = 0#usize := by
    have hLen : (liveAddrs6 out.ip).length = 0 := by rw [hv6Empty6]; rfl
    have hV6Le : out.ip.host.v6_len.val ≤ out.ip.host.v6.val.length := by
      have h4 : (4#usize : Usize).val = 4 := rfl
      have := hb6.v6Len; have := out.ip.host.v6.property; omega
    simp only [liveAddrs6, List.length_take, Nat.min_eq_left hV6Le] at hLen
    exact UScalar.eq_of_val_eq hLen
  have hK6 := ip_configure6_keeps hConfigure6
  have hR4LenOut : out.ip.host.routes4_len.val =
      min routing.routes4_len.val (min 8 before.ip.host.route_limits.1.val) := by
    rw [hK6.2.2.2.1, hr4lC, hr4lR, hAux1.routeLimitsEq]
  have hR6LenOut : out.ip.host.routes6_len.val =
      min routing.routes6_len.val (min 8 before.ip.host.route_limits.2.val) := by
    rw [hK6.2.2.2.2.1, hr6lC, hr6lR, hAux1.routeLimitsEq]
  have hR4EqOut : liveRoutes4 out.ip = routing.routes4.val.take out.ip.host.routes4_len.val := by
    change host2.routes4.val.take host2.routes4_len.val = routing.routes4.val.take host2.routes4_len.val at hr4R
    rw [hr4_6]; change ip1.host.routes4.val.take ip1.host.routes4_len.val = _
    rw [hr4C, hr4lC, hr4R, hK6.2.2.2.1, hr4lC]
  have hR6EqOut : liveRoutes6 out.ip = routing.routes6.val.take out.ip.host.routes6_len.val := by
    change host2.routes6.val.take host2.routes6_len.val = routing.routes6.val.take host2.routes6_len.val at hr6R
    rw [hr6_6]; change ip1.host.routes6.val.take ip1.host.routes6_len.val = _
    rw [hr6C, hr6lC, hr6R, hK6.2.2.2.2.1, hr6lC]
  have hNow1 : ip1.host.now = before.ip.host.now := hAux5.stable.2.2.2.2.1
  have hSixChBefore : ip1.host.six.changes = before.ip.host.six.changes := by
    have hK1 := configure_loop1_keeps hLoop1
    have hKR := install_routes_keeps hRoutes
    have hSixEq : host2.six = before.ip.host.six :=
      hKR.2.2.2.2.2.2.2.2.trans hK1.2.2.2.2.2.2.2.2.2.1
    rw [hsixC]; exact congrArg Configured6.changes hSixEq
  have hConfigEq : out.ip.host.config =
      { before.ip.host.config with
        gateway4 := routing.gateway4
        gateway6 := IpLayerSix.gatewayOf out.ip.host.six } := by
    rw [hAuxAll.configEq_of_gateways]
    change { before.ip.host.config with
        gateway4 := liveGateway4 out.ip, gateway6 := liveGateway6 out.ip } = _
    rw [hGw4Out, hgw6Eq6]
  have hSixValidOut : ∀ e ∈ out.ip.host.six.addresses.val.take out.ip.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
    intro e he; rw [hSixAddrs6] at he; exact hS6Valid e (List.mem_of_mem_take he)
  let es₂ : List IpConfigEv := .clearAddrs4 :: es1 ++ [.setRouter4 routing.gateway4,
    .installRoutes (liveRoutes4 { before.ip with host := host2 }) (liveRoutes6 { before.ip with host := host2 }),
    .configured host2.redirect4_set host2.has_pmtu4,
    .configure6 before.last_now (s6Slice.val.take (min s6Slice.length 8)) routing.gateway6]
  have hSilAll : ∀ ev ∈ es₂, ∀ e, ev ≠ .normal e := by
    intro ev hev e
    simp only [es₂, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | h1) | rfl | rfl | rfl | rfl
    · exact fun hc => IpConfigEv.noConfusion hc
    · exact hSil1 ev h1 e
    · exact fun hc => IpConfigEv.noConfusion hc
    · exact fun hc => IpConfigEv.noConfusion hc
    · exact fun hc => IpConfigEv.noConfusion hc
    · exact fun hc => IpConfigEv.noConfusion hc
  refine ⟨es₂, hSilAll, {
    aux := hAuxAll
    bounds := hb6
    configEq := hConfigEq
    v4Ok := by rw [hV4EqOut]; exact hV4Ok1
    v6Empty := hV6Zero
    liveAddrs6Empty := hv6Empty6
    gateway4Eq := hGw4Out
    gateway6Eq := hgw6Eq6
    sixLenEq := hSixLenOut
    sixGatewayEq := hSixGw6
    sixChangesEq := by rw [hSixCh6, hSixChBefore]
    sixAddrsEq := hSixAddrsOut
    sixAssignedFalse := hSixAs6
    sixDeprecatedFalse := hSixDp6
    sixValid := hSixValidOut
    routes4LenEq := hR4LenOut
    routes6LenEq := hR6LenOut
    routes4Eq := hR4EqOut
    routes6Eq := hR6EqOut
    redirect4Cleared := ⟨hRedSet6.trans hredC, hRedGw6.trans hredGwC⟩
    last4Cleared := hLast4_6.trans hlast4C
    last6Cleared := ⟨hLast6_6, hLast6U6⟩
    pmtu4Cleared := ⟨hHasP4_6.trans hpmC, by rw [hPmtu4_6]; exact hAllNoC⟩
    payloadMax4 := by rw [hPay6, hpay4C, hAux4.mtuEq]
    payloadMax6 := by rw [hPay6, hpay6C, hAux4.hostMtu6Eq] },
    howLegacy6, by rw [← hNow1]; exact howStatic6⟩

/-- Pure native full-commit field and ICMP FIFO theorem for
`Stack.configure before ... = ok (true, out)` (unconditional on routes,
`addrs6_len`, live owed ICMP, and live reassembly). -/
theorem stack_configure_post_commit_native
    {floor : Nat} {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {fs : List StackBoundary.Frame}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (hb : IpLiveBounds before.ip floor)
    (howed : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp fs) :
    IpConfiguredPostCommit before addrs6 addrs6_len routing out floor ∧
    Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
      (fs.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])) ∧
    Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
      (fs.filterMap (revalidate_frame6_static (liveGateway6 out.ip) [] (liveRoutes6 out.ip)
        (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now))) := by
  obtain ⟨_, -, post, howL, howS⟩ := stack_configure_post_commit_native_with_events hcfg hb howed
  exact ⟨post, howL, howS⟩

/-- Full-commit `IpConfigRelBody` + `IpConfiguredPostCommit` + ICMP FIFO theorem
for `Stack.configure before ... = ok (true, out)`: preserves the exact `q`,
`liveOwed` revalidation, and `Kept (ipConfigRfc ...)` reading history. -/
theorem stack_configure_post_commit_body
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (body : IpConfigRelBody hosts ctor before.ip g₂ h₂ q liveOwed) :
    ∃ es₂,
      IpConfigRelBody hosts ctor out.ip (g₂ ++ es₂) h₂ q
        (liveOwed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])) ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
        (liveOwed.filterMap (revalidate_frame6_static (liveGateway6 out.ip) [] (liveRoutes6 out.ip)
          (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now))) := by
  obtain ⟨es₂, hSil, post, howLegacy, howStatic⟩ :=
    stack_configure_post_commit_native_with_events hcfg body.bounds body.live_owed
  exact ⟨es₂, ipConfig_step_staged_list body hSil post.aux.stable post.bounds howLegacy, post, howStatic⟩

/-- Top-level Slice 1 full-commit theorem from `IpConfigRel`: proves exact
post-commit fields, revalidated ICMP FIFO (both `revalidate_frame6` and
`revalidate_frame6_static`), and preserved `IpConfigRel` / `Kept (ipConfigRfc ...)`
reading history unconditionally across `Stack.configure ... = ok (true, out)`. -/
theorem stack_configure_post_commit_fields
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpConfigRel hosts ctor before.ip g₂ h₂) :
    ∃ es₂ q liveOwed,
      IpConfigRelBody hosts ctor out.ip (g₂ ++ es₂) h₂ q
        (liveOwed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])) ∧
      IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp liveOwed ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
        (liveOwed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])) ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
        (liveOwed.filterMap (revalidate_frame6_static (liveGateway6 out.ip) [] (liveRoutes6 out.ip)
          (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now))) := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨es₂, body', post, howStatic⟩ := stack_configure_post_commit_body hcfg body
  exact ⟨es₂, q, liveOwed, body', ⟨q, _, body'⟩, post, body.live_owed, body'.live_owed, howStatic⟩

end PostCommitFields

#print axioms stack_configure_post_commit_native
#print axioms stack_configure_post_commit_body
#print axioms stack_configure_post_commit_fields

end StackGlue.Poll
