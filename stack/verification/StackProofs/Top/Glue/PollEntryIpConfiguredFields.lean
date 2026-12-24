import StackProofs.Top.Glue.PollEntryIpConfiguredStageFields
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! What `Stack.configure self ... = ok (true, out)` leaves in the IP layer.

`IpConfiguredPostCommit` gives the fields of the returned IP state: the addresses, routes
and routers asked for, the IPv6 address state and path MTUs kept, and the Redirect that
stands or is gone. `NativeStackConfigureStages.rechecked` gives the messages still owed:
the two native rechecks, each on the host it ran on. Nothing here asks what the state was
before the call, whether messages were owed, or whether `any_ip` is on. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open IpLayerSix (reportedSix installedSix configure6_answers)

set_option autoImplicit false

namespace StackGlue.Poll

section PostCommitFields

variable {R MB : Usize}

private theorem iface_max_addr_count_eq : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
  unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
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
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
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

/-- The messages owed after a native configuration, of those owed before: the IPv4 recheck
on the host with the new addresses and routes and the Redirect put back or not, then the
IPv6 recheck on the host with its IPv6 addresses installed. -/
noncomputable def NativeStackConfigureStages.rechecked {before out : Stack R MB}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (frames : List StackBoundary.Frame) : List StackBoundary.Frame :=
  let clock := core.cmp.impls.OrdU64.max before.last_now before.ip.host.now
  IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB)
    { out.ip.host with icmp := stages.gatewaySet.host.icmp } .V6 clock
    (IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB) stages.gw.kept .V4 clock frames)

/-- The fields of `out.ip` after
`Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out)`. -/
structure IpConfiguredPostCommit
    (before : Stack R MB) (addrs6 : Array Cidr6 8#usize) (addrs6_len : Usize)
    (routing : fictionet_layer_ip.given.Routing) (out : Stack R MB) (floor : Nat := 576) : Prop where
  aux : IpConfigAuxPreserved before.ip out.ip
  bounds : IpLiveBounds out.ip floor
  configEq : out.ip.host.config =
    { before.ip.host.config with
      gateway4 := routing.gateway4
      gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
  v4Ok : ∀ e ∈ liveAddrs4 out.ip, Addr4Ok (liveAddrs4 out.ip) e
  addrs6Eq : liveAddrs6 out.ip =
    installedSix out.ip.host.six (min 4 out.ip.host.address_limits.2.val)
  addrs6Held : liveAddrs6 out.ip =
    IpLayerSix.heldSix before.ip.host.six (min 4 before.ip.host.address_limits.2.val)
      (addrs6.val.take (min addrs6_len.val 8))
  gateway6Held : liveGateway6 out.ip =
    if routing.gateway6.val = 0 then before.ip.host.six.router else routing.gateway6
  gateway4Eq : liveGateway4 out.ip = routing.gateway4
  gateway6Eq : liveGateway6 out.ip = IpLayerSix.gatewayOf out.ip.host.six
  sixLenEq : out.ip.host.six.len.val = min addrs6_len.val 8
  sixGatewayEq : out.ip.host.six.gateway = routing.gateway6
  sixChangesEq : out.ip.host.six.changes = core.num.U64.wrapping_add before.ip.host.six.changes 1#u64
  sixAddrsEq : out.ip.host.six.addresses.val.take out.ip.host.six.len.val =
    addrs6.val.take out.ip.host.six.len.val
  sixAssigned : out.ip.host.six.assigned.val.take out.ip.host.six.len.val =
    (addrs6.val.take out.ip.host.six.len.val).map fun cidr =>
      (reportedSix before.ip.host.six cidr.address).1
  sixDeprecated : out.ip.host.six.deprecated.val.take out.ip.host.six.len.val =
    (addrs6.val.take out.ip.host.six.len.val).map fun cidr =>
      (reportedSix before.ip.host.six cidr.address).2
  sixValid : ∀ e ∈ out.ip.host.six.addresses.val.take out.ip.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  routes4LenEq : out.ip.host.routes4_len.val =
    min routing.routes4_len.val (min 8 before.ip.host.route_limits.1.val)
  routes6LenEq : out.ip.host.routes6_len.val =
    min routing.routes6_len.val (min 8 before.ip.host.route_limits.2.val)
  routes4Eq : liveRoutes4 out.ip = routing.routes4.val.take out.ip.host.routes4_len.val
  routes6Eq : liveRoutes6 out.ip = routing.routes6.val.take out.ip.host.routes6_len.val
  redirect : out.ip.host.redirect4_set = false ∨ redirOf out.ip.host = redirOf before.ip.host
  redirectGateway : out.ip.host.redirect4_set = true →
    bcastHop4 (liveAddrs4 out.ip) out.ip.host.redirect4_gw = false
  last4Cleared : out.ip.host.last4 = (0#u32, none)
  last6Cleared : out.ip.host.last6 = (0#u128, 0#u128, none) ∧
    out.ip.host.last6_until = core.num.U64.MAX
  pmtu4Kept : out.ip.host.has_pmtu4 = before.ip.host.has_pmtu4 ∧
    out.ip.host.pmtu4 = before.ip.host.pmtu4
  payloadMax4 : out.ip.host.payload_max.1.val = before.ip.host.config.mtu.val - 20
  payloadMax6 : out.ip.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 before.ip.host - 40) 65535

/-- `Ip::configure6` counts one change of the IPv6 addresses. -/
private theorem configure6_counts_change {ip after : StackDriven.IpState R MB} {floor : Nat}
    (bounds : IpLiveBounds ip floor) {frames : List StackBoundary.Frame}
    (owed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames)
    {now : U64} {addrs6 : Slice Cidr6} {router6 : U128}
    (run : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip now addrs6 router6 = ok after) :
    after.host.six.changes = core.num.U64.wrapping_add ip.host.six.changes 1#u64 ∧
    after.host.last6_until = core.num.U64.MAX := by
  obtain ⟨other, post⟩ := configure6_answers (StackEffect.Tx.ipMem R MB) bounds.memLaws ip now addrs6 router6
    bounds.sixLen (places := ip.host.v6.to_slice) (routes := ip.host.routes6.to_slice) rfl rfl frames owed bounds.icmpCountHalf
  obtain rfl : other = after := Result.ok_injective (post.run.symm.trans run)
  exact ⟨post.changes, congrArg (fun state : StackDriven.IpState R MB => state.host.last6_until) post.frame⟩

private theorem stack_configure_post_commit_native_with_events
    {floor : Nat} {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {fs : List StackBoundary.Frame}
    (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
    (hb : IpLiveBounds before.ip floor)
    (howed : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp fs) :
    ∃ es₂ : List IpConfigEv,
      (∀ ev ∈ es₂, ∀ e, ev ≠ .normal e) ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out floor ∧
      Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp (stages.rechecked fs) := by
  have hLen6Val : stages.len6.val = min addrs6_len.val 8 := address_count_spec stages.length6
  obtain ⟨hS6Val, hS6Len⟩ := array_take_slice_spec stages.prefix6 (by omega)
  have hS6Valid : ∀ e ∈ stages.valid6.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
    obtain ⟨b, hbV, hSpec⟩ := Library.ok_of_spec
      (addrs_valid_spec (StackEffect.Tx.ipMem R MB) stages.valid4 stages.valid6)
    exact (hSpec.mp (Result.ok_injective (hbV.symm.trans stages.valid))).2
  -- the Redirect is taken out
  let ipT : StackDriven.IpState R MB := { before.ip with host := stages.hostTaken }
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := ipT }) stages.takeRedirect
  have takenHost : stages.hostTaken = { before.ip.host with redirect4_set := false } := by
    rcases took with ⟨off, _, same⟩ | ⟨_, same, _⟩
    · have same' : stages.hostTaken = before.ip.host := same
      rw [same', ← off]
    · exact same
  have hCallT : applyIpRoutesCall before.ip (.takeRedirect4 before.last_now) = ok ipT := by
    simp only [applyIpRoutesCall, stages.takeRedirect, bind_ok]; rfl
  have hAuxT := applyIpRoutesCall_preserves_aux hb howed hCallT
  have hbT : IpLiveBounds ipT floor := by
    show IpLiveBounds { before.ip with host := stages.hostTaken } floor
    rw [takenHost]
    exact ⟨hb.memLaws, hb.v4Len, hb.v6Len, hb.routes4Len, hb.routes6Len, hb.sixLen, hb.mtuGe, hb.mtuLe,
      hb.mtu6Ge, hb.mtu6Le, hb.icmpCountHalf⟩
  have ringT : ipT.host.icmp = before.ip.host.icmp := by
    show stages.hostTaken.icmp = _; rw [takenHost]
  have sixT : ipT.host.six = before.ip.host.six := by
    show stages.hostTaken.six = _; rw [takenHost]
  -- addresses, router and routes
  obtain ⟨_, hv0, -, -, -, -, -, hicmp0, -, hb0⟩ := apply_clearAddrs4_exact hbT
  set ip0 : StackDriven.IpState R MB := { ipT with host := { ipT.host with v4_len := 0#usize } }
  have hAux0 : IpConfigAuxPreserved ipT ip0 :=
    applyIpRoutesCall_preserves_aux hbT (by rw [ringT]; exact howed) (ic := .clearAddrs4) rfl
  obtain ⟨es1, hSil1, hb1, hAux1, hV4Ok1, hicmp1⟩ :=
    configure_loop1_native_aux_and_v4_ok stages.address4 rfl hb0 (by rw [hv0]; intro _ hm; cases hm)
  set ipL1 : StackDriven.IpState R MB := { ip0 with host := stages.hostV4 }
  obtain ⟨ipR, hR, -, hbR, hr4lR, hr6lR, hr4R, hr6R, hicmpR, hcfgR, hv4R, hv4lR, -, -, -, -, -, -, -⟩ :=
    apply_installRoutes_exact hb1 routing
  have hInstCall : applyIpRoutesCall ipL1 (.installRoutes routing) =
      ok { before.ip with host := stages.routed } := by
    unfold applyIpRoutesCall
    change Std.bind (install_routes _ routing) (fun h' => ok { before.ip with host := h' }) = _
    rw [stages.routes, Std.bind_ok]
  have hipR : ipR = { before.ip with host := stages.routed } := Result.ok_injective (hR.symm.trans hInstCall)
  subst hipR
  have hAuxR : IpConfigAuxPreserved ipL1 { before.ip with host := stages.routed } :=
    applyIpRoutesCall_preserves_aux hb1 (by rw [hicmp1, hicmp0, ringT]; exact howed) hInstCall
  obtain ⟨ipC, hC, -, hbC, hredC, -, hpmC, hlast4C, _, hrowsC, hpay4C, hpay6C, hicmpC, hcfgC,
    hv4C, hv4lC, -, -, hr4C, hr4lC, hr6C, hr6lC, hsixC⟩ := apply_configured_exact hbR
  have hipC : ipC = stages.configured := Result.ok_injective (hC.symm.trans stages.configureIp)
  subst ipC
  have howC : Owes (StackEffect.Tx.ipMem R MB) stages.configured.host.icmp fs := by
    rw [hicmpC, hicmpR, hicmp1, hicmp0, ringT]; exact howed
  have hAuxC : IpConfigAuxPreserved { before.ip with host := stages.routed } stages.configured :=
    applyIpRoutesCall_preserves_aux hbR (by rw [hicmpR, hicmp1, hicmp0, ringT]; exact howed)
      (ic := .configured) stages.configureIp
  have hAuxToC : IpConfigAuxPreserved before.ip stages.configured :=
    (((hAuxT.trans hAux0).trans hAux1).trans hAuxR).trans hAuxC
  -- the gateway is written
  obtain ⟨_, _, _, -, -, -, -, hicmpW, -, hbW⟩ := apply_setRouter4_exact hbC routing.gateway4
  set ipW : StackDriven.IpState R MB := { stages.configured with host := stages.configuredWritten }
  have hAuxW : IpConfigAuxPreserved stages.configured ipW :=
    applyIpRoutesCall_preserves_aux hbC howC (ic := .setRouter4 routing.gateway4) rfl
  have howW : Owes (StackEffect.Tx.ipMem R MB) ipW.host.icmp fs := howC
  -- the Redirect is put back or not
  let ipK : StackDriven.IpState R MB := { stages.configured with host := stages.gw.kept }
  have hCallK : applyIpRoutesCall ipW (.keepRedirect4 before.last_now stages.redirect) = ok ipK := by
    unfold applyIpRoutesCall
    change Std.bind (Host.keep_redirect4 _ stages.configuredWritten before.last_now stages.redirect)
      (fun h' => ok { ipW with host := h' }) = _
    rw [stages.keepConfigured, Std.bind_ok]
  have hAuxK := applyIpRoutesCall_preserves_aux hbW howW hCallK
  have kept := keep_redirect4_host_readback stages.keepConfigured
  have keptSame : ∃ s d tos on gw, stages.gw.kept = { stages.configuredWritten with
      redirect4_src := s, redirect4_dst := d, redirect4_tos := tos, redirect4_set := on, redirect4_gw := gw } := by
    rcases kept with same | ⟨r, _, _, _, _, _, _, same⟩
    · exact ⟨stages.configured.host.redirect4_src, stages.configured.host.redirect4_dst,
        stages.configured.host.redirect4_tos, stages.configured.host.redirect4_set,
        stages.configured.host.redirect4_gw, same⟩
    · exact ⟨r.source, r.destination, r.tos, true, r.gateway, same⟩
  have redirectK : stages.gw.kept.redirect4_set = false ∨
      redirOf stages.gw.kept = redirOf before.ip.host := by
    rcases kept with same | ⟨r, learned, _, _, _, _, _, same⟩
    · left
      have same' : stages.gw.kept = stages.configuredWritten := same
      rw [same']; exact hredC
    · right
      rcases took with ⟨_, none, _⟩ | ⟨on, _, router, _, some'⟩
      · rw [none] at learned; cases learned
      · rw [some'] at learned
        have key := Option.some.inj learned
        have same' : stages.gw.kept = { stages.configuredWritten with
          redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
          redirect4_set := true, redirect4_gw := r.gateway } := same
        rw [same', ← key]
        simp [redirOf, on]
  have gatewayK : stages.gw.kept.redirect4_set = true →
      bcastHop4 (liveAddrs4 stages.configured) stages.gw.kept.redirect4_gw = false := by
    intro on
    rcases kept with same | ⟨r, _, _, _, unicast, _, _, same⟩
    · have same' : stages.gw.kept = stages.configuredWritten := same
      rw [same'] at on
      have off : stages.configuredWritten.redirect4_set = false := hredC
      rw [off] at on; cases on
    · have same' : stages.gw.kept = { stages.configuredWritten with
        redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
        redirect4_set := true, redirect4_gw := r.gateway } := same
      obtain ⟨answer, run, meaning⟩ := Library.ok_of_spec (broadcast_hop4_spec (StackEffect.Tx.ipMem R MB)
        stages.configuredWritten stages.configuredWritten.v4.to_slice rfl
        (by simpa [Array.to_slice, Slice.length, NativeStackConfigureStages.configuredWritten] using hbC.v4Len)
        r.gateway)
      have no : answer = false := Result.ok_injective (run.symm.trans unicast)
      rw [same']
      rw [no] at meaning
      simpa [liveAddrs4, Array.val_to_slice, NativeStackConfigureStages.configuredWritten] using meaning.symm
  obtain ⟨s, d, tos, on, gw, keptEq⟩ := keptSame
  have ringK : stages.gw.kept.icmp = before.ip.host.icmp := (stages.keeps_owed_before_recheck stages.gw)
  have howK : Owes (StackEffect.Tx.ipMem R MB) ipK.host.icmp fs := by
    show Owes _ stages.gw.kept.icmp fs; rw [ringK]; exact howed
  have hbK : IpLiveBounds ipK floor := by
    show IpLiveBounds { stages.configured with host := stages.gw.kept } floor
    rw [keptEq]
    exact ⟨hbC.memLaws, hbC.v4Len, hbC.v6Len, hbC.routes4Len, hbC.routes6Len, hbC.sixLen, hbC.mtuGe,
      hbC.mtuLe, hbC.mtu6Ge, hbC.mtu6Le, hbC.icmpCountHalf⟩
  -- the IPv4 recheck
  obtain ⟨_, recheckFrame, recheckCount, _, _, howV4⟩ := IpLayerDropTo.native_revalidate_owed_of_run
    (StackEffect.Tx.ipMem R MB) hb.memLaws before.last_now .V4 fs howK hbK.icmpCountHalf stages.recheckKept
  let ipV : StackDriven.IpState R MB := beforeSix stages
  have hCallV : applyIpRoutesCall ipK (.recheckOwedV4 before.last_now) = ok ipV := by
    simp only [applyIpRoutesCall, ipK, stages.recheckKept, bind_ok]
    exact congrArg ok stages.gatewaySetEq.symm
  have hAuxV := applyIpRoutesCall_preserves_aux hbK howK hCallV
  have frame : stages.gatewaySet.host = { stages.configuredWritten with
      redirect4_src := s, redirect4_dst := d, redirect4_tos := tos, redirect4_set := on,
      redirect4_gw := gw, icmp := stages.gatewaySet.host.icmp } := by
    have same : stages.gatewaySet.host = { stages.gw.kept with icmp := stages.gatewaySet.host.icmp } := recheckFrame
    rw [keptEq] at same; exact same
  have hbV : IpLiveBounds ipV floor := by
    have half := hbK.icmpCountHalf
    have count : stages.gatewaySet.host.icmp.count = stages.gw.kept.icmp.count := recheckCount
    have half' : stages.gatewaySet.host.icmp.count.val + stages.gatewaySet.host.icmp.count.val ≤ Usize.max := by
      rw [count]; exact half
    show IpLiveBounds stages.gatewaySet floor
    rw [stages.gatewaySetEq, frame]
    exact ⟨hbC.memLaws, hbC.v4Len, hbC.v6Len, hbC.routes4Len, hbC.routes6Len, hbC.sixLen, hbC.mtuGe,
      hbC.mtuLe, hbC.mtu6Ge, hbC.mtu6Le, half'⟩
  have hAuxToV : IpConfigAuxPreserved before.ip ipV := ((hAuxToC.trans hAuxW).trans hAuxK).trans hAuxV
  -- the IPv6 addresses and the IPv6 recheck
  obtain ⟨ip6, h6, -, hb6, hSixLen6, hSixGw6, -, hSixAddrs6, hSixAs6, hSixDp6, hv6_6, hgw6Eq6, hLast6_6,
    hv4_6, hgw4_6, hr4_6, hr6_6, how6⟩ :=
    apply_configure6_exact hbV howV4 before.last_now stages.valid6 routing.gateway6
  have hOut : ip6 = out.ip := by
    rw [stages.returned_layers.2.1]; exact Result.ok_injective (h6.symm.trans stages.configure6)
  subst ip6
  have hConfigure6 : Ip.configure6 (StackEffect.Tx.ipMem R MB) ipV before.last_now stages.valid6
      routing.gateway6 = ok out.ip := h6
  obtain ⟨hAux6, hRedSet6, hRedGw6, hLast4_6, hHasP4_6, hPmtu4_6, hPay6⟩ :=
    configure6_preserves_aux_and_caches hbV howV4 hConfigure6
  obtain ⟨hChanges6, hLast6U6⟩ := configure6_counts_change hbV howV4 hConfigure6
  have sixFrame := IpLayerDropTo.native_configure6_field_frame (StackEffect.Tx.ipMem R MB) before.last_now
    stages.valid6 routing.gateway6 hConfigure6
  have hAuxAll : IpConfigAuxPreserved before.ip out.ip := hAuxToV.trans hAux6
  have nowK : stages.gw.kept.now = before.ip.host.now := ((hAuxToC.trans hAuxW).trans hAuxK).stable.2.2.2.2.1
  have nowV : ipV.host.now = before.ip.host.now := hAuxToV.stable.2.2.2.2.1
  -- field readbacks through the two silent stages
  have v4V : ipV.host.v4 = stages.configured.host.v4 := by have e := congrArg Host.v4 frame; exact e
  have v4lV : ipV.host.v4_len = stages.configured.host.v4_len := by have e := congrArg Host.v4_len frame; exact e
  have cfgV : ipV.host.config = { stages.configured.host.config with gateway4 := routing.gateway4 } := by
    have e := congrArg Host.config frame; exact e
  have r4V : ipV.host.routes4 = stages.configured.host.routes4 := by have e := congrArg Host.routes4 frame; exact e
  have r4lV : ipV.host.routes4_len = stages.configured.host.routes4_len := by
    have e := congrArg Host.routes4_len frame; exact e
  have r6V : ipV.host.routes6 = stages.configured.host.routes6 := by have e := congrArg Host.routes6 frame; exact e
  have r6lV : ipV.host.routes6_len = stages.configured.host.routes6_len := by
    have e := congrArg Host.routes6_len frame; exact e
  have sixV : ipV.host.six = stages.configured.host.six := by have e := congrArg Host.six frame; exact e
  have last4V : ipV.host.last4 = stages.configured.host.last4 := by have e := congrArg Host.last4 frame; exact e
  have payV : ipV.host.payload_max = stages.configured.host.payload_max := by
    have e := congrArg Host.payload_max frame; exact e
  have hSixBefore : ipV.host.six = before.ip.host.six := by
    have hK1 := configure_loop1_keeps stages.address4
    have hKR := install_routes_keeps stages.routes
    have hSixEq : stages.routed.six = ipT.host.six :=
      hKR.2.2.2.2.2.2.2.2.trans hK1.2.2.2.2.2.2.2.2.2.1
    rw [sixV, hsixC]; exact hSixEq.trans sixT
  obtain ⟨hHeld6, hGateHeld6⟩ : liveAddrs6 out.ip =
      IpLayerSix.heldSix before.ip.host.six (min 4 before.ip.host.address_limits.2.val)
        (addrs6.val.take (min addrs6_len.val 8)) ∧
      liveGateway6 out.ip =
        if routing.gateway6.val = 0 then before.ip.host.six.router else routing.gateway6 := by
    obtain ⟨other, answers⟩ := configure6_answers (StackEffect.Tx.ipMem R MB) hb.memLaws ipV before.last_now
      stages.valid6 routing.gateway6 hbV.sixLen (places := ipV.host.v6.to_slice)
      (routes := ipV.host.routes6.to_slice) rfl rfl _ howV4 hbV.icmpCountHalf
    obtain rfl : other = out.ip := Result.ok_injective (answers.run.symm.trans hConfigure6)
    obtain ⟨⟨held, read, value⟩, gate⟩ := answers.holds
      (cfg := hostOf ipV.host.config [] stages.valid6.val [] [])
      fun cidr inside => assignable_of_held inside (hS6Valid cidr inside)
    obtain rfl : out.ip.host.v6.to_slice = held := Result.ok_injective read
    have four : ipV.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
    rw [Array.val_to_slice, four, hSixBefore, hAuxToV.addressLimitsEq, hS6Val, List.take_take,
      Nat.min_eq_right (by omega : stages.len6.val ≤ 8), hLen6Val] at value
    rw [hSixBefore] at gate
    exact ⟨value, gate⟩
  have hSixLenOut : out.ip.host.six.len.val = min addrs6_len.val 8 := by
    rw [hSixLen6, hS6Len, hLen6Val]; omega
  have asked : stages.valid6.val.take out.ip.host.six.len.val = addrs6.val.take out.ip.host.six.len.val := by
    rw [hS6Val, List.take_take, Nat.min_eq_left (by omega)]
  have hV4EqOut : liveAddrs4 out.ip = liveAddrs4 ipL1 := by
    rw [hv4_6]; change ipV.host.v4.val.take ipV.host.v4_len.val = _
    rw [v4V, v4lV, hv4C, hv4lC, hv4R, hv4lR]
    rfl
  have hV4C : liveAddrs4 stages.configured = liveAddrs4 out.ip := by
    rw [hV4EqOut]; change stages.configured.host.v4.val.take stages.configured.host.v4_len.val = _
    rw [hv4C, hv4lC, hv4R, hv4lR]
    rfl
  have hGw4Out : liveGateway4 out.ip = routing.gateway4 := by
    rw [hgw4_6]; change ipV.host.config.gateway4 = _; rw [cfgV]
  have hK6 := ip_configure6_keeps hConfigure6
  have hLimits : stages.hostV4.route_limits = before.ip.host.route_limits :=
    ((hAuxT.trans hAux0).trans hAux1).routeLimitsEq
  have hR4LenOut : out.ip.host.routes4_len.val =
      min routing.routes4_len.val (min 8 before.ip.host.route_limits.1.val) := by
    rw [hK6.2.2.2.1, r4lV, hr4lC, hr4lR]
    show min routing.routes4_len.val (min 8 stages.hostV4.route_limits.1.val) = _; rw [hLimits]
  have hR6LenOut : out.ip.host.routes6_len.val =
      min routing.routes6_len.val (min 8 before.ip.host.route_limits.2.val) := by
    rw [hK6.2.2.2.2.1, r6lV, hr6lC, hr6lR]
    show min routing.routes6_len.val (min 8 stages.hostV4.route_limits.2.val) = _; rw [hLimits]
  have hR4EqOut : liveRoutes4 out.ip = routing.routes4.val.take out.ip.host.routes4_len.val := by
    change stages.routed.routes4.val.take stages.routed.routes4_len.val =
      routing.routes4.val.take stages.routed.routes4_len.val at hr4R
    rw [hr4_6]; change ipV.host.routes4.val.take ipV.host.routes4_len.val = _
    rw [r4V, r4lV, hr4C, hr4lC, hr4R, hK6.2.2.2.1, r4lV, hr4lC]
  have hR6EqOut : liveRoutes6 out.ip = routing.routes6.val.take out.ip.host.routes6_len.val := by
    change stages.routed.routes6.val.take stages.routed.routes6_len.val =
      routing.routes6.val.take stages.routed.routes6_len.val at hr6R
    rw [hr6_6]; change ipV.host.routes6.val.take ipV.host.routes6_len.val = _
    rw [r6V, r6lV, hr6C, hr6lC, hr6R, hK6.2.2.2.2.1, r6lV, hr6lC]
  have hConfigEq : out.ip.host.config =
      { before.ip.host.config with
        gateway4 := routing.gateway4
        gateway6 := IpLayerSix.gatewayOf out.ip.host.six } := by
    rw [hAuxAll.configEq_of_gateways]
    change { before.ip.host.config with
        gateway4 := liveGateway4 out.ip, gateway6 := liveGateway6 out.ip } = _
    rw [hGw4Out, hgw6Eq6]
  have hRedirOut : redirOf out.ip.host = redirOf stages.gw.kept := by
    rw [sixFrame]
    show redirOf stages.gatewaySet.host = _
    rw [frame, keptEq]; rfl
  let es₂ : List IpConfigEv := .clearAddrs4 :: es1 ++ [
    .installRoutes (liveRoutes4 { before.ip with host := stages.routed })
      (liveRoutes6 { before.ip with host := stages.routed }),
    .configured stages.routed.redirect4_set stages.routed.has_pmtu4,
    .setRouter4 routing.gateway4,
    .configure6 before.last_now (stages.valid6.val.take (min stages.valid6.length 8)) routing.gateway6]
  have hSilAll : ∀ ev ∈ es₂, ∀ e, ev ≠ .normal e := by
    intro ev hev e
    simp only [es₂, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | hm | rfl | rfl | rfl | rfl
    · exact fun h => IpConfigEv.noConfusion h
    · exact hSil1 ev hm e
    all_goals exact fun h => IpConfigEv.noConfusion h
  refine ⟨es₂, hSilAll, {
    aux := hAuxAll, bounds := hb6, configEq := hConfigEq
    v4Ok := by rw [hV4EqOut]; exact hV4Ok1
    addrs6Eq := by rw [hv6_6, hAux6.addressLimitsEq]
    addrs6Held := hHeld6, gateway6Held := hGateHeld6
    gateway4Eq := hGw4Out, gateway6Eq := hgw6Eq6
    sixLenEq := hSixLenOut, sixGatewayEq := hSixGw6
    sixChangesEq := by rw [hChanges6, hSixBefore]
    sixAddrsEq := hSixAddrs6.trans asked
    sixAssigned := by rw [hSixAs6, asked, hSixBefore]
    sixDeprecated := by rw [hSixDp6, asked, hSixBefore]
    sixValid := fun e he => by rw [hSixAddrs6] at he; exact hS6Valid e (List.mem_of_mem_take he)
    routes4LenEq := hR4LenOut, routes6LenEq := hR6LenOut
    routes4Eq := hR4EqOut, routes6Eq := hR6EqOut
    redirect := by
      rw [hRedirOut, hRedSet6]
      have same : ipV.host.redirect4_set = stages.gw.kept.redirect4_set := by
        show stages.gatewaySet.host.redirect4_set = _; rw [frame, keptEq]
      rw [same]; exact redirectK
    redirectGateway := by
      have sameSet : out.ip.host.redirect4_set = stages.gw.kept.redirect4_set := by
        rw [hRedSet6]; show stages.gatewaySet.host.redirect4_set = _; rw [frame, keptEq]
      have sameGw : out.ip.host.redirect4_gw = stages.gw.kept.redirect4_gw := by
        rw [hRedGw6]; show stages.gatewaySet.host.redirect4_gw = _; rw [frame, keptEq]
      rw [sameSet, sameGw, ← hV4C]; exact gatewayK
    last4Cleared := by rw [hLast4_6, last4V]; exact hlast4C
    last6Cleared := ⟨hLast6_6, hLast6U6⟩
    pmtu4Kept := ⟨stages.keeps_learned_mtu.2.1, stages.keeps_learned_mtu.1⟩
    payloadMax4 := by
      rw [hPay6, payV, hpay4C]
      exact congrArg (fun mtu : Usize => mtu.val - 20)
        (((hAuxT.trans hAux0).trans hAux1).trans hAuxR).mtuEq
    payloadMax6 := by
      rw [hPay6, payV, hpay6C]
      exact congrArg (fun mtu => min (mtu - 40) 65535)
        (((hAuxT.trans hAux0).trans hAux1).trans hAuxR).hostMtu6Eq }, ?_⟩
  rw [nowV] at how6
  have clock : ({ before with ip := ipK } : Stack R MB).ip.host.now = before.ip.host.now := nowK
  simp only [NativeStackConfigureStages.rechecked]
  rw [← nowK] at how6 ⊢
  exact how6

/-- `Stack.configure before ... = ok (true, out)` leaves the fields of
`IpConfiguredPostCommit`, and of the messages owed before those the two native rechecks of
this same run keep. -/
theorem stack_configure_post_commit_native
    {floor : Nat} {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {fs : List StackBoundary.Frame}
    (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
    (hb : IpLiveBounds before.ip floor)
    (howed : Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp fs) :
    IpConfiguredPostCommit before addrs6 addrs6_len routing out floor ∧
    Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp (stages.rechecked fs) := by
  obtain ⟨_, _, post, owes⟩ := stack_configure_post_commit_native_with_events stages hb howed
  exact ⟨post, owes⟩

/-- The same with the relation to the recorded history: no event of the IP host is added,
and the messages owed after are those the two rechecks of this run keep. -/
theorem stack_configure_post_commit_body
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : Whole.State} {liveOwed : List StackBoundary.Frame}
    (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
    (body : IpConfigRelBody hosts ctor before.ip g₂ h₂ q liveOwed) :
    ∃ es₂,
      IpConfigRelBody hosts ctor out.ip (g₂ ++ es₂) h₂ q (stages.rechecked liveOwed) ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out := by
  obtain ⟨es₂, hSil, post, owes⟩ :=
    stack_configure_post_commit_native_with_events stages body.bounds body.live_owed
  exact ⟨es₂, ipConfig_step_staged_list body hSil post.aux.stable post.bounds owes, post⟩

/-- The same from `IpConfigRel` and the successful call. -/
theorem stack_configure_post_commit_fields
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpConfigRel hosts ctor before.ip g₂ h₂) :
    ∃ (stages : NativeStackConfigureStages before addrs4 addrs4_len addrs6 addrs6_len routing out)
      (es₂ : List IpConfigEv) (q : Whole.State) (liveOwed : List StackBoundary.Frame),
      IpConfigRelBody hosts ctor out.ip (g₂ ++ es₂) h₂ q (stages.rechecked liveOwed) ∧
      IpConfiguredPostCommit before addrs6 addrs6_len routing out ∧
      Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp liveOwed := by
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨es₂, after, post⟩ := stack_configure_post_commit_body stages body
  exact ⟨stages, es₂, q, liveOwed, after, post, body.live_owed⟩

end PostCommitFields

#print axioms stack_configure_post_commit_native
#print axioms stack_configure_post_commit_body
#print axioms stack_configure_post_commit_fields

end StackGlue.Poll
