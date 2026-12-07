import FictionetStack.Groups.error_taken
import FictionetStack.Groups.Stack_udp_max_sizes
import StackProofs.Lemmas.Clock
import IpLayer.Step.PathTooBig

/-! # Transport-validated Path MTU handoff and aging in `stack`

Characterizes `fictionet_stack.error_taken`, `fictionet_stack.is_error`, and the
end-to-end Stack path from accepted transport error (`error_taken`) through
`Stack.advance_clock` to `Stack.udp_max_sizes` on nonempty IPv4 and IPv6 caches:
- When the upper layer returns no `TooBig` report (`too_big_taken = ok (none, _)`),
  `error_taken` leaves `ip` untouched.
- When the upper layer returns `some t`, `error_taken` passes `t` to
  `Ip.path_too_big`.
- Across `Stack.advance_clock` and `Stack.udp_max_sizes`, a learned IPv4 or
  IPv6 path MTU stays lowered before expiry and returns to the link MTU once
  its configured expiry interval has elapsed. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackEffect

abbrev StackIp :=
  fictionet_layer_ip.Ip IpArena
    (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize)
    (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize)
    (Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Array U8 7280#usize)
    (Array fictionet_layer_ip.icmp.Message 2#usize)
    (Array U8 3000#usize)
    (Array fictionet_layer_ip.PathMtu4 61#usize)
    (Array fictionet_layer_ip.Pmtu6 61#usize)

abbrev stackMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

/-- `error_taken` leaves `ip` (and its path MTU tables) untouched when the upper
layer accepted no `TooBig` report. -/
theorem error_taken_none {U : Type _} (inst : Upper U)
    (ip : StackIp) (upper upper1 : U) (now : U64)
    (hnone : inst.too_big_taken upper = ok (none, upper1)) :
    fictionet_stack.error_taken inst ip upper now = ok (ip, upper1) := by
  unfold fictionet_stack.error_taken
  simp only [hnone, bind_ok]
  rfl

/-- `error_taken` invokes `Ip.path_too_big` on `t` when the upper layer accepted
a `TooBig` report `some t`. -/
theorem error_taken_some {U : Type _} (inst : Upper U)
    (ip ip1 : StackIp) (upper upper1 : U) (now : U64)
    (t : fictionet_interface_datagrams.TooBig)
    (hsome : inst.too_big_taken upper = ok (some t, upper1))
    (hptb : fictionet_layer_ip.Ip.path_too_big stackMem ip now t = ok ip1) :
    fictionet_stack.error_taken inst ip upper now = ok (ip1, upper1) := by
  unfold fictionet_stack.error_taken
  simp only [hsome, bind_ok]
  change (do
    let ip1 ← fictionet_layer_ip.Ip.path_too_big stackMem ip now t
    ok (ip1, upper1)) = ok (ip1, upper1)
  rw [hptb, bind_ok]

/-- `is_error` returns `true` only for `Up.Upward (Upward.Error _ _)`. -/
theorem is_error_eq
    (record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    fictionet_stack.is_error record =
      ok (match record with
          | .Upward (.Error _ _) => true
          | _ => false) := by
  unfold fictionet_stack.is_error
  cases record with
  | Upward u => cases u <;> rfl
  | ProbeDue _ _ => rfl

/-- IPv4 source address passed by `Stack.udp_max_sizes` to `Ip.max_sizes4`. -/
def local4Of (loc : fictionet_core.addresses.Address) : U32 :=
  match loc with
  | .V4 b => core.num.U32.from_be_bytes b
  | .V6 _ => 0#u32

/-- `Stack.udp_max_sizes` for an IPv4 remote address reads its send size from
`Ip.max_sizes4`. -/
theorem udp_max_sizes_v4_of_ip (s : Stack) (loc : fictionet_core.addresses.Address)
    (d : Array U8 4#usize) (tos : U8) (recv send : U32)
    (hmax : Ip.max_sizes4 stackMem s.ip s.last_now
      (local4Of loc, core.num.U32.from_be_bytes d, tos) = ok (recv, send)) :
    ∃ rSz sSz : Usize,
      Stack.udp_max_sizes s loc (.V4 d) tos = ok (rSz, sSz) ∧
      rSz.val = recv.val ∧ sSz.val = send.val := by
  unfold Stack.udp_max_sizes
  cases loc with
  | V4 b =>
    dsimp only [local4Of] at hmax
    simp only [bind_ok, lift]
    rw [hmax, bind_ok]
    simp only [Std.uncurry_apply_pair]
    exact ⟨UScalar.cast .Usize recv, UScalar.cast .Usize send, rfl,
      U32.cast_Usize_val_eq recv, U32.cast_Usize_val_eq send⟩
  | V6 b =>
    dsimp only [local4Of] at hmax
    simp only [bind_ok, lift]
    rw [hmax, bind_ok]
    simp only [Std.uncurry_apply_pair]
    exact ⟨UScalar.cast .Usize recv, UScalar.cast .Usize send, rfl,
      U32.cast_Usize_val_eq recv, U32.cast_Usize_val_eq send⟩

/-- `Stack.udp_max_sizes` for an IPv6 remote address reads its send size from
`Ip.max_sizes6`. -/
theorem udp_max_sizes_v6_of_ip (s : Stack) (loc : fictionet_core.addresses.Address)
    (d : Array U8 16#usize) (tos : U8) (recv send : U32)
    (hmax : Ip.max_sizes6 stackMem s.ip (core.num.U128.from_be_bytes d) = ok (recv, send)) :
    ∃ rSz sSz : Usize,
      Stack.udp_max_sizes s loc (.V6 d) tos = ok (rSz, sSz) ∧
      rSz.val = recv.val ∧ sSz.val = send.val := by
  unfold Stack.udp_max_sizes
  simp only [lift, bind_ok]
  rw [hmax, bind_ok]
  simp only [Std.uncurry_apply_pair]
  exact ⟨UScalar.cast .Usize recv, UScalar.cast .Usize send, rfl,
    U32.cast_Usize_val_eq recv, U32.cast_Usize_val_eq send⟩

/-- End-to-end Stack IPv4 Path MTU update, clock advance, and send sizing on a
nonempty cache: an accepted transport `TooBig` with an announced MTU strictly
below the current limit lowers `Stack.udp_max_sizes` while elapsed time stays
below `expiry4`, and `Stack.advance_clock` at or past `eff + expiry4` restores
the link MTU in `Stack.udp_max_sizes`. -/
theorem stack_error_taken_v4_clock_and_sizing {U : Type _} (inst : Upper U)
    (s : Stack) (upper upper1 : U) (now tHold tExp : U64)
    (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 4#usize) (total headerLen : U16)
    (loc : fictionet_core.addresses.Address) (tos : U8)
    (hinv : IpLayerPmtu.PmtuInv stackMem s.ip)
    (hpos : 0 < s.ip.host.path_mtu_entries.1.val)
    (hsome : inst.too_big_taken upper = ok (some t, upper1))
    (hd : t.destination = .V4 d)
    (hq : t.quoted = (total, headerLen))
    (huni : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0 ∧
            (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127 ∧
            (core.num.U32.from_be_bytes d).val / 2 ^ 28 < 14)
    (hgt68 : 68 < total.val) (hgthdr : headerLen.val < total.val)
    (hnonzero : (UScalar.cast .U16 t.mtu : U16) ≠ 0#u16)
    (hless : (UScalar.cast .U16 t.mtu : U16) < total)
    (hholdBound :
      let eff := max s.ip.host.now.val (min now.val (U64.max - 1))
      let holdNow := max tHold.val now.val
      max eff (min holdNow (U64.max - 1)) - eff < s.ip.host.config.path_mtu_expiry_ms.1.val)
    (hexpLt : tExp.val < U64.max)
    (hexpBound :
      max s.ip.host.now.val (min now.val (U64.max - 1)) +
        s.ip.host.config.path_mtu_expiry_ms.1.val ≤ tExp.val) :
    let dst := core.num.U32.from_be_bytes d
    let mtu := core.cmp.impls.OrdU16.max (UScalar.cast .U16 t.mtu) 68#u16
    ∃ ip1 entries0 entries1 sHold nHold sExp nExp rHold sHoldSz rExp sExpSz,
      fictionet_stack.error_taken inst s.ip upper now = ok (ip1, upper1) ∧
      IpLayerPmtu.PmtuInv stackMem ip1 ∧
      IpLayerPmtu.Pmtu4View stackMem s.ip.host entries0 ∧
      IpLayerPmtu.Pmtu4View stackMem ip1.host entries1 ∧
      (mtu.val < (IpLayerPmtu.ipv4CacheAt entries0 s.ip.host.path_mtu_entries.1.val
          ip1.host.now s.ip.host.config.path_mtu_expiry_ms.1).limit
          s.ip.host.config.mtu.val dst.bv →
       Stack.advance_clock { s with ip := ip1, last_now := now } tHold = ok (nHold, sHold) ∧
       Stack.udp_max_sizes sHold loc (.V4 d) tos = ok (rHold, sHoldSz) ∧
       sHoldSz.val = min (s.ip.host.config.mtu.val - 20) (mtu.val - 20) ∧
       Stack.advance_clock sHold tExp = ok (nExp, sExp) ∧
       Stack.udp_max_sizes sExp loc (.V4 d) tos = ok (rExp, sExpSz) ∧
       sExpSz.val = s.ip.host.config.mtu.val - 20) := by
  dsimp only
  let dst := core.num.U32.from_be_bytes d
  let mtu := core.cmp.impls.OrdU16.max (UScalar.cast .U16 t.mtu) 68#u16
  obtain ⟨eff, h1, htick⟩ := IpLayerHost.host_tick_val stackMem s.ip.host now
  have hh1 := htick.host_eq
  subst hh1
  have heffLt : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [htick.eff_val]; omega
  have hexp4Pos : 0 < s.ip.host.config.path_mtu_expiry_ms.1.val := by
    have := hinv.expiry4Min; omega
  have hmtuFloor : 68 ≤ mtu.val := by
    unfold mtu core.cmp.impls.OrdU16.max
    change 68 ≤ (if 68#u16 < (UScalar.cast .U16 t.mtu : U16) then UScalar.cast .U16 t.mtu else 68#u16).val
    split_ifs with h
    · have : 68 < (UScalar.cast .U16 t.mtu : U16).val := h; omega
    · decide
  obtain ⟨entries0, view0, bounds0⟩ := hinv.pmtu4
  obtain ⟨out, entries1, post⟩ := IpLayerPmtu.lower_pmtu4_observed stackMem hinv.memLaws
    { s.ip.host with now := eff } dst mtu s.ip.host.config.mtu.val
    (by have := hinv.mtuLo; omega) hinv.mtuHi hinv.payload4 hmtuFloor hexp4Pos entries0 view0 bounds0
  let ip1 : StackIp := { s.ip with host := out }
  have hptb : Ip.path_too_big stackMem s.ip now t = ok ip1 := by
    unfold Ip.path_too_big
    rw [htick.run, bind_ok, hd]
    change Std.bind (lift (core.num.U32.from_be_bytes d)) (fun i => do
      let h2 ← v4.lower_path stackMem { s.ip.host with now := eff } i t
      ok { s.ip with host := h2 }) = ok ip1
    rw [lift, bind_ok,
      IpLayerV4.lower_path_announced_eq stackMem { s.ip.host with now := eff } dst t
        total headerLen huni hq hgt68 hgthdr hnonzero hless,
      post.run, bind_ok]
  have hnow1 : out.now = eff := by rw [post.frame]
  have hcfg1 : out.config = s.ip.host.config := by rw [post.frame]
  have hcnt1 : out.path_mtu_entries.1 = s.ip.host.path_mtu_entries.1 := by rw [post.frame]
  have hinv1 : IpLayerPmtu.PmtuInv stackMem ip1 := by
    refine
      { memLaws := hinv.memLaws
        mtuLo := by dsimp only [ip1]; rw [post.frame]; exact hinv.mtuLo
        mtuHi := by dsimp only [ip1]; rw [post.frame]; exact hinv.mtuHi
        payload4 := by dsimp only [ip1]; rw [post.frame]; exact hinv.payload4
        mtu6Le := by dsimp only [ip1]; rw [post.frame]; exact hinv.mtu6Le
        nowBelowMax := by dsimp only [ip1]; rw [hnow1]; exact heffLt
        expiry4Min := by dsimp only [ip1]; rw [post.frame]; exact hinv.expiry4Min
        expiry6Min := by dsimp only [ip1]; rw [post.frame]; exact hinv.expiry6Min
        reasmDataBound := hinv.reasmDataBound
        pmtu4 := ⟨entries1, post.view, by simpa only [ip1, hcfg1] using post.bounds⟩
        pmtu6 := by dsimp only [ip1]; rw [post.frame]; exact hinv.pmtu6 }
  have het := error_taken_some inst s.ip ip1 upper upper1 now t hsome hptb
  let s1 : Stack := { s with ip := ip1, last_now := now }
  obtain ⟨hHold, hclkHold, hHoldFrame, _, hHoldActive⟩ := StackClock.advance_clock_spec s1 tHold
  let nHold := StackClock.maxU64 tHold now
  let sHold : Stack := { s1 with last_now := nHold, ip := { ip1 with host := hHold } }
  obtain ⟨hExp, hclkExp, hExpFrame, _, hExpActive⟩ := StackClock.advance_clock_spec sHold tExp
  let nExp := StackClock.maxU64 tExp nHold
  let sExp : Stack := { sHold with last_now := nExp, ip := { sHold.ip with host := hExp } }
  let src : U32 := local4Of loc
  by_cases hlt :
      mtu.val < (IpLayerPmtu.ipv4CacheAt entries0 s.ip.host.path_mtu_entries.1.val
        ip1.host.now s.ip.host.config.path_mtu_expiry_ms.1).limit
        s.ip.host.config.mtu.val dst.bv
  · have hupd : IpLayerPmtu.lower4Updated entries0 s.ip.host.path_mtu_entries.1.val
        s.ip.host.config.mtu.val eff s.ip.host.config.path_mtu_expiry_ms.1 dst mtu :=
      ⟨hpos, Or.inl (by simpa [ip1, hnow1] using hlt)⟩
    have hslot1 : IpLayerPmtu.pathSlot4 entries1 s.ip.host.path_mtu_entries.1.val dst = ⟨dst, mtu, eff⟩ :=
      post.slot_on_update hupd
    have hhas1 : out.has_pmtu4 = true := by
      cases h : out.has_pmtu4
      · exfalso
        have hemp := post.view.empty h
        have hzero : (IpLayerPmtu.pathSlot4 entries1 out.path_mtu_entries.1.val dst).mtu = 0#u16 := by
          unfold IpLayerPmtu.pathSlot4
          rw [List.getD_eq_getElem?_getD]
          cases hg : (entries1.val.take out.path_mtu_entries.1.val)[dst.val % out.path_mtu_entries.1.val]? with
          | none => rfl
          | some row => exact hemp row (List.mem_of_getElem? hg)
        rw [hcnt1, hslot1] at hzero
        have : mtu.val = 0 := congrArg UScalar.val hzero
        omega
      · rfl
    have hHoldActive' : (s1.ip.host.has_pmtu4 || s1.ip.host.has_pmtu6) = true := by
      simp [s1, ip1, hhas1]
    have hHoldNowVal : hHold.now.val = max (min nHold.val (U64.max - 1)) eff.val := by
      simpa [s1, ip1, hnow1, nHold] using hHoldActive hHoldActive'
    have hnHoldVal : nHold.val = max tHold.val now.val := by
      unfold nHold StackClock.maxU64
      by_cases h : tHold < now
      · have hlt' : tHold.val < now.val := h
        simp [h, Nat.max_eq_right (Nat.le_of_lt hlt')]
      · have hge' : now.val ≤ tHold.val := by
          have : ¬ tHold.val < now.val := h; omega
        simp [h, Nat.max_eq_left hge']
    have hHoldLt : hHold.now.val < U64.max := by rw [hHoldNowVal]; omega
    have hinvHold : IpLayerPmtu.PmtuInv stackMem sHold.ip := by
      change IpLayerPmtu.PmtuInv stackMem { ip1 with host := hHold }
      rw [hHoldFrame]
      exact hinv1.withNow hHold.now hHoldLt
    have viewHold : IpLayerPmtu.Pmtu4View stackMem sHold.ip.host entries1 := by
      change IpLayerPmtu.Pmtu4View stackMem hHold entries1
      rw [hHoldFrame]
      exact post.view
    have hcntH : sHold.ip.host.path_mtu_entries.1 = s.ip.host.path_mtu_entries.1 := by
      change hHold.path_mtu_entries.1 = _; rw [hHoldFrame, hcnt1]
    have hcfgH : sHold.ip.host.config = s.ip.host.config := by
      change hHold.config = _; rw [hHoldFrame, hcfg1]
    obtain ⟨ansHold, hmsHold, _, hsendHold⟩ :=
      IpLayerPmtu.max_sizes4_native stackMem sHold.ip sHold.last_now (src, dst, tos)
        hinvHold.mtuLo hinvHold.mtuHi hinvHold.payload4 entries1 viewHold
    have hholdProp : IpLayerPmtu.holds4
        (IpLayerPmtu.pathSlot4 entries1 sHold.ip.host.path_mtu_entries.1.val dst)
        dst sHold.ip.host.now sHold.ip.host.config.path_mtu_expiry_ms.1 := by
      rw [hcntH, hcfgH, hslot1]
      refine ⟨fun hz => by
        dsimp only at hz
        have hzv : mtu.val = 0 := congrArg UScalar.val hz
        omega, rfl, ?_⟩
      change hHold.now.val - eff.val < s.ip.host.config.path_mtu_expiry_ms.1.val
      rw [hHoldNowVal, hnHoldVal, Nat.max_comm, htick.eff_val]
      exact hholdBound
    rw [ite_eq_left hholdProp, hcntH, hcfgH, hslot1] at hsendHold
    dsimp only at hsendHold
    obtain ⟨rHold, sHoldSz, hudpHold, _, hsHoldVal⟩ :=
      udp_max_sizes_v4_of_ip sHold loc d tos ansHold.1 ansHold.2 hmsHold
    have hExpActive' : (sHold.ip.host.has_pmtu4 || sHold.ip.host.has_pmtu6) = true := by
      have hhasH : sHold.ip.host.has_pmtu4 = out.has_pmtu4 := by
        change hHold.has_pmtu4 = _; rw [hHoldFrame]
      simp [hhasH, hhas1]
    have hExpNowVal : hExp.now.val = max (min nExp.val (U64.max - 1)) sHold.ip.host.now.val :=
      hExpActive hExpActive'
    have hnExpGe : tExp.val ≤ nExp.val := by
      unfold nExp StackClock.maxU64
      by_cases h : tExp < nHold
      · have hlt' : tExp.val < nHold.val := h; simp [h]; omega
      · simp [h]
    have hExpLt : hExp.now.val < U64.max := by rw [hExpNowVal]; have := hinvHold.nowBelowMax; omega
    have hinvExp : IpLayerPmtu.PmtuInv stackMem sExp.ip := by
      change IpLayerPmtu.PmtuInv stackMem { sHold.ip with host := hExp }
      rw [hExpFrame]
      exact hinvHold.withNow hExp.now hExpLt
    have viewExp : IpLayerPmtu.Pmtu4View stackMem sExp.ip.host entries1 := by
      change IpLayerPmtu.Pmtu4View stackMem hExp entries1
      rw [hExpFrame]
      exact viewHold
    have hcntE : sExp.ip.host.path_mtu_entries.1 = s.ip.host.path_mtu_entries.1 := by
      change hExp.path_mtu_entries.1 = _; rw [hExpFrame, hcntH]
    have hcfgE : sExp.ip.host.config = s.ip.host.config := by
      change hExp.config = _; rw [hExpFrame, hcfgH]
    obtain ⟨ansExp, hmsExp, _, hsendExp⟩ :=
      IpLayerPmtu.max_sizes4_native stackMem sExp.ip sExp.last_now (src, dst, tos)
        hinvExp.mtuLo hinvExp.mtuHi hinvExp.payload4 entries1 viewExp
    have hnotHoldExp : ¬ IpLayerPmtu.holds4
        (IpLayerPmtu.pathSlot4 entries1 sExp.ip.host.path_mtu_entries.1.val dst)
        dst sExp.ip.host.now sExp.ip.host.config.path_mtu_expiry_ms.1 := by
      intro hh
      rw [hcntE, hcfgE, hslot1] at hh
      have hge : eff.val + s.ip.host.config.path_mtu_expiry_ms.1.val ≤ hExp.now.val := by
        rw [hExpNowVal, htick.eff_val]
        have : tExp.val ≤ min nExp.val (U64.max - 1) := by omega
        omega
      have := hh.2.2
      change hExp.now.val - eff.val < s.ip.host.config.path_mtu_expiry_ms.1.val at this
      omega
    rw [ite_eq_right hnotHoldExp, hcfgE] at hsendExp
    obtain ⟨rExp, sExpSz, hudpExp, _, hsExpVal⟩ :=
      udp_max_sizes_v4_of_ip sExp loc d tos ansExp.1 ansExp.2 hmsExp
    refine ⟨ip1, entries0, entries1, sHold, nHold, sExp, nExp, rHold, sHoldSz, rExp, sExpSz,
      het, hinv1, view0, post.view, fun _ => ⟨hclkHold, hudpHold, by rw [hsHoldVal, hsendHold],
        hclkExp, hudpExp, by rw [hsExpVal, hsendExp]⟩⟩
  · refine ⟨ip1, entries0, entries1, sHold, nHold, sExp, nExp, 0#usize, 0#usize, 0#usize, 0#usize,
      het, hinv1, view0, post.view, fun hlt' => absurd hlt' hlt⟩

/-- End-to-end Stack IPv6 Path MTU update, clock advance, and send sizing on a
nonempty cache: an accepted transport `TooBig` (`≥ 1280` and strictly below the
current estimate) lowers `Stack.udp_max_sizes` while elapsed time stays below
`expiry6`, and `Stack.advance_clock` at or past `eff + expiry6` restores the
link MTU in `Stack.udp_max_sizes`. -/
theorem stack_error_taken_v6_clock_and_sizing {U : Type _} (inst : Upper U)
    (s : Stack) (upper upper1 : U) (now tHold tExp : U64)
    (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 16#usize)
    (loc : fictionet_core.addresses.Address) (tos : U8)
    (hinv : IpLayerPmtu.PmtuInv stackMem s.ip)
    (hpos : 0 < s.ip.host.path_mtu_entries.2.val)
    (hsome : inst.too_big_taken upper = ok (some t, upper1))
    (hd : t.destination = .V6 d)
    (h1280 : 1280 ≤ t.mtu.val)
    (hholdBound :
      let eff := max s.ip.host.now.val (min now.val (U64.max - 1))
      let holdNow := max tHold.val now.val
      max eff (min holdNow (U64.max - 1)) - eff < s.ip.host.config.path_mtu_expiry_ms.2.val)
    (hexpLt : tExp.val < U64.max)
    (hexpBound :
      max s.ip.host.now.val (min now.val (U64.max - 1)) +
        s.ip.host.config.path_mtu_expiry_ms.2.val ≤ tExp.val) :
    let dst := core.num.U128.from_be_bytes d
    ∃ ip1 entries0 entries1 sHold nHold sExp nExp rHold sHoldSz rExp sExpSz,
      fictionet_stack.error_taken inst s.ip upper now = ok (ip1, upper1) ∧
      IpLayerPmtu.PmtuInv stackMem ip1 ∧
      IpLayerPmtu.Pmtu6View stackMem s.ip.host entries0 ∧
      IpLayerPmtu.Pmtu6View stackMem ip1.host entries1 ∧
      (t.mtu.val < IpLayerPmtu.activeEstimate6 s.ip.host entries0 ip1.host.now dst →
       Stack.advance_clock { s with ip := ip1, last_now := now } tHold = ok (nHold, sHold) ∧
       Stack.udp_max_sizes sHold loc (.V6 d) tos = ok (rHold, sHoldSz) ∧
       sHoldSz.val = min (t.mtu.val - 40) s.ip.host.payload_max.2.val ∧
       Stack.advance_clock sHold tExp = ok (nExp, sExp) ∧
       Stack.udp_max_sizes sExp loc (.V6 d) tos = ok (rExp, sExpSz) ∧
       sExpSz.val = s.ip.host.payload_max.2.val) := by
  dsimp only
  let dst := core.num.U128.from_be_bytes d
  obtain ⟨ip1, entries0, entries1, hptb, hinv1, view0, view1, hnow1, _, hlow1, _, _, _⟩ :=
    IpLayerPmtu.ip_path_too_big_v6_spec stackMem s.ip hinv now t d hd
  have hframe1 : ip1 = { s.ip with
      host := { s.ip.host with
        now := ip1.host.now, pmtu6 := ip1.host.pmtu6, has_pmtu6 := ip1.host.has_pmtu6 } } := by
    unfold Ip.path_too_big at hptb
    obtain ⟨⟨eff0, h0⟩, htick, hrest⟩ := Library.bind_ok_inv hptb
    obtain ⟨eff, h1, htpost⟩ := IpLayerHost.host_tick_val stackMem s.ip.host now
    rw [htpost.run, Result.ok.injEq, Prod.mk.injEq] at htick
    obtain ⟨rfl, rfl⟩ := htick
    rw [htpost.host_eq, hd] at hrest
    simp only [lift, bind_ok] at hrest
    have hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN := by
      change v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val
      have h1280v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
      rw [U32.cast_Usize_val_eq, h1280v]; omega
    simp only [hge, ↓reduceIte] at hrest
    obtain ⟨h2, htb, hok⟩ := Library.bind_ok_inv hrest
    obtain rfl := Result.ok_injective hok
    have hmtu32 : s.ip.host.config.mtu.val < 2 ^ 32 := by have := hinv.mtuHi; omega
    obtain ⟨out, _, post⟩ := IpLayerPmtu.too_big6_spec stackMem hinv.memLaws
      { s.ip.host with now := eff } eff dst t.mtu hmtu32 hpos entries0 view0
    rw [post.run, Result.ok.injEq] at htb
    have hf := post.frame
    rw [htb] at hf
    have hnow2 : h2.now = eff := by rw [hf]
    rw [← hnow2] at hf
    exact congrArg (fun x => { s.ip with host := x }) hf
  have hcfg1 : ip1.host.config = s.ip.host.config := by rw [hframe1]
  have hcnt1 : ip1.host.path_mtu_entries.2 = s.ip.host.path_mtu_entries.2 := by rw [hframe1]
  have hpmax1 : ip1.host.payload_max.2 = s.ip.host.payload_max.2 := by rw [hframe1]
  have het := error_taken_some inst s.ip ip1 upper upper1 now t hsome hptb
  let s1 : Stack := { s with ip := ip1, last_now := now }
  obtain ⟨hHold, hclkHold, hHoldFrame, _, hHoldActive⟩ := StackClock.advance_clock_spec s1 tHold
  let nHold := StackClock.maxU64 tHold now
  let sHold : Stack := { s1 with last_now := nHold, ip := { ip1 with host := hHold } }
  obtain ⟨hExp, hclkExp, hExpFrame, _, hExpActive⟩ := StackClock.advance_clock_spec sHold tExp
  let nExp := StackClock.maxU64 tExp nHold
  let sExp : Stack := { sHold with last_now := nExp, ip := { sHold.ip with host := hExp } }
  by_cases hlt : t.mtu.val < IpLayerPmtu.activeEstimate6 s.ip.host entries0 ip1.host.now dst
  · obtain ⟨hhas1, htbl1⟩ := hlow1 h1280 hpos hlt
    have hidxLt : dst.val % s.ip.host.path_mtu_entries.2.val <
        (entries0.val.take s.ip.host.path_mtu_entries.2.val).length := by
      rw [List.length_take_of_le view0.fits]
      exact Nat.mod_lt _ hpos
    have hslot1 : IpLayerPmtu.slot (entries1.val.take s.ip.host.path_mtu_entries.2.val)
        (dst.val % s.ip.host.path_mtu_entries.2.val) = ⟨t.mtu, ip1.host.now⟩ := by
      rw [htbl1, IpLayerPmtu.slot_set_self _ hidxLt ⟨t.mtu, ip1.host.now⟩]
    have hHoldActive' : (s1.ip.host.has_pmtu4 || s1.ip.host.has_pmtu6) = true := by
      simp [s1, hhas1]
    have hHoldNowVal : hHold.now.val = max (min nHold.val (U64.max - 1)) ip1.host.now.val := by
      simpa [s1, nHold] using hHoldActive hHoldActive'
    have hnHoldVal : nHold.val = max tHold.val now.val := by
      unfold nHold StackClock.maxU64
      by_cases h : tHold < now
      · have hlt' : tHold.val < now.val := h
        simp [h, Nat.max_eq_right (Nat.le_of_lt hlt')]
      · have hge' : now.val ≤ tHold.val := by
          have : ¬ tHold.val < now.val := h; omega
        simp [h, Nat.max_eq_left hge']
    have hHoldLt : hHold.now.val < U64.max := by
      rw [hHoldNowVal]; have := hinv1.nowBelowMax; omega
    have hinvHold : IpLayerPmtu.PmtuInv stackMem sHold.ip := by
      change IpLayerPmtu.PmtuInv stackMem { ip1 with host := hHold }
      rw [hHoldFrame]
      exact hinv1.withNow hHold.now hHoldLt
    have viewHold : IpLayerPmtu.Pmtu6View stackMem sHold.ip.host entries1 := by
      change IpLayerPmtu.Pmtu6View stackMem hHold entries1
      rw [hHoldFrame]
      exact view1
    obtain ⟨pHold, hpHold, hpHoldVal⟩ := IpLayerPmtu.payload_max6_native stackMem sHold.ip.host entries1 viewHold dst
    have hcntH : sHold.ip.host.path_mtu_entries.2 = s.ip.host.path_mtu_entries.2 := by
      change hHold.path_mtu_entries.2 = _; rw [hHoldFrame, hcnt1]
    have hcfgH : sHold.ip.host.config = s.ip.host.config := by
      change hHold.config = _; rw [hHoldFrame, hcfg1]
    have hpmaxH : sHold.ip.host.payload_max.2 = s.ip.host.payload_max.2 := by
      change hHold.payload_max.2 = _; rw [hHoldFrame, hpmax1]
    have hholdProp : IpLayerPmtu.holds6Spec
        (IpLayerPmtu.slot (entries1.val.take sHold.ip.host.path_mtu_entries.2.val)
          (dst.val % sHold.ip.host.path_mtu_entries.2.val))
        sHold.ip.host.now sHold.ip.host.config.path_mtu_expiry_ms.2 := by
      rw [hcntH, hcfgH, hslot1]
      refine ⟨by dsimp only; omega, ?_⟩
      change hHold.now.val - ip1.host.now.val < s.ip.host.config.path_mtu_expiry_ms.2.val
      rw [hHoldNowVal, hnHoldVal, Nat.max_comm, hnow1]
      exact hholdBound
    rw [ite_eq_left hholdProp, hcntH, hslot1, hpmaxH] at hpHoldVal
    dsimp only at hpHoldVal
    obtain ⟨recvHold, hmsHold⟩ :=
      IpLayerPmtu.max_sizes6_of_payload_max6 stackMem sHold.ip dst pHold hinvHold.reasmDataBound hpHold
    obtain ⟨rHold, sHoldSz, hudpHold, _, hsHoldVal⟩ :=
      udp_max_sizes_v6_of_ip sHold loc d tos recvHold pHold hmsHold
    have hExpActive' : (sHold.ip.host.has_pmtu4 || sHold.ip.host.has_pmtu6) = true := by
      have hhasH : sHold.ip.host.has_pmtu6 = ip1.host.has_pmtu6 := by
        change hHold.has_pmtu6 = _; rw [hHoldFrame]
      simp [hhasH, hhas1]
    have hExpNowVal : hExp.now.val = max (min nExp.val (U64.max - 1)) sHold.ip.host.now.val :=
      hExpActive hExpActive'
    have hnExpGe : tExp.val ≤ nExp.val := by
      unfold nExp StackClock.maxU64
      by_cases h : tExp < nHold
      · have hlt' : tExp.val < nHold.val := h; simp [h]; omega
      · simp [h]
    have hExpLt : hExp.now.val < U64.max := by
      rw [hExpNowVal]; have := hinvHold.nowBelowMax; omega
    have hinvExp : IpLayerPmtu.PmtuInv stackMem sExp.ip := by
      change IpLayerPmtu.PmtuInv stackMem { sHold.ip with host := hExp }
      rw [hExpFrame]
      exact hinvHold.withNow hExp.now hExpLt
    have viewExp : IpLayerPmtu.Pmtu6View stackMem sExp.ip.host entries1 := by
      change IpLayerPmtu.Pmtu6View stackMem hExp entries1
      rw [hExpFrame]
      exact viewHold
    obtain ⟨pExp, hpExp, hpExpVal⟩ := IpLayerPmtu.payload_max6_native stackMem sExp.ip.host entries1 viewExp dst
    have hcntE : sExp.ip.host.path_mtu_entries.2 = s.ip.host.path_mtu_entries.2 := by
      change hExp.path_mtu_entries.2 = _; rw [hExpFrame, hcntH]
    have hcfgE : sExp.ip.host.config = s.ip.host.config := by
      change hExp.config = _; rw [hExpFrame, hcfgH]
    have hpmaxE : sExp.ip.host.payload_max.2 = s.ip.host.payload_max.2 := by
      change hExp.payload_max.2 = _; rw [hExpFrame, hpmaxH]
    have hnotHoldExp : ¬ IpLayerPmtu.holds6Spec
        (IpLayerPmtu.slot (entries1.val.take sExp.ip.host.path_mtu_entries.2.val)
          (dst.val % sExp.ip.host.path_mtu_entries.2.val))
        sExp.ip.host.now sExp.ip.host.config.path_mtu_expiry_ms.2 := by
      intro hh
      rw [hcntE, hcfgE, hslot1] at hh
      have hge : ip1.host.now.val + s.ip.host.config.path_mtu_expiry_ms.2.val ≤ hExp.now.val := by
        rw [hExpNowVal, hnow1]
        have : tExp.val ≤ min nExp.val (U64.max - 1) := by omega
        omega
      have := hh.2
      change hExp.now.val - ip1.host.now.val < s.ip.host.config.path_mtu_expiry_ms.2.val at this
      omega
    rw [ite_eq_right hnotHoldExp, hpmaxE] at hpExpVal
    obtain ⟨recvExp, hmsExp⟩ :=
      IpLayerPmtu.max_sizes6_of_payload_max6 stackMem sExp.ip dst pExp hinvExp.reasmDataBound hpExp
    obtain ⟨rExp, sExpSz, hudpExp, _, hsExpVal⟩ :=
      udp_max_sizes_v6_of_ip sExp loc d tos recvExp pExp hmsExp
    refine ⟨ip1, entries0, entries1, sHold, nHold, sExp, nExp, rHold, sHoldSz, rExp, sExpSz,
      het, hinv1, view0, view1, fun _ => ⟨hclkHold, hudpHold, by rw [hsHoldVal, hpHoldVal],
        hclkExp, hudpExp, by rw [hsExpVal, hpExpVal]⟩⟩
  · refine ⟨ip1, entries0, entries1, sHold, nHold, sExp, nExp, 0#usize, 0#usize, 0#usize, 0#usize,
      het, hinv1, view0, view1, fun hlt' => absurd hlt' hlt⟩

end StackEffect
