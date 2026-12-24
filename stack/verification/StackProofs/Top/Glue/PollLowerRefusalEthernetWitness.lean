import LinkLayer.Top.NextHop
import StackProofs.Top.Glue.PollLowerRefusalBranchLeaves
import StackProofs.Top.Glue.PollLowerPrepare

/-! Concrete verified native Ethernet state witness for the refused-IP-head
ready-successor branch in `tx.Stack.prepare_lower`.

This module constructs an explicit 1500-byte Ethernet `Stack` satisfying
`LowerStackReady`, `addresses_len = 1`, `icmp.count = 4`, and `icmp.len = 2`
(slot 0 directed to an ARP-failed neighbour `10.0.0.2`, slot 1 directed to an
ARP-resolved neighbour `10.0.0.3`, with `Link.prepare` idle) and proves
`∃ after, tx.Stack.prepare_lower s = ok (none, after) ∧ ¬ NetworkPrepareQuiet after`.
This is a direct native state witness and does not claim a constructor-to-state
ingress/timeout trace. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem array_as_ref_ok {α : Type} {n : Usize} (a : Array α n) :
    Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

private def witnessTick : U64 := 10#u64
private def witnessLocalIp : U32 := 167772161#u32
private def witnessFailedIpBytes : Array U8 4#usize := Array.make 4#usize [10#u8, 0#u8, 0#u8, 2#u8]
private def witnessReadyIpBytes : Array U8 4#usize := Array.make 4#usize [10#u8, 0#u8, 0#u8, 3#u8]
private def witnessFailedIp : U32 := core.num.U32.from_be_bytes witnessFailedIpBytes
private def witnessReadyIp : U32 := core.num.U32.from_be_bytes witnessReadyIpBytes
private def witnessLocalMac : Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
private def witnessReadyMac : Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8]
private def witnessZeroMsgBytes : Array U8 6000#usize := Array.repeat 6000#usize 0#u8
private def witnessZeroReasmBytes : Array U8 7172#usize := Array.repeat 7172#usize 0#u8

private def witnessEntropy : entropy.Stream entropy.ChaCha20 :=
  { generator := (), seed := Array.repeat 32#usize 0#u8, counter := 0#u64,
    block := Array.repeat 64#usize 0#u8, used := 0#usize }

private def witnessNd :
    fictionet_layer_link.nd.Nd fictionet_layer_link.memory.Arrays
      (Array U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize)
      (Array fictionet_layer_link.nd.Own 4#usize) (Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Array fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6 8#usize)
      (Array fictionet_layer_link.Owed 8#usize) (Array fictionet_layer_link.OwedUp 32#usize) :=
  { own := Array.repeat 4#usize fictionet_layer_link.nd.NO_OWN, own_len := 0#usize,
    cache := Array.repeat 8#usize fictionet_layer_link.nd.NO_NEIGHBOUR6,
    routers := Array.repeat 2#usize fictionet_layer_link.nd.NO_ROUTER6,
    base_reachable_ms := 30000#u64, reachable_ms := 30000#u64, retrans_ms := 1000#u64,
    cur_hop_limit := 64#u8, link_mtu := 1500#u32, dad_transmits := 1#u8,
    solicitations := 0#u8, solicit_at := core.num.U64.MAX,
    random := witnessEntropy, nonces := witnessEntropy,
    generation := 0#u64, router_told := 0#u128, router_next := 0#usize,
    dests := Array.repeat 8#usize fictionet_layer_link.nd.NO_DEST6,
    enabled := .No, enabled_at := 0#u64, rs_delay := 0#u64,
    last_rs := .Never, ns_unheld := .Never, dest_next := 0#usize }

private def witnessFailedNeighbour : fictionet_layer_link.Neighbour :=
  { fictionet_layer_link.NO_NEIGHBOUR with kept := .Empty, address := witnessFailedIp, «until» := 1000#u64 }

private def witnessResolvedNeighbour : fictionet_layer_link.Neighbour :=
  { fictionet_layer_link.NO_NEIGHBOUR with
    kept := .Resolved, address := witnessReadyIp, link := witnessReadyMac, «until» := 1000#u64 }

private def witnessNeighbours : Array fictionet_layer_link.Neighbour 8#usize :=
  Array.make 8#usize
    [witnessFailedNeighbour, witnessResolvedNeighbour,
     fictionet_layer_link.NO_NEIGHBOUR, fictionet_layer_link.NO_NEIGHBOUR,
     fictionet_layer_link.NO_NEIGHBOUR, fictionet_layer_link.NO_NEIGHBOUR,
     fictionet_layer_link.NO_NEIGHBOUR, fictionet_layer_link.NO_NEIGHBOUR]

private def witnessLink : StackDriven.LinkState :=
  { medium := .Ethernet, receive_limit := 1514#usize, device_mtu := 1500#u32,
    address := witnessLocalMac,
    addresses := Array.make 4#usize [witnessLocalIp, 0#u32, 0#u32, 0#u32],
    addresses_len := 1#usize,
    ipv4_broadcasts := Array.repeat 4#usize 0#u32, broadcasts_capacity := 4#usize, broadcasts_len := 0#usize,
    neighbours := witnessNeighbours,
    neighbours_used := 2#usize,
    neighbour_hint := { «at» := 1#usize, address := witnessReadyIp, link := witnessReadyMac, «until» := 1000#u64 },
    keep_ms := 60000#u64, unreachable_ms := 1000#u64, resolution_serial := 0#u64, nd := witnessNd,
    owed := Array.repeat 8#usize fictionet_layer_link.NOTHING_OWED, owed_start := 0#usize, owed_len := 0#usize,
    owed_up := Array.repeat 32#usize fictionet_layer_link.NOTHING_UP,
    owed_up_start := 0#usize, owed_up_len := 0#usize, upward_notices := 0#usize,
    now := witnessTick, due := core.num.U64.MAX, arp_due := core.num.U64.MAX,
    deferred := .Never, last_deferral := .Never, prior_deferral := .Never }

private def witnessMsg0 : icmp.Message := { len := 28#usize, hop := .V4 witnessFailedIpBytes }
private def witnessMsg1 : icmp.Message := { len := 28#usize, hop := .V4 witnessReadyIpBytes }

private def witnessQueue : Array icmp.Message 4#usize :=
  Array.make 4#usize [witnessMsg0, witnessMsg1, icmp.NO_MESSAGE, icmp.NO_MESSAGE]

private def witnessIcmp (start len : Usize) :
    icmp.Icmp (IpArena 7172#usize 6000#usize)
      (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 7172#usize)
      (Array icmp.Message 4#usize) (Array U8 6000#usize)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
  { queue := witnessQueue, bytes := witnessZeroMsgBytes, count := 4#usize, size := 1500#usize, start, len }

private def witnessHost (start len : Usize) :
    Host (IpArena 7172#usize 6000#usize)
      (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 7172#usize)
      (Array icmp.Message 4#usize) (Array U8 6000#usize)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
  { config := initStackIpConfig 1500#usize false,
    v4 := Array.make 4#usize [{ address := witnessLocalIp, «prefix» := 24#u8 }, NO_CIDR4, NO_CIDR4, NO_CIDR4],
    v4_len := 1#usize, v6 := Array.repeat 4#usize NO_CIDR6, v6_len := 0#usize,
    last4 := (0#u32, none), last6 := (0#u128, 0#u128, none),
    limit := { tokens := 0#u64, last := 0#u64 }, limit4 := { tokens := 0#u64, last := 0#u64 },
    icmp := witnessIcmp start len, payload_max := (1480#u32, 1460#u32),
    routes4_len := 0#usize, routes6_len := 0#usize, now := witnessTick,
    last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX,
    routes4 := Array.repeat 8#usize routes.NO_ROUTE4, routes6 := Array.repeat 8#usize routes.NO_ROUTE6,
    want_wake := core.num.U64.MAX,
    redirect4_src := 0#u32, redirect4_dst := 0#u32, redirect4_tos := 0#u8,
    redirect4_set := false, redirect4_gw := 0#u32,
    groups4_len := 0#usize, groups6_len := 0#usize,
    groups4 := Array.repeat 8#usize 0#u32, groups6 := Array.repeat 8#usize 0#u128,
    pmtu6 := Array.repeat 61#usize NO_PMTU6, path_mtu_entries := (0#usize, 0#usize),
    has_pmtu4 := false, has_pmtu6 := false,
    ident4 := { entries := Array.repeat 64#usize id4.EMPTY }, ident4_wake := 0#u64,
    link_mtu6 := 1500#u32, six := NO_CONFIGURED6, acquiring4 := .No,
    pmtu4 := Array.repeat 61#usize NO_PMTU4,
    address_limits := (4#usize, 4#usize), route_limits := (8#usize, 8#usize) }

private def witnessIp (start len : Usize) : StackDriven.IpState 7172#usize 6000#usize :=
  { host := witnessHost start len,
    reasm := { memory := witnessZeroReasmBytes, slots := Array.repeat 4#usize reasm.FREE,
               count := 4#usize, data_max := 1793#usize, holding := 0#usize, earliest := core.num.U64.MAX },
    deferred_at := core.num.U64.MAX, retry := none, failed_v6 := 0#u64 }

private def witnessStack : Stack 7172#usize 6000#usize :=
  { last_now := witnessTick, link_due := core.num.U64.MAX, config_gen := 1#u64, generation := 1#u64,
    sources := (witnessLocalIp, 0#u128),
    addresses := { v4 := Array.make 4#usize [witnessLocalIp, 0#u32, 0#u32, 0#u32],
                   v6 := Array.repeat 4#usize 0#u128, any_ip := false },
    sizes := (1500#usize, 1500#usize), link := witnessLink, ip := witnessIp 0#usize 2#usize, turn := .First }

private def witnessUnit (hop : addresses.Address) :
    layer.Header (fictionet_interface_packets.Frame U32) :=
  { len := 28#usize, requested := { next_hop := hop, bytes := 28#u32, tos := 0#u8 }, least := 0#usize }

private theorem witness_failed_ip_val : witnessFailedIp = 167772162#u32 := by
  unfold witnessFailedIp witnessFailedIpBytes; decide

private theorem witness_ready_ip_val : witnessReadyIp = 167772163#u32 := by
  unfold witnessReadyIp witnessReadyIpBytes; decide

private theorem witness_callNow : Machines.callNow witnessTick = witnessTick := by
  apply UScalar.eq_of_val_eq
  rw [Machines.callNow_val]
  have h10 : witnessTick.val = 10 := rfl
  have hMax : 10 ≤ U64.max - 1 := by scalar_tac
  omega

private theorem usize_add_ok (x y z : Usize) (h : x.val + y.val = z.val) (hb : x.val + y.val ≤ Usize.max) :
    x + y = ok z := by
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := x) (y := y) hb)
  have hEq : r = z := UScalar.eq_of_val_eq (by omega)
  rwa [hEq] at hr

private theorem usize_mul_ok (x y z : Usize) (h : x.val * y.val = z.val) (hb : x.val * y.val ≤ Usize.max) :
    x * y = ok z := by
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (Usize.mul_spec (x := x) (y := y) hb)
  have hEq : r = z := UScalar.eq_of_val_eq (by omega)
  rwa [hEq] at hr

private theorem witness_length_28 :
    fictionet_interface_datagrams.length 28#usize = ok 28#u32 := by
  unfold fictionet_interface_datagrams.length
  have hCastVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    have hU32 : core.num.U32.MAX.val = 4294967295 := rfl
    have hbits : 32 ≤ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
    have hLt : 4294967295 < 2 ^ UScalarTy.Usize.numBits := by
      have : 2 ^ 32 = 4294967296 := by decide
      omega
    rw [UScalar.cast_val_eq, hU32]
    exact Nat.mod_eq_of_lt hLt
  have hNotGt : ¬ (28#usize > UScalar.cast .Usize core.num.U32.MAX) := by
    intro hgt
    have hgtv : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < (28#usize : Usize).val := hgt
    have h28 : (28#usize : Usize).val = 28 := rfl
    omega
  simp only [lift, Std.bind_ok, hNotGt, ↓reduceIte, ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]; rfl

private theorem witness_link_prepare_idle :
    linkTakes.LayerInst.prepare witnessLink witnessTick = ok (none, witnessLink) :=
  link_prepare_none_of_settled witness_callNow.symm (by decide) rfl (Or.inl (by decide))

private theorem witness_ip_prepare_slot
    (start len off endOff : Usize) (hop : Array U8 4#usize)
    (hLenPos : 0 < len.val)
    (hSlot : Slice.index_usize witnessQueue.to_slice start =
      ok ({ len := 28#usize, hop := .V4 hop } : icmp.Message))
    (hMul : start * 1500#usize = ok off)
    (hAdd : off + 28#usize = ok endOff)
    (hBounds : off.val ≤ endOff.val ∧ endOff.val ≤ 6000) :
    (ipLayer 7172#usize 6000#usize).prepare (witnessIp start len) witnessTick =
      ok (some (witnessUnit (.V4 hop)), witnessIp start len) := by
  have hNe0 : len ≠ 0#usize := by intro h; rw [h] at hLenPos; exact Nat.lt_irrefl 0 hLenPos
  have hGt0 : len > 0#usize := hLenPos
  have hFront : icmp.Icmp.front (ipMem 7172#usize 6000#usize) (witnessIcmp start len) =
      ok (some (witnessUnit (.V4 hop))) := by
    unfold icmp.Icmp.front icmp.Icmp.first
    simp only [witnessIcmp, hNe0, ↓reduceIte, array_as_ref_ok, Std.bind_ok, hSlot, witness_length_28]
    rfl
  have hFirstBytes : ∃ sl, icmp.Icmp.first_bytes (ipMem 7172#usize 6000#usize) (witnessIcmp start len) = ok sl ∧
      Slice.len sl = 28#usize := by
    unfold icmp.Icmp.first_bytes icmp.Icmp.message_bytes
    have hBytesLen : witnessZeroMsgBytes.to_slice.length = 6000 := by
      simp only [Slice.length, Std.Array.val_to_slice, witnessZeroMsgBytes.property]; rfl
    obtain ⟨sl, hsl, hslv⟩ := TableProofs.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := off, «end» := endOff } witnessZeroMsgBytes.to_slice
        hBounds.1 (by rw [hBytesLen]; exact hBounds.2))
    refine ⟨sl, ?_, ?_⟩
    · simp only [witnessIcmp, array_as_ref_ok, Std.bind_ok, hSlot, hMul, hAdd]
      exact hsl
    · apply UScalar.eq_of_val_eq
      have hSub : endOff.val - off.val = 28 := by
        obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := off) (y := 28#usize) (by scalar_tac))
        rw [hAdd, ok.injEq] at hr; subst hr
        have h28 : (28#usize : Usize).val = 28 := rfl; omega
      have hLen : sl.length = 28 := by rw [hslv.2]; exact hSub
      have hSlVal : (Slice.len sl).val = sl.length := rfl
      rw [hSlVal, hLen]; rfl
  have hSettle : Host.settle_owed (ipMem 7172#usize 6000#usize) (witnessHost start len) witnessTick =
      ok (witnessHost start len) := by
    unfold Host.settle_owed
    have hPmtuLen : (witnessHost start len).pmtu6.to_slice.length = 61 := by
      simp only [Slice.length, Std.Array.val_to_slice, (witnessHost start len).pmtu6.property]; rfl
    obtain ⟨slP, hslP, -⟩ := TableProofs.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } (witnessHost start len).pmtu6.to_slice (by rw [hPmtuLen]; decide))
    obtain ⟨sl, hsl, hslLen⟩ := hFirstBytes
    have hIpv6None : fictionet_proto_ip.ipv6.fixed sl = ok none := by
      unfold fictionet_proto_ip.ipv6.fixed
      rw [hslLen]
      have hLt40 : 28#usize < fictionet_proto_ip.ipv6.HEADER := by
        unfold fictionet_proto_ip.ipv6.HEADER
        change (28#usize : Usize).val < (40#usize : Usize).val; decide
      simp only [hLt40, ↓reduceIte]
    have hLoop : icmp.Icmp.front_fitting_loop (ipMem 7172#usize 6000#usize) (witnessIcmp start len)
        slP 1460#u32 (core.cmp.impls.OrdU64.max witnessTick witnessTick) fictionet_layer_ip.PATH_MTU_EXPIRY_MS =
        ok (some (witnessUnit (.V4 hop)),
          witnessQueue, witnessZeroMsgBytes, 4#usize, 1500#usize, start, len) := by
      rw [icmp.Icmp.front_fitting_loop]
      have hIcmpGt : (witnessIcmp start len).len > 0#usize := hGt0
      simp only [hIcmpGt, ↓reduceIte, hsl, Std.bind_ok, hIpv6None, hFront]
      rfl
    have hFitting : icmp.Icmp.front_fitting (ipMem 7172#usize 6000#usize) (witnessIcmp start len)
        slP 1460#u32 (core.cmp.impls.OrdU64.max witnessTick witnessTick, fictionet_layer_ip.PATH_MTU_EXPIRY_MS) =
        ok (some (witnessUnit (.V4 hop)), witnessIcmp start len) := by
      show (do
        let (o, t, t1, i, i1, i2, i3) ←
          icmp.Icmp.front_fitting_loop (ipMem 7172#usize 6000#usize) (witnessIcmp start len)
            slP 1460#u32 (core.cmp.impls.OrdU64.max witnessTick witnessTick) fictionet_layer_ip.PATH_MTU_EXPIRY_MS
        ok (o, icmp.Icmp.mk t t1 i i1 i2 i3)) = _
      simp only [hLoop, bind_tc_eq, Std.bind_ok]
      rfl
    have hHas6 : (witnessHost start len).has_pmtu6 = false := rfl
    have hPathEnt : (witnessHost start len).path_mtu_entries = (0#usize, 0#usize) := rfl
    have hPay : (witnessHost start len).payload_max = (1480#u32, 1460#u32) := rfl
    have hNow : (witnessHost start len).now = witnessTick := rfl
    have hExp : (witnessHost start len).config.path_mtu_expiry_ms =
        (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS) := rfl
    have hIcmpEq : (witnessHost start len).icmp = witnessIcmp start len := rfl
    have hSlP : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        (witnessHost start len).pmtu6.to_slice { «end» := 0#usize } = ok slP := hslP
    simp only [hHas6, Bool.false_eq_true, ↓reduceIte, hPathEnt, Std.bind_ok, uncurry_apply_pair,
      array_as_ref_ok, hSlP, hPay, hNow, hExp, hIcmpEq, lift, hFitting, bne_self_eq_false]
    rfl
  have hOr0 : (0#usize ||| 0#usize) = 0#usize := UScalar.eq_of_val_eq (by simp [UScalar.val_or])
  have hPmtu : Host.path_mtu_clock (ipMem 7172#usize 6000#usize) (witnessHost start len) witnessTick =
      ok (witnessHost start len) := by rw [IpLayerPmtu.path_mtu_clock_eq]; rfl
  have hMax10 : core.cmp.impls.OrdU64.max witnessTick witnessTick = witnessTick := by
    apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdU64.max_val]; exact max_self _
  have hDefNe : (core.num.U64.MAX = witnessTick) = false := by decide
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem 7172#usize 6000#usize) (witnessIp start len) witnessTick = _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, witness_callNow]
  have hWantMax : (witnessIp start len).host.want_wake = core.num.U64.MAX := rfl
  have hR40 : (witnessIp start len).host.routes4_len = 0#usize := rfl
  have hR60 : (witnessIp start len).host.routes6_len = 0#usize := rfl
  have hId0 : (witnessIp start len).host.ident4_wake = 0#u64 := rfl
  have hReasmMax : (witnessIp start len).reasm.earliest = core.num.U64.MAX := rfl
  have hRetryNone : (witnessIp start len).retry = none := rfl
  have hHostIcmp : (witnessHost start len).icmp = witnessIcmp start len := rfl
  have hHostNow : (witnessHost start len).now = witnessTick := rfl
  have hIpDef : (witnessIp start len).deferred_at = core.num.U64.MAX := rfl
  simp only [Std.bind_ok, hWantMax, hR40, hR60, hOr0, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, lift, hId0, uncurry_apply_pair]
  have hPmtuConv :
      (do
        let h1 ← Host.path_mtu_clock (ipMem 7172#usize 6000#usize) (witnessHost start len) witnessTick
        let h2 ← if h1.icmp.len != 0#usize then Host.settle_owed (ipMem 7172#usize 6000#usize) h1 witnessTick else ok h1
        let self1 ← if (witnessIp start len).reasm.earliest != core.num.U64.MAX then do
            let eff ← if witnessTick > h2.now then ok witnessTick else ok h2.now
            let i20 ← reasm.Reassembly.wake (ipMem 7172#usize 6000#usize) (witnessIp start len).reasm
            if i20 <= eff then Ip.expire (ipMem 7172#usize 6000#usize) { witnessIp start len with host := h2 } eff
            else ok { witnessIp start len with host := h2 }
          else ok { witnessIp start len with host := h2 }
        let o ← icmp.Icmp.front (ipMem 7172#usize 6000#usize) self1.host.icmp
        match o with
        | none => ok (none, self1)
        | some unit =>
          match self1.retry with
          | none =>
            if self1.deferred_at = core.cmp.impls.OrdU64.max witnessTick self1.host.now then ok (none, self1)
            else ok (o, self1)
          | some p5 =>
            let (h, r) := p5
            let b3 ← icmp.same_hop h unit.requested.next_hop
            if b3 then
              match r with
              | layer.Retry.At «at» =>
                if core.cmp.impls.OrdU64.max witnessTick self1.host.now >= «at» then
                  let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
                    (ipMem 7172#usize 6000#usize) self1
                  ok (o, self2)
                else ok (none, self1)
              | layer.Retry.OnLowerProgress => ok (none, self1)
            else
              let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
                (ipMem 7172#usize 6000#usize) self1
              ok (o, self2)) =
      ok (some (witnessUnit (.V4 hop)), witnessIp start len) := by
    simp only [hPmtu, Std.bind_ok, hSettle, ite_self, hReasmMax, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hHostIcmp, hFront, hHostNow, hMax10,
      hRetryNone, hIpDef, hDefNe]
    rfl
  exact hPmtuConv

private theorem witness_ip_prepare_slot0 :
    (ipLayer 7172#usize 6000#usize).prepare (witnessIp 0#usize 2#usize) witnessTick =
      ok (some (witnessUnit (.V4 witnessFailedIpBytes)), witnessIp 0#usize 2#usize) := by
  refine witness_ip_prepare_slot 0#usize 2#usize 0#usize 28#usize witnessFailedIpBytes
    (by decide) ?_
    (usize_mul_ok 0#usize 1500#usize 0#usize (by decide) (by scalar_tac))
    (usize_add_ok 0#usize 28#usize 28#usize (by decide) (by scalar_tac)) (by decide)
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
    (Slice.index_usize_spec witnessQueue.to_slice 0#usize
      (by simp [witnessQueue, Slice.length, Std.Array.val_to_slice]))
  have hEq : m = witnessMsg0 := by simpa [witnessQueue, Std.Array.val_to_slice] using hmv
  rwa [hEq] at hm

private theorem witness_ip_prepare_slot1 :
    (ipLayer 7172#usize 6000#usize).prepare (witnessIp 1#usize 1#usize) witnessTick =
      ok (some (witnessUnit (.V4 witnessReadyIpBytes)), witnessIp 1#usize 1#usize) := by
  refine witness_ip_prepare_slot 1#usize 1#usize 1500#usize 1528#usize witnessReadyIpBytes
    (by decide) ?_
    (usize_mul_ok 1#usize 1500#usize 1500#usize (by decide) (by scalar_tac))
    (usize_add_ok 1500#usize 28#usize 1528#usize (by decide) (by scalar_tac)) (by decide)
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
    (Slice.index_usize_spec witnessQueue.to_slice 1#usize
      (by simp [witnessQueue, Slice.length, Std.Array.val_to_slice]))
  have hEq : m = witnessMsg1 := by simpa [witnessQueue, Std.Array.val_to_slice] using hmv
  rwa [hEq] at hm

private theorem witness_ip_unsent_pop :
    (ipLayer 7172#usize 6000#usize).unsent (witnessIp 0#usize 2#usize) witnessTick .LocalNetwork =
      ok (witnessIp 1#usize 1#usize) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem 7172#usize 6000#usize) (witnessIp 0#usize 2#usize) witnessTick .LocalNetwork = _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent icmp.Icmp.pop
  have hAdd := usize_add_ok 0#usize 1#usize 1#usize (by decide) (by scalar_tac)
  have hSub : 2#usize - 1#usize = ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := 2#usize) (y := 1#usize) (by decide))
    have hEq : z = 1#usize := UScalar.eq_of_val_eq (by
      have h1 : (1#usize : Usize).val = 1 := rfl
      have h2 : (2#usize : Usize).val = 2 := rfl; omega)
    rwa [hEq] at hz
  have hNe0 : ¬ (2#usize = 0#usize) := by decide
  have hLt4 : 1#usize < 4#usize := by decide
  have hIcmpEq : (witnessIp 0#usize 2#usize).host.icmp = witnessIcmp 0#usize 2#usize := rfl
  have hStart : (witnessIcmp 0#usize 2#usize).start = 0#usize := rfl
  have hCount : (witnessIcmp 0#usize 2#usize).count = 4#usize := rfl
  have hLen : (witnessIcmp 0#usize 2#usize).len = 2#usize := rfl
  simp only [hIcmpEq, hStart, hCount, hLen, hNe0, hLt4, ↓reduceIte, hAdd, hSub, Std.bind_ok]
  rfl

private theorem witness_link_header_refused_slot0 :
    linkTakes.LayerInst.header witnessLink (witnessUnit (.V4 witnessFailedIpBytes)).requested =
      ok (.Never .LocalNetwork, witnessLink) := by
  have hSup : fictionet_layer_link.Link.supports_family linkMem witnessLink (.V4 witnessFailedIpBytes) = ok true := by
    rw [link_supports_family_eq]
  have hFits : fictionet_layer_link.Link.fits_mtu linkMem witnessLink
      (witnessUnit (.V4 witnessFailedIpBytes)).requested = ok true := by
    rw [link_fits_mtu_eq]; simp [witnessUnit, linkMtuFor, witnessLink]
  have hNb0 : Slice.index_usize witnessNeighbours.to_slice 0#usize = ok witnessFailedNeighbour := by
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec
      (Slice.index_usize_spec witnessNeighbours.to_slice 0#usize
        (by simp [witnessNeighbours, Slice.length, Std.Array.val_to_slice]))
    have hEq : n = witnessFailedNeighbour := by simpa [witnessNeighbours, Std.Array.val_to_slice] using hnv
    rwa [hEq] at hn
  have hNb1 : Slice.index_usize witnessNeighbours.to_slice 1#usize = ok witnessResolvedNeighbour := by
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec
      (Slice.index_usize_spec witnessNeighbours.to_slice 1#usize
        (by simp [witnessNeighbours, Slice.length, Std.Array.val_to_slice]))
    have hEq : n = witnessResolvedNeighbour := by simpa [witnessNeighbours, Std.Array.val_to_slice] using hnv
    rwa [hEq] at hn
  have hNbLen : Slice.len witnessNeighbours.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by simp [witnessNeighbours, Slice.len, Std.Array.val_to_slice])
  have hNeHint : ¬ (witnessReadyIp = witnessFailedIp) := by
    rw [witness_ready_ip_val, witness_failed_ip_val]; decide
  have hCached : fictionet_layer_link.Link.cached_link linkMem witnessLink witnessFailedIp witnessTick = ok none := by
    unfold fictionet_layer_link.Link.cached_link
    have hHintAddr : witnessLink.neighbour_hint.address = witnessReadyIp := rfl
    simp only [hHintAddr, hNeHint, ↓reduceIte]
  have hPlace : fictionet_layer_link.Link.place_of linkMem witnessLink witnessFailedIp = ok 8#usize := by
    unfold fictionet_layer_link.Link.place_of
    have hAdd01 := usize_add_ok 0#usize 1#usize 1#usize (by decide) (by scalar_tac)
    have hAdd11 := usize_add_ok 1#usize 1#usize 2#usize (by decide) (by scalar_tac)
    have hMiss0 : fictionet_layer_link.neighbour_matches witnessFailedNeighbour witnessFailedIp = ok false := by
      simp [fictionet_layer_link.neighbour_matches, witnessFailedNeighbour]
    have hMiss1 : fictionet_layer_link.neighbour_matches witnessResolvedNeighbour witnessFailedIp = ok false := by
      simp [fictionet_layer_link.neighbour_matches, witnessResolvedNeighbour, hNeHint]
    have hLoop : fictionet_layer_link.Link.place_of_loop0 2#usize witnessFailedIp witnessNeighbours.to_slice 0#usize =
        ok 8#usize := by
      rw [fictionet_layer_link.Link.place_of_loop0]
      simp only [show 0#usize < 2#usize by decide, ↓reduceIte, hNb0, Std.bind_ok, hMiss0, Bool.false_eq_true, hAdd01]
      rw [fictionet_layer_link.Link.place_of_loop0]
      simp only [show 1#usize < 2#usize by decide, ↓reduceIte, hNb1, Std.bind_ok, hMiss1, Bool.false_eq_true, hAdd11]
      rw [fictionet_layer_link.Link.place_of_loop0]
      simp only [lt_irrefl, ↓reduceIte, hNbLen]
    have hNbEq : witnessLink.neighbours = witnessNeighbours := rfl
    have hUntil : witnessLink.neighbour_hint.until = 1000#u64 := rfl
    have hAddr : witnessLink.neighbour_hint.address = witnessReadyIp := rfl
    have hUsed : witnessLink.neighbours_used = 2#usize := rfl
    simp only [hNbEq, array_as_ref_ok, hUntil, hAddr, hUsed, show (1000#u64 != 0#u64) = true by decide,
      hNeHint, ↓reduceIte, Std.bind_ok, hLoop]
  have hLookup : fictionet_layer_link.Link.lookup_slot linkMem witnessLink witnessFailedIp witnessTick = ok none := by
    unfold fictionet_layer_link.Link.lookup_slot fictionet_layer_link.Link.held
    have hNbEq : witnessLink.neighbours = witnessNeighbours := rfl
    simp only [hPlace, hNbEq, array_as_ref_ok, hNbLen, le_refl, ↓reduceIte, Bool.false_eq_true, Std.bind_ok]
  have hDest : fictionet_layer_link.Link.destination_slot linkMem witnessLink (.V4 witnessFailedIpBytes) =
      ok (none, core.num.Usize.MAX) := by
    unfold fictionet_layer_link.Link.destination_slot
    have hNeMax : ¬ (witnessFailedIp = core.num.U32.MAX) := by rw [witness_failed_ip_val]; decide
    have hNeLocal : ¬ (witnessFailedIp = fictionet_layer_link.LINK_LOCAL_BROADCAST) := by
      rw [witness_failed_ip_val, LinkNextHop.link_local_broadcast_eq]; decide
    have hA0 : Array.index_usize witnessFailedIpBytes 0#usize = ok 10#u8 := by
      obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec witnessFailedIpBytes 0#usize (by decide))
      have hEq : b = 10#u8 := by simpa [witnessFailedIpBytes] using hbv
      rwa [hEq] at hb
    have hA3 : Array.index_usize witnessFailedIpBytes 3#usize = ok 2#u8 := by
      obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec witnessFailedIpBytes 3#usize (by decide))
      have hEq : b = 2#u8 := by simpa [witnessFailedIpBytes] using hbv
      rwa [hEq] at hb
    have hShift : 10#u8 >>> 4#i32 = ok 0#u8 := by
      obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec
        (show 10#u8 >>> 4#i32 ⦃ v => v.val = (10#u8 : U8).val >>> 4 ⦄ by
          step as ⟨v, hv, _⟩; exact hv)
      have hEq : v = 0#u8 := UScalar.eq_of_val_eq (by rw [hvv]; decide)
      rwa [hEq] at hv
    have hNot14 : ¬ (0#u8 = 14#u8) := by decide
    have hNot3 : ¬ ((2#u8 &&& 3#u8) = 3#u8) := by decide
    have hFromBe : core.num.U32.from_be_bytes witnessFailedIpBytes = witnessFailedIp := rfl
    have hNow : witnessLink.now = witnessTick := rfl
    simp only [hFromBe, hNow, lift, Std.bind_ok, hCached, hNeMax, hNeLocal, ↓reduceIte,
      hA0, hShift, hNot14, hLookup, hA3, hNot3]
  have hFailed : fictionet_layer_link.Link.resolution_failed linkMem witnessLink (.V4 witnessFailedIpBytes) = ok true := by
    unfold fictionet_layer_link.Link.resolution_failed fictionet_layer_link.Link.failed4
    have hFromBe : core.num.U32.from_be_bytes witnessFailedIpBytes = witnessFailedIp := rfl
    have hNow : witnessLink.now = witnessTick := rfl
    have hNbEq : witnessLink.neighbours = witnessNeighbours := rfl
    simp only [hFromBe, hNow, hNbEq, array_as_ref_ok, lift, Std.bind_ok]
    rw [fictionet_layer_link.Link.failed4_loop]
    simp only [hNbLen, show 0#usize < 8#usize by decide, ↓reduceIte, hNb0, witnessFailedNeighbour,
      show witnessTick < 1000#u64 by decide, Std.bind_ok]
  have hUnres : fictionet_layer_link.Link.unresolved linkMem witnessLink (.V4 witnessFailedIpBytes) =
      ok (.Never .LocalNetwork) := by
    unfold fictionet_layer_link.Link.unresolved
    simp only [hFailed, ↓reduceIte, Std.bind_ok]
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem witnessLink (witnessUnit (.V4 witnessFailedIpBytes)).requested = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    fictionet_layer_link.Link.prepare_header fictionet_layer_link.Link.decide
  have hMed : witnessLink.medium = .Ethernet := rfl
  have hSame : ({ witnessLink with medium := .Ethernet } : StackDriven.LinkState) = witnessLink := rfl
  have hHop : (witnessUnit (.V4 witnessFailedIpBytes)).requested.next_hop = .V4 witnessFailedIpBytes := rfl
  simp only [hSup, hFits, hMed, hHop, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
    hSame, hDest, hUnres]

private theorem witness_link_header_ready_slot1 :
    linkTakes.LayerInst.header witnessLink (witnessUnit (.V4 witnessReadyIpBytes)).requested =
      ok (.Now { len := fictionet_layer_link.HEADER, requested := (),
                 least := fictionet_layer_link.MIN_FRAME }, witnessLink) := by
  have hSup : fictionet_layer_link.Link.supports_family linkMem witnessLink (.V4 witnessReadyIpBytes) = ok true := by
    rw [link_supports_family_eq]
  have hFits : fictionet_layer_link.Link.fits_mtu linkMem witnessLink
      (witnessUnit (.V4 witnessReadyIpBytes)).requested = ok true := by
    rw [link_fits_mtu_eq]; simp [witnessUnit, linkMtuFor, witnessLink]
  have hCached : fictionet_layer_link.Link.cached_link linkMem witnessLink witnessReadyIp witnessTick =
      ok (some witnessReadyMac) := by
    unfold fictionet_layer_link.Link.cached_link
    have hAddr : witnessLink.neighbour_hint.address = witnessReadyIp := rfl
    have hUntil : witnessLink.neighbour_hint.until = 1000#u64 := rfl
    have hLink : witnessLink.neighbour_hint.link = witnessReadyMac := rfl
    simp only [hAddr, hUntil, hLink, show witnessTick < 1000#u64 by decide, ↓reduceIte]
  have hDest : fictionet_layer_link.Link.destination_slot linkMem witnessLink (.V4 witnessReadyIpBytes) =
      ok (some witnessReadyMac, core.num.Usize.MAX) := by
    refine LinkNextHop.hinted linkMem witnessLink witnessReadyIpBytes ?_ hCached
    rw [LinkNextHop.link_local_broadcast_eq]
    decide
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem witnessLink (witnessUnit (.V4 witnessReadyIpBytes)).requested = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    fictionet_layer_link.Link.prepare_header fictionet_layer_link.Link.decide
  have hMed : witnessLink.medium = .Ethernet := rfl
  have hSame : ({ witnessLink with medium := .Ethernet } : StackDriven.LinkState) = witnessLink := rfl
  have hHop : (witnessUnit (.V4 witnessReadyIpBytes)).requested.next_hop = .V4 witnessReadyIpBytes := rfl
  simp only [hSup, hFits, hMed, hHop, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
    hSame, hDest, fictionet_layer_link.Link.stale_would_fill_active, bne_self_eq_false]

/-- Concrete verified native Ethernet state witness for the refused-IP-head
ready-successor branch. Starts from an explicit 1500-byte Ethernet state
satisfying `LowerStackReady`, `addresses_len = 1`, `icmp.count = 4`, and
`icmp.len = 2` (slot 0 directed to an ARP-failed neighbour `10.0.0.2`, slot 1
directed to an ARP-resolved neighbour `10.0.0.3`, with `Link.prepare` idle);
this is a direct native state witness and does not claim a constructor-to-state
ingress/timeout trace. -/
theorem ethernet_refused_head_ready_successor_state_witness :
    ∃ s : Stack 7172#usize 6000#usize,
      LowerStackReady s ∧
      s.link.medium = .Ethernet ∧
      s.link.device_mtu = 1500#u32 ∧
      s.link.addresses_len = 1#usize ∧
      s.ip.host.icmp.count = 4#usize ∧
      s.ip.host.icmp.len = 2#usize ∧
      ∃ after, tx.Stack.prepare_lower s = ok (none, after) ∧ ¬ NetworkPrepareQuiet after := by
  have hReady : LowerStackReady witnessStack :=
    { linkDue := by simp [witnessStack, witnessLink]
      linkClock := le_refl _
      ipClock := le_refl _ }
  have hSize : fictionet_layer_link.HEADER + 28#usize = ok 42#usize := by
    unfold fictionet_layer_link.HEADER
    exact usize_add_ok 14#usize 28#usize 42#usize (by decide) (by scalar_tac)
  refine ⟨witnessStack, hReady, rfl, rfl, rfl, rfl, rfl,
    prepare_lower_idle_of_refused_head_with_ready_successor witnessStack
      hReady.linkDue hReady.linkClock hReady.ipClock
      witness_link_prepare_idle witness_ip_prepare_slot0 witness_link_header_refused_slot0
      witness_ip_unsent_pop witness_link_prepare_idle witness_link_prepare_idle
      witness_ip_prepare_slot1 witness_link_header_ready_slot1 hSize⟩

end StackGlue.Poll
