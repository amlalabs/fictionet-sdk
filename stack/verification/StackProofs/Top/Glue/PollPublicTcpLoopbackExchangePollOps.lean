import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollSync
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSource
import StackProofs.Top.Glue.LowerDrain
import IpLayer.Effect.Host.HeaderFor
import Ipv4Write

/-! # Bare-IP loopback poll operations: sync, pull, lower drain, and IPv4 wrap

Reusable operational lemmas for bare-IP loopback polls on `192.0.2.1/32`
(MTU 1500) with two-row owned TCP sockets and empty UDP sockets:
- `InterfaceOf.sync_sockets_slow`;
- `InterfaceOf.pull_phase`;
- `InterfaceOf.lower_drain`;
- `tx.Stack.tx_ip_header` and `Ip.wrap` for `192.0.2.1 -> 192.0.2.1` TCP. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "wireBytes" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpMem := vecUdpMemory .Off
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev UdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
  (alloc.vec.Vec U8)
private abbrev metaRead := udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := udpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payRead := udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payWrite := udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem udp_reads_addresses (ad : UdpAddresses) :
    UdpEffect.ReadsAs udpMem.AddressListInst ad ⟨ad.v4.to_slice, ad.v6.to_slice, ad.any_ip⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  change fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
    (Array.Insts.CoreConvertAsRefSlice U32 4#usize)
    (Array.Insts.CoreConvertAsRefSlice U128 4#usize) ad = ok ad.any_ip
  unfold fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
  rfl

private theorem u64_max_eq : core.num.U64.MAX = 18446744073709551615#u64 :=
  UScalar.eq_of_val_eq (by unfold core.num.U64.MAX U64.rMax; decide)

private theorem u32_max_eq : core.num.U32.MAX = 4294967295#u32 :=
  UScalar.eq_of_val_eq (by unfold core.num.U32.MAX U32.rMax; decide)

private theorem loopback_is_direct4 (s : Stack R0 MB0) (hQuiet : BareIpLoopbackStackQuiet s) :
    Host.is_direct4 (ipMem R0 MB0) s.ip.host bareIpLoopbackCidr.address
      bareIpLoopbackCidr.address = ok true := by
  unfold Host.is_direct4
  obtain ⟨s16, hs16, hs16v, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 16#i32) (by decide) (by decide))
  obtain ⟨s28, hs28, hs28v, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
  have hS16 : s16 = 49152#u32 := UScalar.eq_of_val_eq (by simpa [bareIpLoopbackCidr] using hs16v)
  have hS28 : s28 = 12#u32 := UScalar.eq_of_val_eq (by simpa [bareIpLoopbackCidr] using hs28v)
  subst hS16; subst hS28
  simp only [hs16, hs28, Std.bind_ok]
  have hNotSpecial :
      ((decide (49152#u32 = 43518#u32) || decide (49152#u32 = 43518#u32) ||
        decide (bareIpLoopbackCidr.address = core.num.U32.MAX) ||
        decide (bareIpLoopbackCidr.address = 0#u32) || decide (12#u32 = 14#u32)) = false) := by
    unfold bareIpLoopbackCidr core.num.U32.MAX; decide
  rw [hNotSpecial]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine thenOk (a := s.ip.host.v4.to_slice) rfl ?_
  rw [Host.is_direct4_loop, hQuiet.ipV4Len]
  rw [show (decide ((0#usize : Usize) < 1#usize) && decide (¬false = true)) = true by decide]
  simp only [↓reduceIte]
  have hIdx : Slice.index_usize s.ip.host.v4.to_slice 0#usize = ok bareIpLoopbackCidr := by
    obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s.ip.host.v4.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice]))
    have hC : c = bareIpLoopbackCidr := by
      simp only [Array.val_to_slice] at hcv
      have hGet := hQuiet.ipV4Head
      rw [List.getElem?_eq_getElem (by simp)] at hGet
      exact hcv.trans (Option.some.inj hGet)
    rwa [hC] at hc
  rw [hIdx, Std.bind_ok]
  have hMask : mask4 bareIpLoopbackCidr.prefix = ok 4294967295#u32 := by
    unfold bareIpLoopbackCidr mask4; simp [u32_max_eq]
  rw [hMask, Std.bind_ok]
  have hNotLt31 : ¬ (bareIpLoopbackCidr.prefix < 31#u8) := by unfold bareIpLoopbackCidr; decide
  simp only [hNotLt31, Std.bind_ok, lift, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
    decide_false, decide_true, Bool.false_and, Bool.and_self, Bool.false_or, ↓reduceIte]
  have hEnd : Host.is_direct4_loop 1#usize bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      s.ip.host.v4.to_slice 1#usize true = ok true := by
    rw [Host.is_direct4_loop]; simp
  refine thenOk hEnd ?_
  simp only [↓reduceIte]

/-- Empty-UDP `sync_sockets_slow` on a quiet bare-IP loopback interface. -/
theorem bare_ip_loopback_sync_sockets_slow_empty_udp
    (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets)
    (hQuiet : BareIpLoopbackStackQuiet ifc.stack)
    (hMtu : ifc.cx.device_ip_mtu = 1500#u32)
    (hTcpMtu : ss.tcp.host.device_mtu = 1500#u32)
    (hTcpDef : ss.tcp.host.deferred_mask = 0#u8)
    (hCfgClear : (ss.config_gen &&& 9223372036854775808#u64) = 0#u64)
    (hUdpErr : ss.udp.udp.send_error = none)
    (hUdpDef : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (hUdpRows : ss.udp.udp.rows = loopbackUdpArenas.rows) :
    ∃ udpSynced,
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpSockMem ifc ss =
        ok { ss with
          tcp := { ss.tcp with due_at := 0#u64, input := true, touched := true },
          udp := udpSynced,
          config_gen := ifc.stack.config_gen } ∧
      udpSynced.count = ss.udp.count ∧
      udpSynced.udp.send_error = none ∧
      udpSynced.udp.deferred_at = core.num.U64.MAX ∧
      udpSynced.payload4_max = 1472#usize ∧
      udpSynced.payload6_max = 1452#usize := by
  let ad := ifc.stack.addresses
  let u0 : AppVecUdpState :=
    { ss.udp.udp with source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := ad }
  let uSized : AppVecUdpState := { u0 with size4_max := 1480#usize, size6_max := 1460#usize }
  have hRowCount : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count uSized.rows = ok 2#usize := by
    change (do let s ← ok uSized.rows.slice; ok s.len) = ok 2#usize
    rw [show uSized.rows = loopbackUdpArenas.rows from hUdpRows, Std.bind_ok]; rfl
  have hEmptyRow : ∀ idx : Usize, idx = 0#usize ∨ idx = 1#usize →
      ∃ r : UdpRow,
        uSized.rows.slice.val[idx.val]? = some r ∧ r.address = none ∧ r.tx.len = 0#usize := by
    intro idx hIdx
    rw [show uSized.rows = loopbackUdpArenas.rows from hUdpRows]
    rcases hIdx with rfl | rfl <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨r0, hR0At, hR0Addr, hR0Tx⟩ := hEmptyRow 0#usize (Or.inl rfl)
  obtain ⟨r1, hR1At, hR1Addr, hR1Tx⟩ := hEmptyRow 1#usize (Or.inr rfl)
  have hDropUnfit : fictionet_layer_udp.Udp.drop_unfit udpMem uSized = ok uSized := by
    unfold fictionet_layer_udp.Udp.drop_unfit
    refine thenOk hRowCount ?_
    have hRowAt : ∀ i (r : UdpRow), uSized.rows.slice.val[i.val]? = some r →
        udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row uSized.rows i = ok (some r) := by
      intro i r hr
      change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice UdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice UdpRow) uSized.rows i = _
      unfold layer.Rows.Blanket.row
      refine thenOk (a := uSized.rows.slice) rfl ?_
      unfold core.slice.Slice.get; rw [← hr]; rfl
    have hFront0 : fictionet_layer_udp.Queue.front metaRead metaWrite payRead payWrite r0.tx = ok none := by
      unfold fictionet_layer_udp.Queue.front; simp [hR0Tx]
    have hFront1 : fictionet_layer_udp.Queue.front metaRead metaWrite payRead payWrite r1.tx = ok none := by
      unfold fictionet_layer_udp.Queue.front; simp [hR1Tx]
    rw [fictionet_layer_udp.Udp.drop_unfit_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, hRowAt 0#usize r0 hR0At,
      Std.bind_ok]
    cases r0.wait_v6 <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, hFront0, Std.bind_ok,
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]
      rw [fictionet_layer_udp.Udp.drop_unfit_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, hRowAt 1#usize r1 hR1At,
        Std.bind_ok]
      cases r1.wait_v6 <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, hFront1, Std.bind_ok,
          StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl]
        rw [fictionet_layer_udp.Udp.drop_unfit_loop]
        simp
  have hSetSizes : sockets.udp.UdpSockets.set_sizes udpSockMem { ss.udp with udp := u0 }
      1480#usize 1460#usize 0#u64 =
      ok { ss.udp with udp := uSized, payload4_max := 1472#usize, payload6_max := 1452#usize } := by
    unfold sockets.udp.UdpSockets.set_sizes
    refine thenOk (set_sizes_loop0_none udpSockMem { ss.udp with udp := u0 } 0#u64 hUdpErr) ?_
    have hUdpSizes : fictionet_layer_udp.Udp.set_sizes udpMem u0 1480#usize 1460#usize = ok uSized := by
      unfold fictionet_layer_udp.Udp.set_sizes
      have hNone : core.option.Option.is_none u0.send_error = true := by
        rw [show u0.send_error = none from hUdpErr]; rfl
      simp only [hNone, ↓reduceIte]
      exact hDropUnfit
    refine thenOk hUdpSizes ?_
    have hP4 : sockets.udp.payload_max 1480#usize fictionet_layer_udp.LENGTH4_MAX = ok 1472#usize := by
      have hNz : (1480#usize : Usize) ≠ 0#usize := by decide
      have hLt : (1480#usize : Usize) < fictionet_layer_udp.LENGTH4_MAX := by
        unfold fictionet_layer_udp.LENGTH4_MAX; decide
      simp only [sockets.udp.payload_max, hNz, hLt, ↓reduceIte, Std.bind_ok, ok.injEq]
      apply UScalar.eq_of_val_eq
      rw [CodecMeaning.usize_sat_sub_val, UdpLayerSend.header_val]; rfl
    have hP6 : sockets.udp.payload_max 1460#usize fictionet_layer_udp.LENGTH6_MAX = ok 1452#usize := by
      have hNz : (1460#usize : Usize) ≠ 0#usize := by decide
      have hLt : (1460#usize : Usize) < fictionet_layer_udp.LENGTH6_MAX := by
        unfold fictionet_layer_udp.LENGTH6_MAX; decide
      simp only [sockets.udp.payload_max, hNz, hLt, ↓reduceIte, Std.bind_ok, ok.injEq]
      apply UScalar.eq_of_val_eq
      rw [CodecMeaning.usize_sat_sub_val, UdpLayerSend.header_val]; rfl
    refine thenOk hP4 (thenOk hP6 ?_)
    exact thenOk (set_sizes_loop1_none udpSockMem
      { ss.udp with udp := uSized, payload4_max := 1472#usize, payload6_max := 1452#usize } 0#u64 hUdpErr) rfl
  let r0' : UdpRow := { r0 with address := none, checked4 := .Held, checked6 := .Unchecked }
  let r1' : UdpRow := { r1 with address := none, checked4 := .Held, checked6 := .Unchecked }
  let rows1 := alloc.vec.Vec.mk (uSized.rows.slice.set_opt 0#usize (some r0'))
  let rows2 := alloc.vec.Vec.mk (rows1.slice.set_opt 1#usize (some r1'))
  have hSrc4Of : fictionet_layer_udp.source4_of udpMem.AddressListInst bareIpLoopbackCidr.address ad =
      ok bareIpLoopbackCidr.address := by
    rw [UdpEffect.source4_of_eq (udp_reads_addresses ad)]
    simp [UdpEffect.source4Of, show bareIpLoopbackCidr.address ≠ 0#u32 by unfold bareIpLoopbackCidr; decide]
  have hCheckSrc : fictionet_layer_udp.Udp.check_sources udpMem uSized =
      ok { uSized with rows := rows2 } := by
    unfold fictionet_layer_udp.Udp.check_sources
    refine thenOk hSrc4Of (thenOk hRowCount ?_)
    have hMut0 : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut uSized.rows 0#usize =
        ok (some r0, fun item => alloc.vec.Vec.mk (uSized.rows.slice.set_opt 0#usize item)) := by
      change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice UdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice UdpRow) uSized.rows 0#usize = _
      unfold layer.Rows.Blanket.row_mut
      refine thenOk (a := (uSized.rows.slice, alloc.vec.Vec.mk)) rfl ?_
      have hGet : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice UdpRow)
          uSized.rows.slice 0#usize =
          ok (some r0, fun item => uSized.rows.slice.set_opt 0#usize item) := by
        change ok (uSized.rows.slice.val[(0#usize).val]?, fun item => uSized.rows.slice.set_opt 0#usize item) = _
        rw [hR0At]
      exact thenOk hGet rfl
    have hR1At1 : rows1.slice.val[(1#usize).val]? = some r1 := by
      change (uSized.rows.slice.set_opt 0#usize (some r0')).val[1]? = some r1
      rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
      simpa [hUdpRows] using hR1At
    have hMut1 : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows1 1#usize =
        ok (some r1, fun item => alloc.vec.Vec.mk (rows1.slice.set_opt 1#usize item)) := by
      change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice UdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice UdpRow) rows1 1#usize = _
      unfold layer.Rows.Blanket.row_mut
      refine thenOk (a := (rows1.slice, alloc.vec.Vec.mk)) rfl ?_
      have hGet : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice UdpRow)
          rows1.slice 1#usize =
          ok (some r1, fun item => rows1.slice.set_opt 1#usize item) := by
        change ok (rows1.slice.val[(1#usize).val]?, fun item => rows1.slice.set_opt 1#usize item) = _
        rw [hR1At1]
      exact thenOk hGet rfl
    have hCheck0 := bare_ip_loopback_check_empty_send r0 ad hR0Addr hR0Tx
    have hCheck1 := bare_ip_loopback_check_empty_send r1 ad hR1Addr hR1Tx
    have hLoop : fictionet_layer_udp.Udp.check_sources_loop udpMem uSized.rows
        bareIpLoopbackCidr.address 0#u128 ad 2#usize 0#usize = ok rows2 := by
      rw [fictionet_layer_udp.Udp.check_sources_loop]
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
      refine thenOk hMut0 (thenOk (a := rows1) (thenOk hCheck0 rfl)
        (thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) ?_))
      rw [fictionet_layer_udp.Udp.check_sources_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
      refine thenOk hMut1 (thenOk (a := rows2) (thenOk hCheck1 rfl)
        (thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) ?_))
      rw [fictionet_layer_udp.Udp.check_sources_loop]
      simp
    rw [show uSized.addresses = ad from rfl, show uSized.source4 = bareIpLoopbackCidr.address from rfl,
      show uSized.source6 = 0#u128 from rfl]
    exact thenOk hLoop rfl
  have hTcpSetMtu : fictionet_layer_tcp.Tcp.set_device_mtu
      vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host 1500#u32 = ok ss.tcp.host := by
    unfold fictionet_layer_tcp.Tcp.set_device_mtu
    congr 1; rw [← hTcpMtu]
  let uChecked : AppVecUdpState := { uSized with rows := rows2 }
  let udpSynced :=
    { ss.udp with udp := uChecked, payload4_max := 1472#usize, payload6_max := 1452#usize }
  refine ⟨udpSynced, ?_, rfl, hUdpErr, hUdpDef, rfl, rfl⟩
  unfold iface.InterfaceOf.sync_sockets_slow
  have hSrc : Stack.impl.sources ifc.stack = ok (bareIpLoopbackCidr.address, 0#u128) := by
    unfold Stack.impl.sources; rw [hQuiet.sourcesEq]
  have hSiz : Stack.impl.sizes ifc.stack = ok (1480#usize, 1460#usize) := by
    unfold Stack.impl.sizes; rw [hQuiet.sizesEq]
  have hNow : Stack.impl.last_now ifc.stack = ok 0#u64 := by
    unfold Stack.impl.last_now; rw [hQuiet.lastNow]
  have hAddrs : Stack.impl.addresses ifc.stack = ok ad := rfl
  have hSetAddrs : udpSockMem.set_addresses ss.udp.udp.addresses ad = ok ad := rfl
  rw [hSrc, Std.bind_ok, Std.uncurry_apply_pair, hSiz, Std.bind_ok, Std.uncurry_apply_pair,
    hNow, Std.bind_ok, hAddrs, Std.bind_ok, hSetAddrs, Std.bind_ok, hSetSizes, Std.bind_ok]
  refine thenOk hCheckSrc ?_
  rw [hMtu, hTcpSetMtu, Std.bind_ok]
  have hBoot : sockets.upper.SocketSet.has_ipv4_bootstrap vecTcpSocketsMemory udpSockMem
      ({ ss with tcp := { ss.tcp with host := ss.tcp.host }, udp := udpSynced }) = ok false := by
    unfold sockets.upper.SocketSet.has_ipv4_bootstrap
    exact tcp_loopback_has_aux_flag_false_of_clear ss.config_gen hCfgClear
  rw [hBoot, Std.bind_ok]
  have hCfgGen : Stack.impl.config_gen ifc.stack = ok ifc.stack.config_gen := rfl
  rw [hCfgGen, Std.bind_ok, tcp_loopback_aux_gen_set_false_of_clear _ hQuiet.configGenNoAux, Std.bind_ok]
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    sockets.udp.UdpSockets.unblock
  have hUDef : uSized.deferred_at = core.num.U64.MAX := hUdpDef
  simp only [Std.bind_ok, hTcpDef, hUDef, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp only [udpSynced, uChecked, hUDef]

/-- Quiet `pull_phase` on a quiet bare-IP loopback interface with zero TCP
reports and zero UDP sockets. -/
theorem bare_ip_loopback_pull_phase_quiet
    (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets)
    (hQuiet : BareIpLoopbackStackQuiet ifc.stack)
    (hTcpReports : ss.tcp.host.reports_owed = false)
    (hUdpErr : ss.udp.udp.send_error = none)
    (hUdpCount : ss.udp.count = 0#usize) :
    iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem ifc ss =
      ok (true, ifc, { ss with udp_quiet := true }) := by
  have hPullStack : Stack.pull (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpSockMem)
      ifc.stack ss = ok (false, ifc.stack, { ss with udp_quiet := true }) := by
    unfold Stack.pull
    rw [hQuiet.linkOwedUpLen, hQuiet.lastNow, hQuiet.linkDue, u64_max_eq]
    have hNoLink : (decide ((0#usize : Usize) > 0#usize) ||
        decide ((0#u64 : U64) ≥ 18446744073709551615#u64)) = false := by decide
    rw [hNoLink]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.pull sockets.upper.SocketSet.pull_transports
      sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      sockets.udp.UdpSockets.waiting
    rw [hTcpReports, hUdpErr, hUdpCount]
    simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte,
      Std.bind_ok, Std.uncurry_apply_pair, show decide (¬False) = true from rfl]
  unfold iface.InterfaceOf.pull_phase Stack.poll_maintenance_now
  rw [hPullStack, Std.bind_ok]
  have hSync6 : Stack.sync6 ifc.stack = ok (false, ifc.stack) := by
    unfold Stack.sync6 Host.configured6
    rw [Std.bind_ok, hQuiet.ipSixSync, ite_eq_left rfl]
  refine thenOk (a := (false, ifc.stack, { ss with udp_quiet := true }))
    (by exact thenOk hSync6 rfl) ?_
  rfl

/-- Quiet `lower_drain` on a quiet bare-IP loopback interface. -/
theorem bare_ip_loopback_lower_drain_idle
    (ifc : iface.InterfaceOf R0 MB0) (eff : time.Instant) (dev : BareIpLoopbackState)
    (changed : Bool) (hQuiet : BareIpLoopbackStackQuiet ifc.stack) :
    iface.egress.InterfaceOf.lower_drain bareIpLoopbackDevice ifc eff dev changed =
      ok (true, ifc, dev, changed) := by
  have hNeedLink : tx.Stack.needs_link_drain ifc.stack = ok false := by
    unfold tx.Stack.needs_link_drain
    rw [hQuiet.linkOwedLen, hQuiet.lastNow, hQuiet.linkDue, u64_max_eq]
    congr 1
  have hLinkAdv : fictionet_layer_link.Link.advance linkMem ifc.stack.link ifc.stack.last_now =
      ok ifc.stack.link := by
    unfold fictionet_layer_link.Link.advance fictionet_core.layer.call_time
    rw [hQuiet.lastNow, hQuiet.linkNow, u64_max_eq]
    simp only [show (0#u64 : U64) < 18446744073709551615#u64 by decide,
      show ¬ ((0#u64 : U64) < 0#u64) by decide, ↓reduceIte, Std.bind_ok]
  have hNeedIp : tx.Stack.needs_ip_drain ifc.stack = ok false := by
    unfold tx.Stack.needs_ip_drain Host.identification_retry_due reasm.Reassembly.wake
    rw [hQuiet.ipIdent4Wake, hQuiet.ipIcmpLen, hQuiet.ipRoutes4Len, hQuiet.ipRoutes6Len,
      hQuiet.ipReasmEarliest, hQuiet.ipWantWake, hQuiet.lastNow, u64_max_eq]
    simp only [lift, Std.bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq]
    decide
  have hPmtu : Host.path_mtu_clock (ipMem R0 MB0) ifc.stack.ip.host ifc.stack.last_now =
      ok ifc.stack.ip.host := by
    unfold Host.path_mtu_clock
    rw [hQuiet.ipHasPmtu4, hQuiet.ipHasPmtu6]; rfl
  have hStep : iface.egress.InterfaceOf.lower_step bareIpLoopbackDevice ifc.stack eff dev =
      ok (.Nothing, ifc.stack, dev) := by
    unfold iface.egress.InterfaceOf.lower_step tx.Stack.prepare_lower
    rw [hNeedLink, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hLinkAdv, Std.bind_ok]
    have hStackLinkEta : ({ ifc.stack with link := ifc.stack.link } : Stack R0 MB0) = ifc.stack := rfl
    rw [hStackLinkEta, hNeedIp, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hPmtu, Std.bind_ok, Std.bind_ok]; rfl
  exact StackGlue.lower_drain_of_run (.idle hStep)

/-- `tx.Stack.tx_ip_header` succeeds with a 20-byte IPv4 header for any TCP
request from `192.0.2.1` to `192.0.2.1` of payload at most `1480` bytes. -/
theorem bare_ip_loopback_tx_ip_header_tcp
    (s : Stack R0 MB0) (req : fictionet_interface_datagrams.IpSend U32 Unit)
    (hQuiet : BareIpLoopbackStackQuiet s)
    (hSrc : req.source = .V4 loopbackIpv4Octets)
    (hDst : req.destination = .V4 loopbackIpv4Octets)
    (hHop : req.hop_limit = none)
    (hDf : req.df_mode = .Want)
    (hLen : req.payload ≤ 1480#u32) :
    ∃ totalBytes : U32,
      (20#u32 + req.payload : Result U32) = ok totalBytes ∧
      tx.Stack.tx_ip_header s req =
        ok (.Now
          { len := 20#usize,
            requested := { next_hop := .V4 loopbackIpv4Octets, bytes := totalBytes, tos := req.tos },
            least := 0#usize }) := by
  obtain ⟨tot, hTot, _⟩ := Library.ok_of_spec
    (U32.add_spec (x := 20#u32) (y := req.payload) (by scalar_tac))
  refine ⟨tot, hTot, ?_⟩
  unfold tx.Stack.tx_ip_header
  have hCarr : fictionet_layer_link.Link.supports_family linkMem s.link req.destination =
      ok true := by
    rw [hDst]; rfl
  rw [hCarr, Std.bind_ok]
  have hTop : core.num.U32.from_be_bytes loopbackIpv4Octets >>> 24#i32 = ok 192#u32 := by
    rw [loopback_ipv4_u32]
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
    rw [hv]; congr 1; apply UScalar.eq_of_val_eq
    simpa [bareIpLoopbackCidr] using hvv
  have hHolds : Host.holds4 (ipMem R0 MB0) s.ip.host bareIpLoopbackCidr.address = ok true := by
    unfold Host.holds4
    refine thenOk (a := s.ip.host.v4.to_slice) rfl ?_
    rw [Host.holds4_loop, hQuiet.ipV4Len]
    simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte]
    have hIdx : Slice.index_usize s.ip.host.v4.to_slice 0#usize = ok bareIpLoopbackCidr := by
      obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec
        (Slice.index_usize_spec s.ip.host.v4.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice]))
      have hC : c = bareIpLoopbackCidr := by
        simp only [Array.val_to_slice] at hcv
        have hGet := hQuiet.ipV4Head
        rw [List.getElem?_eq_getElem (by simp)] at hGet
        exact hcv.trans (Option.some.inj hGet)
      rwa [hC] at hc
    rw [hIdx, Std.bind_ok]; simp
  have hDirect := loopback_is_direct4 s hQuiet
  have hHop4 : IpEffect.Hop4 (ipMem R0 MB0) s.ip.host 192#u32 bareIpLoopbackCidr.address
      bareIpLoopbackCidr.address req.tos (some bareIpLoopbackCidr.address) := by
    rcases hQuiet.last4Ok with hLast0 | hLastHit
    · refine .lookup (Or.inr (by unfold IpEffect.cachedHop4; rw [hLast0])) ?_
      unfold Host.next_hop4_for_at; rw [hDirect, Std.bind_ok]; rfl
    · exact .cached (by decide) (by unfold IpEffect.cachedHop4; rw [hLastHit]; simp)
  have hHeader4 : Host.header4 (ipMem R0 MB0) s.ip.host ({ req with options := () })
      bareIpLoopbackCidr.address bareIpLoopbackCidr.address (some (.V4 loopbackIpv4Octets)) =
      ok (.Now
        { len := 20#usize,
          requested := { next_hop := .V4 loopbackIpv4Octets, bytes := tot, tos := req.tos },
          least := 0#usize }) := by
    have hPm4 : Host.payload_max4 (ipMem R0 MB0) s.ip.host bareIpLoopbackCidr.address = ok 1480#u32 := by
      unfold Host.payload_max4
      rw [hQuiet.ipHasPmtu4,
        show s.ip.host.payload_max = (1480#u32, s.ip.host.payload_max.2) from Prod.ext hQuiet.ipPayloadMax4 rfl]
      rfl
    unfold Host.header4 header_to Host.send_df4
    rw [hPm4, Std.bind_ok, hQuiet.ipHasPmtu4]
    have hNotGt : ¬ (req.payload > 1480#u32) := by scalar_tac
    have hV4Hdr : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hLen20 : fictionet_interface_datagrams.length 20#usize = ok 20#u32 := by
      unfold fictionet_interface_datagrams.length
      rw [u32_max_eq,
        show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
        Std.bind_ok, ite_eq_right (by intro hGt; scalar_tac)]
      congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)
    simp only [hNotGt, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hV4Hdr, hLen20, hTot, hDf]
  have hAddr4 : IpEffect.Address4 (some bareIpLoopbackCidr.address) (some (.V4 loopbackIpv4Octets)) := by
    have hBe : addresses.Address.v4 bareIpLoopbackCidr.address = ok (.V4 loopbackIpv4Octets) := by
      unfold addresses.Address.v4
      simp only [lift, Std.bind_ok, ok.injEq, addresses.Address.V4.injEq]
      apply Aeneas.Std.Array.ext
      rw [CodecMeaning.u32_to_be_bytes]
      unfold bareIpLoopbackCidr loopbackIpv4Octets; decide
    exact .some hBe
  have hReqHdr : Host.header_for (ipMem R0 MB0) s.ip.host ({ req with options := () }) =
      ok (.Now
        { len := 20#usize,
          requested := { next_hop := .V4 loopbackIpv4Octets, bytes := tot, tos := req.tos },
          least := 0#usize }) := by
    refine (IpEffect.header_for_effect (ipMem R0 MB0) s.ip.host ({ req with options := () }) _).mpr ?_
    refine .held (d := loopbackIpv4Octets) (s := loopbackIpv4Octets) (top := 192#u32) hDst hSrc
      (by unfold IpEffect.ttl4; rw [hHop, hQuiet.ipHopLimit]; decide) hTop (by decide)
      (by rw [loopback_ipv4_u32]; exact hHolds) ?_
    rw [loopback_ipv4_u32]
    exact .routed hTop (by decide) (by decide) hHop4 hAddr4 hHeader4
  rw [hReqHdr, Std.bind_ok]; rfl

/-- `Ip.wrap` on a quiet bare-IP loopback stack for `192.0.2.1 -> 192.0.2.1` TCP
writes a valid 20-byte IPv4 header preserving the TCP payload and preserves
`BareIpLoopbackStackQuiet`. -/
theorem bare_ip_loopback_ip_wrap_tcp
    (s : Stack R0 MB0) (req : fictionet_interface_datagrams.IpSend U32 Unit) (out : Slice U8)
    (hQuiet : BareIpLoopbackStackQuiet s)
    (hSrc : req.source = .V4 loopbackIpv4Octets)
    (hDst : req.destination = .V4 loopbackIpv4Octets)
    (hProto : req.protocol = 6#u8)
    (hHop : req.hop_limit = none)
    (hDf : req.df_mode = .Want)
    (h20 : 20 ≤ out.length) (hMax : out.length ≤ 1500) :
    ∃ (ip' : StackEffect.StackIp R0 MB0) (out' : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram),
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
          (ipMem R0 MB0) s.ip 0#u64 req out = ok (ip', out') ∧
      BareIpLoopbackStackQuiet { s with ip := ip', turn := .Second } ∧
      out'.length = out.length ∧
      (wireBytes out'.val).drop 20 = (wireBytes out.val).drop 20 ∧
      FictionetSpec.Ip.Ipv4Encodes d (wireBytes out'.val) ∧
      d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = out.length ∧
      d.header.tos.toNat = req.tos.val ∧ d.header.identification.toNat = 0 ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = 64 ∧ d.header.protocol.toNat = 6 ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.options = [] ∧
      d.payload = (wireBytes out.val).drop 20 := by
  obtain ⟨⟨okFlag, out'⟩, hWrite, hWriteSpec⟩ := Library.ok_of_spec
    (Ipv4Write.ipv4_header_write out
      { tos := req.tos, identification := 0#u16, dont_fragment := true, ttl := 64#u8,
        protocol := 6#u8, source := bareIpLoopbackCidr.address,
        destination := bareIpLoopbackCidr.address })
  have hFlagTrue : okFlag = true := by
    cases okFlag
    · exfalso; exact hWriteSpec.2 ⟨h20, by omega⟩
    · rfl
  subst hFlagTrue
  obtain ⟨-, -, hOutLen, hDrop, d, hEnc, hIhl, hTot, hTos, hId, -, hDfW, hMf, hOff, hTtl, hPr,
    hSrcW, hDstW, hOpts, hPay⟩ := hWriteSpec
  have hDirect := loopback_is_direct4 s hQuiet
  let host' : StackHost R0 MB0 :=
    { s.ip.host with
      last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
      last4_until := core.num.U64.MAX }
  have hHostStep :
      (if s.ip.host.last4.1 != bareIpLoopbackCidr.address then
        Host.cache_hop4 (ipMem R0 MB0) ({ s.ip.host with config := s.ip.host.config, now := 0#u64 })
          bareIpLoopbackCidr.address bareIpLoopbackCidr.address req.tos
      else ok { s.ip.host with config := s.ip.host.config, now := 0#u64 }) = ok host' ∨
      (if s.ip.host.last4.1 != bareIpLoopbackCidr.address then
        Host.cache_hop4 (ipMem R0 MB0) ({ s.ip.host with config := s.ip.host.config, now := 0#u64 })
          bareIpLoopbackCidr.address bareIpLoopbackCidr.address req.tos
      else ok { s.ip.host with config := s.ip.host.config, now := 0#u64 }) = ok s.ip.host := by
    have hEta : ({ s.ip.host with config := s.ip.host.config, now := 0#u64 } : StackHost R0 MB0) = s.ip.host := by
      rw [← hQuiet.ipHostNow]
    rw [hEta]
    rcases hQuiet.last4Ok with hLast0 | hLastHit
    · left
      rw [hLast0]
      simp only [show (0#u32 : U32) ≠ bareIpLoopbackCidr.address by unfold bareIpLoopbackCidr; decide,
        bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold Host.cache_hop4
      rw [hQuiet.ipRedirect4Set]
      obtain ⟨s24, hs24, hs24v, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
      obtain ⟨s16, hs16, hs16v, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 16#i32) (by decide) (by decide))
      have hS24 : s24 = 192#u32 := UScalar.eq_of_val_eq (by simpa [bareIpLoopbackCidr] using hs24v)
      have hS16 : s16 = 49152#u32 := UScalar.eq_of_val_eq (by simpa [bareIpLoopbackCidr] using hs16v)
      subst hS24; subst hS16
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, hs24, hs16,
        hQuiet.ipV4Len, hQuiet.ipRoutes4Len]
      have hCond :
          (decide True && decide (¬False) && decide True &&
            (192#u32 != 0#u32) && (49152#u32 != 43518#u32)) = true := by decide
      rw [hCond]
      simp only [↓reduceIte]
      have hNH : Host.next_hop4_for_at (ipMem R0 MB0) s.ip.host bareIpLoopbackCidr.address
          bareIpLoopbackCidr.address req.tos s.ip.host.now = ok (some bareIpLoopbackCidr.address) := by
        unfold Host.next_hop4_for_at; rw [hDirect, Std.bind_ok]; rfl
      have hEta2 :
          ({ s.ip.host with v4_len := 1#usize, routes4_len := 0#usize, redirect4_set := false } :
            StackHost R0 MB0) = s.ip.host := by
        rw [← hQuiet.ipV4Len, ← hQuiet.ipRoutes4Len, ← hQuiet.ipRedirect4Set]
      rw [hEta2, hNH, Std.bind_ok]
      congr 1; simp [host', hQuiet.ipV4Len, hQuiet.ipRoutes4Len, hQuiet.ipRedirect4Set]
    · right
      rw [hLastHit]; simp
  rcases hHostStep with hH | hH
  · refine ⟨{ s.ip with host := host' }, out', d, ?_, ?_, hOutLen, hDrop, hEnc, hIhl, hTot, hTos,
      hId, hDfW, hMf, hOff, hTtl, hPr, hSrcW, hDstW, hOpts, hPay⟩
    · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
        fictionet_core.layer.call_time
      rw [hQuiet.ipHostNow, hHop, hQuiet.ipHopLimit, hSrc, hDst, hProto, hDf, u64_max_eq]
      simp only [show (0#u64 : U64) < 18446744073709551615#u64 by decide,
        show ¬ ((0#u64 : U64) > 0#u64) by decide,
        ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, lift, loopback_ipv4_u32]
      refine thenOk hH ?_
      have hDfSet : Host.send_df4 (ipMem R0 MB0) host' .Want bareIpLoopbackCidr.address = ok .Set := by
        unfold Host.send_df4; rw [show host'.has_pmtu4 = false from hQuiet.ipHasPmtu4]; simp
      rw [hDfSet, Std.bind_ok, hWrite, Std.bind_ok, Std.uncurry_apply_pair]
    · exact { hQuiet with last4Ok := Or.inr rfl }
  · refine ⟨s.ip, out', d, ?_, ?_, hOutLen, hDrop, hEnc, hIhl, hTot, hTos,
      hId, hDfW, hMf, hOff, hTtl, hPr, hSrcW, hDstW, hOpts, hPay⟩
    · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
        fictionet_core.layer.call_time
      rw [hQuiet.ipHostNow, hHop, hQuiet.ipHopLimit, hSrc, hDst, hProto, hDf, u64_max_eq]
      simp only [show (0#u64 : U64) < 18446744073709551615#u64 by decide,
        show ¬ ((0#u64 : U64) > 0#u64) by decide,
        ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, lift, loopback_ipv4_u32]
      refine thenOk hH ?_
      have hDfSet : Host.send_df4 (ipMem R0 MB0) s.ip.host .Want bareIpLoopbackCidr.address = ok .Set := by
        unfold Host.send_df4; rw [hQuiet.ipHasPmtu4]; simp
      rw [hDfSet, Std.bind_ok, hWrite, Std.bind_ok, Std.uncurry_apply_pair]
    · exact { hQuiet with }

#print axioms bare_ip_loopback_sync_sockets_slow_empty_udp
#print axioms bare_ip_loopback_pull_phase_quiet
#print axioms bare_ip_loopback_lower_drain_idle
#print axioms bare_ip_loopback_tx_ip_header_tcp
#print axioms bare_ip_loopback_ip_wrap_tcp

end StackGlue.Poll
