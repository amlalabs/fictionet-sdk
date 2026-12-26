import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollSync
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.LowerDrain
import IpLayer.Effect.Host.HeaderFor
import Ipv4Write
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources
import IpLayer.Effect.Host.CacheHop4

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

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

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
      udpSynced.udp.deferred_at = core.num.U64.MAX := by
  obtain ⟨r0, r1, rows, addr0, addr1, tx0, tx1⟩ : ∃ r0 r1 : UdpRow, ss.udp.udp.rows.slice.val = [r0, r1] ∧
      r0.address = none ∧ r1.address = none ∧ r0.tx.len = 0#usize ∧ r1.tx.len = 0#usize := by
    rw [hUdpRows]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨checked, gen, run, _, genCall, _⟩ := bare_ip_loopback_sync_pair ifc ss r0 r1 _ _ hQuiet.sourcesEq hQuiet.sizesEq
    rows hTcpDef hUdpDef (tcp_loopback_has_aux_flag_false_of_clear _ hCfgClear)
    (bare_ip_loopback_check_empty_send r0 _ addr0 tx0) (bare_ip_loopback_check_empty_send r1 _ addr1 tx1)
  obtain rfl := Library.ok_inj ((tcp_loopback_aux_gen_set_false_of_clear _ hQuiet.configGenNoAux).symm.trans genCall)
  have host : { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu } = ss.tcp.host := by rw [hMtu, ← hTcpMtu]
  rw [loopbackTold, host] at run
  exact ⟨_, run, rfl, hUdpErr, hUdpDef⟩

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
    unfold tx.Stack.needs_ip_drain reasm.Reassembly.wake
    rw [hQuiet.ipIcmpLen, hQuiet.ipRoutes4Len, hQuiet.ipRoutes6Len,
      hQuiet.ipReasmEarliest, hQuiet.ipWantWake, hQuiet.lastNow, u64_max_eq]
    simp only [lift, Std.bind_ok, ok.injEq]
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
      bareIpLoopbackCidr.address (some (.V4 loopbackIpv4Octets)) =
      ok (.Now
        { len := 20#usize,
          requested := { next_hop := .V4 loopbackIpv4Octets, bytes := tot, tos := req.tos },
          least := 0#usize }) := by
    have hPm4 : Host.payload_max4 (ipMem R0 MB0) s.ip.host bareIpLoopbackCidr.address = ok 1480#u32 := by
      unfold Host.payload_max4
      rw [hQuiet.ipHasPmtu4,
        show s.ip.host.payload_max = (1480#u32, s.ip.host.payload_max.2) from Prod.ext hQuiet.ipPayloadMax4 rfl]
      rfl
    unfold Host.header4 header_to
    rw [hPm4, Std.bind_ok]
    have hNotGt : ¬ (req.payload > 1480#u32) := by scalar_tac
    have hV4Hdr : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hLen20 : fictionet_interface_datagrams.length 20#usize = ok 20#u32 := by
      unfold fictionet_interface_datagrams.length
      rw [u32_max_eq,
        show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
        Std.bind_ok, ite_eq_right (by intro hGt; scalar_tac)]
      congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)
    simp only [hNotGt, ↓reduceIte, Std.bind_ok, hV4Hdr, hLen20, hTot]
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
      refine IpEffect.cache_hop4_effect.mpr (.filled
        ⟨hQuiet.ipV4Len, hQuiet.ipRedirect4Set, hQuiet.ipRoutes4Len, by decide, by decide⟩ ?_)
      unfold Host.next_hop4_for_at; rw [hDirect, Std.bind_ok]; rfl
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
      refine thenOk hDfSet (thenOk (a := (host', 0#u16)) rfl (thenOk (a := true) rfl ?_))
      exact thenOk hWrite rfl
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
      refine thenOk hDfSet (thenOk (a := (s.ip.host, 0#u16)) rfl (thenOk (a := true) rfl ?_))
      exact thenOk hWrite rfl
    · exact { hQuiet with }

#print axioms bare_ip_loopback_sync_sockets_slow_empty_udp
#print axioms bare_ip_loopback_pull_phase_quiet
#print axioms bare_ip_loopback_lower_drain_idle
#print axioms bare_ip_loopback_tx_ip_header_tcp
#print axioms bare_ip_loopback_ip_wrap_tcp

end StackGlue.Poll
