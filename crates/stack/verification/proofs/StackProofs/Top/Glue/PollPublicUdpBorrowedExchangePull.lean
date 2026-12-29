import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSync
import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Top.Glue.TwoUdpRows
import UdpLayer.Top.NamedSource
import StackProofs.Effect.Time.MaxInstantMs
import StackProofs.Lemmas.StandardMessages

/-! # Borrowed bare-IP loopback UDP sender selection and pull phases

Proves exact evaluations of `Udp.sendable` and
`InterfaceOf.pull_phase` (both with row 0 queued for Poll 1 and with both
transmit queues empty for Poll 2) on the configured bare-IP loopback interface
and 2-row borrowed-slice `SocketSet`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)

/-- A borrowed table of two sockets, read as its slice. -/
theorem borrow_two_rows {rows : Slice BorrowRow} {a b : BorrowRow} :
    TwoUdpRows borrowUdpMem rows a b ↔ rows = mkSlice [a, b] (by simp) := by
  constructor
  · intro two
    exact Slice.ext _ _ (two_items (congrArg UScalar.val (Library.ok_inj ((borrow_rows_count rows).symm.trans two.count)))
      (Library.ok_inj ((borrow_rows_get rows _).symm.trans two.first))
      (Library.ok_inj ((borrow_rows_get rows _).symm.trans two.second)))
  · rintro rfl
    exact ⟨borrow_rows_count2 a b, borrow_rows_get0 a b, borrow_rows_get1 a b⟩

/-- A datagram from the host's address to itself may go under `size4_max = 1480`, checked or not. -/
theorem borrow_udp_sendable (u : AppBorrowUdpState) (m : Meta)
    (hSrc : u.source4 = bareIpLoopbackCidr.address)
    (hS4 : u.size4_max = 1480#usize) (hS6 : u.size6_max = 1460#usize)
    (hLoc : m.local = .V4 borrowedBareIpLoopbackOctets) (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets)
    (hFit : m.len.val ≤ 1452) :
    Udp.sendable borrowUdpMem u m = ok true :=
  UdpLayerTop.own_source_sendable borrowUdpMem hLoc hRem
    (borrowedBareIpLoopbackOctets_from_be_bytes.trans hSrc.symm) (hSrc ▸ bareIpLoopbackAddr_ne_zero)
    (hSrc ▸ bareIpLoopbackAddr_not_group4) (by rw [hS4, hS6, hRem]; exact borrow_fits_family_v4_1480 m.len hFit)

private theorem stack_pull_idle_link {R MB : Usize} {s : stackOn! lm R MB}
    (hOwedUp : s.link.owed_up_len = 0#usize)
    (hLinkDue : s.link_due = core.num.U64.MAX)
    (hLastLe : s.last_now ≤ facade.MAX_INSTANT_MS) :
    ((s.link.owed_up_len > 0#usize) || (s.last_now ≥ s.link_due)) = false := by
  have hLt : ¬ s.last_now ≥ s.link_due := by
    rw [hLinkDue]
    change ¬ core.num.U64.MAX.val ≤ s.last_now.val
    simp only [StackTime.max_instant_ms_eq] at hLastLe
    have hM : s.last_now.val ≤ 9223372036854775 := hLastLe
    have hMax : core.num.U64.MAX.val = 18446744073709551615 := by decide
    omega
  simp [hOwedUp, hLt]

/-- `InterfaceOf.pull_phase` with a datagram that may go queued on row 0 and row 1
empty returns `ok (false, iface1, { sSync with udp_quiet := false })` (`udp_tx_empty = false`). -/
theorem borrow_pull_phase_queued
    {R MB : Usize} {iface1 : ifaceOn! lm R MB} {sSync : AppBorrowSockets}
    {rowA : BorrowRow} {m : Meta} {met : Slice Meta} {pay : Slice U8} {portA : U16}
    (hOwedUp : iface1.stack.link.owed_up_len = 0#usize)
    (hLinkDue : iface1.stack.link_due = core.num.U64.MAX)
    (hLastLe : iface1.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hGenEq : iface1.stack.generation = iface1.stack.ip.host.six.changes)
    (hTcpRep : sSync.tcp.host.reports_owed = false) (hTcpDef : sSync.tcp.host.deferred_mask = 0#u8)
    (hUdpCount : sSync.udp.count = 2#usize)
    (lone : UdpLayerTop.OnlySend borrowUdpMem sSync.udp.udp 2#usize 0#usize rowA m met pay)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want)
    (hSendable : Udp.sendable borrowUdpMem sSync.udp.udp m = ok true) :
    iface.InterfaceOf.pull_phase lm.mem borrowTcpSocketsMemory borrowUdpSockMem iface1 sSync =
      ok (false, iface1, { sSync with udp_quiet := false }) := by
  have hTcpPull : sockets.tcp.TcpSockets.pull_reports borrowTcpSocketsMemory sSync.tcp
      iface1.stack.last_now = ok (false, sSync.tcp) := tcp_pull_reports_quiet hTcpRep (.inl hTcpDef)
  have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count sSync.udp.udp.rows = ok 2#usize :=
    lone.count
  have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row sSync.udp.udp.rows 0#usize =
      ok (some rowA) := lone.row
  have hWaiting : sockets.udp.UdpSockets.waiting borrowUdpSockMem sSync.udp = ok true := by
    have hTx0 : sockets.udp.UdpSockets.tx_len borrowUdpSockMem sSync.udp 0#usize = ok rowA.tx.len := by
      unfold sockets.udp.UdpSockets.tx_len
      have hR0' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          sSync.udp.udp.rows 0#usize = ok (some rowA) := hR0
      simp only [hR0', Std.bind_ok]
    have hGt : rowA.tx.len > 0#usize := by change 0 < rowA.tx.len.val; simp [lone.view.len]
    have hL0 : sockets.udp.UdpSockets.first_waiting_loop borrowUdpSockMem sSync.udp 2#usize 0#usize =
        ok 0#usize := by
      rw [sockets.udp.UdpSockets.first_waiting_loop]
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, hTx0, hGt, Std.bind_ok]
    have hNe : (0#usize : Usize) ≠ core.num.Usize.MAX := by
      intro h
      have h0 : 0 = core.num.Usize.MAX.val := congrArg UScalar.val h
      have hMax : core.num.Usize.MAX.val = Usize.max := rfl
      have hGe := usize_max_ge_2
      omega
    unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.first_waiting sockets.udp.UdpSockets.rows
    have hCnt' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        sSync.udp.udp.rows = ok 2#usize := hCnt
    rw [hUdpCount, hCnt', Std.bind_ok]
    simp only [show (2#usize : Usize) ≠ 0#usize by decide,
      show (2#usize : Usize) ≠ 1#usize by decide, ↓reduceIte, Std.bind_ok, hL0]
    exact congrArg ok (by simp [hNe])
  have hUdpPull :
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        borrowUdpMem sSync.udp.udp iface1.stack.last_now = ok (.Nothing, sSync.udp.udp) :=
    lone.pull (UdpLayerTop.rows_ok (borrowUdpStorageLaws .Off).rows) _ (by simp [unspecified_source, hEnt]) hSendable
  have hPullAll : sockets.udp.UdpSockets.pull_all borrowUdpSockMem sSync.udp iface1.stack.last_now =
      ok (false, sSync.udp) := by
    have hCnt' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        sSync.udp.udp.rows = ok 2#usize := hCnt
    exact (StackEffect.udpSockets_pull_all_several hCnt' (by decide)).mpr
      (.last (pull_once_unnoted (udp := borrowUdpSockMem) (p := .Nothing) sSync.udp hUdpPull rfl) (.inr rfl))
  have hSync6 : Stack.sync6 lm.mem iface1.stack = ok (false, iface1.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6
    simp [hGenEq]
  have hPT : sockets.SocketSet.Insts.Fictionet_stackUpper.pull borrowTcpSocketsMemory borrowUdpSockMem
      sSync iface1.stack.last_now = ok { sSync with udp_quiet := false } :=
    StackEffect.socketSet_pull_transports_iff.mpr
      ⟨_, StackEffect.socketSet_pull_tcp_iff.mpr ⟨_, _, hTcpPull, rfl⟩,
        .inr ⟨.inr hWaiting, _, _, hPullAll, by simp⟩⟩
  have hMaint : Stack.poll_maintenance_now
      lm.mem (sockets.SocketSet.Insts.Fictionet_stackUpper borrowTcpSocketsMemory borrowUdpSockMem)
      iface1.stack sSync = ok (false, iface1.stack, { sSync with udp_quiet := false }) := by
    unfold Stack.poll_maintenance_now Stack.pull
    rw [stack_pull_idle_link hOwedUp hLinkDue hLastLe]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hPT, hSync6]
  unfold iface.InterfaceOf.pull_phase
  rw [hMaint, Std.bind_ok]
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- `InterfaceOf.pull_phase` when both rows have empty transmit queues returns
`ok (true, ifaceN, { ss with udp_quiet := true })` (`udp_tx_empty = true`). -/
theorem borrow_pull_phase_empty
    {R MB : Usize} {ifaceN : ifaceOn! lm R MB} {ss : AppBorrowSockets}
    {rowA rowB : BorrowRow}
    (hOwedUp : ifaceN.stack.link.owed_up_len = 0#usize)
    (hLinkDue : ifaceN.stack.link_due = core.num.U64.MAX)
    (hLastLe : ifaceN.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hGenEq : ifaceN.stack.generation = ifaceN.stack.ip.host.six.changes)
    (hTcpRep : ss.tcp.host.reports_owed = false) (hTcpDef : ss.tcp.host.deferred_mask = 0#u8)
    (hRows : ss.udp.udp.rows = mkSlice [rowA, rowB] (by simp))
    (hSendErr : ss.udp.udp.send_error = none)
    (hEmptyA : rowA.tx.len = 0#usize) (hEmptyB : rowB.tx.len = 0#usize) :
    iface.InterfaceOf.pull_phase lm.mem borrowTcpSocketsMemory borrowUdpSockMem ifaceN ss =
      ok (true, ifaceN, { ss with udp_quiet := true }) := by
  have hTcpPull : sockets.tcp.TcpSockets.pull_reports borrowTcpSocketsMemory ss.tcp
      ifaceN.stack.last_now = ok (false, ss.tcp) := tcp_pull_reports_quiet hTcpRep (.inl hTcpDef)
  have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count ss.udp.udp.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row ss.udp.udp.rows 0#usize =
      ok (some rowA) := by
    rw [hRows]; exact borrow_rows_get0 rowA rowB
  have hR1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row ss.udp.udp.rows 1#usize =
      ok (some rowB) := by
    rw [hRows]; exact borrow_rows_get1 rowA rowB
  have hNotWaiting : sockets.udp.UdpSockets.waiting borrowUdpSockMem ss.udp = ok false := by
    have hL2 : sockets.udp.UdpSockets.first_waiting_loop borrowUdpSockMem ss.udp 2#usize 2#usize =
        ok core.num.Usize.MAX := by rw [sockets.udp.UdpSockets.first_waiting_loop]; simp
    have hTx0 : sockets.udp.UdpSockets.tx_len borrowUdpSockMem ss.udp 0#usize = ok 0#usize := by
      unfold sockets.udp.UdpSockets.tx_len
      have hR0' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          ss.udp.udp.rows 0#usize = ok (some rowA) := hR0
      simp only [hR0', Std.bind_ok, hEmptyA]
    have hTx1 : sockets.udp.UdpSockets.tx_len borrowUdpSockMem ss.udp 1#usize = ok 0#usize := by
      unfold sockets.udp.UdpSockets.tx_len
      have hR1' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          ss.udp.udp.rows 1#usize = ok (some rowB) := hR1
      simp only [hR1', Std.bind_ok, hEmptyB]
    have hL1 : sockets.udp.UdpSockets.first_waiting_loop borrowUdpSockMem ss.udp 2#usize 1#usize =
        ok core.num.Usize.MAX := by
      rw [sockets.udp.UdpSockets.first_waiting_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, hTx1,
        show ¬ (0#usize : Usize) > 0#usize by decide, Std.bind_ok,
        StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, hL2]
    have hL0 : sockets.udp.UdpSockets.first_waiting_loop borrowUdpSockMem ss.udp 2#usize 0#usize =
        ok core.num.Usize.MAX := by
      rw [sockets.udp.UdpSockets.first_waiting_loop]
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, hTx0,
        show ¬ (0#usize : Usize) > 0#usize by decide, Std.bind_ok,
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, hL1]
    unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.first_waiting sockets.udp.UdpSockets.rows
    have hCnt' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        ss.udp.udp.rows = ok 2#usize := hCnt
    rw [hCnt', Std.bind_ok]
    by_cases hC0 : ss.udp.count = 0#usize
    · simp only [hC0, ↓reduceIte]
    · simp only [hC0, show (2#usize : Usize) ≠ 1#usize by decide, ↓reduceIte, Std.bind_ok, hL0,
        bne_self_eq_false]
  have hSync6 : Stack.sync6 lm.mem ifaceN.stack = ok (false, ifaceN.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6; simp [hGenEq]
  have hPT : sockets.SocketSet.Insts.Fictionet_stackUpper.pull borrowTcpSocketsMemory borrowUdpSockMem
      ss ifaceN.stack.last_now = ok { ss with udp_quiet := true } :=
    StackEffect.socketSet_pull_transports_iff.mpr
      ⟨_, StackEffect.socketSet_pull_tcp_iff.mpr ⟨_, _, hTcpPull, rfl⟩, .inl ⟨hSendErr, hNotWaiting, by simp⟩⟩
  have hMaint : Stack.poll_maintenance_now
      lm.mem (sockets.SocketSet.Insts.Fictionet_stackUpper borrowTcpSocketsMemory borrowUdpSockMem)
      ifaceN.stack ss = ok (false, ifaceN.stack, { ss with udp_quiet := true }) := by
    unfold Stack.poll_maintenance_now Stack.pull
    rw [stack_pull_idle_link hOwedUp hLinkDue hLastLe]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hPT, hSync6]
  unfold iface.InterfaceOf.pull_phase
  rw [hMaint, Std.bind_ok]
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

#print axioms borrow_udp_sendable
#print axioms borrow_pull_phase_queued
#print axioms borrow_pull_phase_empty

end StackGlue.Poll
