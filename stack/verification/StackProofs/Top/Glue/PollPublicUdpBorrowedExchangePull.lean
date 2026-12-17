import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSync

/-! # Borrowed bare-IP loopback UDP sender selection and pull phases

Proves exact evaluations of `Udp.next_sender`, `Udp.sendable`, and
`InterfaceOf.pull_phase` (both with row 0 queued for Poll 1 and with both
transmit queues empty for Poll 2) on the configured bare-IP loopback interface
and 2-row borrowed-slice `SocketSet`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- `Udp.next_sender` selects row `0` when `turn = 0`, row 0 has nonempty `tx`,
and there are 2 rows. -/
theorem borrow_udp_next_sender_zero (u : AppBorrowUdpState) (rowA rowB : BorrowRow)
    (hRows : u.rows = mkSlice [rowA, rowB] (by simp))
    (hTurn : u.turn = 0#usize) (hTxPos : 0 < rowA.tx.len.val) :
    Udp.next_sender borrowUdpMem u = ok (some 0#usize) := by
  have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 0#usize = ok (some rowA) := by
    rw [hRows]; exact borrow_rows_get0 rowA rowB
  have hGt : rowA.tx.len > 0#usize := hTxPos
  unfold Udp.next_sender
  rw [hCnt, Std.bind_ok]
  simp only [hTurn, show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, Std.bind_ok]
  rw [Udp.next_sender_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, hR0, hGt, Std.bind_ok]

/-- `Udp.next_sender` returns `none` when both rows have empty transmit queues. -/
theorem borrow_udp_next_sender_none (u : AppBorrowUdpState) (rowA rowB : BorrowRow)
    (hRows : u.rows = mkSlice [rowA, rowB] (by simp))
    (hTurn : u.turn < 2#usize)
    (hEmptyA : rowA.tx.len = 0#usize) (hEmptyB : rowB.tx.len = 0#usize) :
    Udp.next_sender borrowUdpMem u = ok none := by
  have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  have hRowEmpty : ∀ (i : Usize), i < 2#usize →
      ∃ r, borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some r) ∧
        r.tx.len = 0#usize := by
    intro i hi
    have hVal : i.val = 0 ∨ i.val = 1 := by change i.val < 2 at hi; omega
    rcases hVal with h0 | h1
    · have hi0 : i = 0#usize := UScalar.eq_of_val_eq h0
      subst hi0; exact ⟨rowA, by rw [hRows]; exact borrow_rows_get0 rowA rowB, hEmptyA⟩
    · have hi1 : i = 1#usize := UScalar.eq_of_val_eq h1
      subst hi1; exact ⟨rowB, by rw [hRows]; exact borrow_rows_get1 rowA rowB, hEmptyB⟩
  have hLoop : ∀ (k : Nat) (at_ seen : Usize), at_ < 2#usize → seen.val + k = 2 →
      Udp.next_sender_loop borrowUdpMem u.rows 2#usize at_ seen = ok none := by
    intro k; induction k with
    | zero =>
      intro at_ seen _ hSum
      have hGe : ¬ seen < 2#usize := by change ¬ seen.val < 2; omega
      rw [Udp.next_sender_loop, ite_eq_right hGe]
    | succ m ih =>
      intro at_ seen hAt hSum
      have hSeenLt : seen < 2#usize := by change seen.val < 2; omega
      obtain ⟨r, hR, hZero⟩ := hRowEmpty at_ hAt
      obtain ⟨at1, hAtAdd, hAt1⟩ := Library.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨seen1, hSeenAdd, hSeen1⟩ := Library.ok_of_spec
        (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
      have hAt1V : at1.val = at_.val + 1 := hAt1
      have hSeen1V : seen1.val = seen.val + 1 := hSeen1
      rw [Udp.next_sender_loop, ite_eq_left hSeenLt]
      simp only [hR, hZero, show ¬ (0#usize : Usize) > 0#usize by decide, ↓reduceIte,
        Std.bind_ok, hAtAdd, hSeenAdd]
      by_cases hEq2 : at1 = 2#usize
      · simp only [hEq2, ↓reduceIte]
        exact ih 0#usize seen1 (by decide) (by omega)
      · simp only [hEq2, ↓reduceIte]
        have hLt2 : at1 < 2#usize := by
          have hNeVal : at1.val ≠ 2 := fun h => hEq2 (UScalar.eq_of_val_eq h)
          have : at_.val < 2 := hAt
          change at1.val < 2; omega
        exact ih at1 seen1 hLt2 (by omega)
  unfold Udp.next_sender
  rw [hCnt, Std.bind_ok]
  simp only [hTurn, ↓reduceIte, Std.bind_ok]
  exact hLoop 2 u.turn 0#usize hTurn rfl

/-- `Udp.sendable` returns `true` for a `SourceCheck.Held` IPv4 loopback
datagram with `m.len ≤ 1452` under `size4_max = 1480`, `size6_max = 1460`. -/
theorem borrow_udp_sendable_held (u : AppBorrowUdpState) (m : Meta) (portA : U16)
    (hS4 : u.size4_max = 1480#usize) (hS6 : u.size6_max = 1460#usize)
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want)
    (hFit : m.len.val ≤ 1452) :
    Udp.sendable borrowUdpMem u m = ok true := by
  unfold Udp.sendable
  rw [hEnt, hS4, hS6, hRem]
  simp only [Std.bind_ok, ↓reduceIte]
  exact borrow_fits_family_v4_1480 m.len hFit

private theorem stack_pull_idle_link {R MB : Usize} {s : Stack R MB}
    (hOwedUp : s.link.owed_up_len = 0#usize)
    (hLinkDue : s.link_due = core.num.U64.MAX)
    (hLastLe : s.last_now ≤ facade.MAX_INSTANT_MS) :
    ((s.link.owed_up_len > 0#usize) || (s.last_now ≥ s.link_due)) = false := by
  have hLt : ¬ s.last_now ≥ s.link_due := by
    rw [hLinkDue]
    change ¬ core.num.U64.MAX.val ≤ s.last_now.val
    unfold facade.MAX_INSTANT_MS at hLastLe
    have hM : s.last_now.val ≤ 9223372036854775 := hLastLe
    have hMax : core.num.U64.MAX.val = 18446744073709551615 := by decide
    omega
  simp [hOwedUp, hLt]

/-- `InterfaceOf.pull_phase` with row 0 queued (`SourceCheck.Held`) and row 1
empty returns `ok (false, iface1, { sSync with udp_quiet := false })` (`udp_tx_empty = false`). -/
theorem borrow_pull_phase_queued
    {R MB : Usize} {iface1 : iface.InterfaceOf R MB} {sSync : AppBorrowSockets}
    {rowA rowB : BorrowRow} {m : Meta} {portA : U16}
    (hOwedUp : iface1.stack.link.owed_up_len = 0#usize)
    (hLinkDue : iface1.stack.link_due = core.num.U64.MAX)
    (hLastLe : iface1.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hGenEq : iface1.stack.generation = iface1.stack.ip.host.six.changes)
    (hTcpRep : sSync.tcp.host.reports_owed = false)
    (hUdpCount : sSync.udp.count = 2#usize)
    (hRows : sSync.udp.udp.rows = mkSlice [rowA, rowB] (by simp))
    (hTurn : sSync.udp.udp.turn = 0#usize)
    (hSendErr : sSync.udp.udp.send_error = none)
    (hDefAt : sSync.udp.udp.deferred_at = core.num.U64.MAX)
    (hBoot : sSync.udp.udp.bootstrap = { mode := .Off, memory := () })
    (hS4 : sSync.udp.udp.size4_max = 1480#usize)
    (hS6 : sSync.udp.udp.size6_max = 1460#usize)
    (hTxPos : 0 < rowA.tx.len.val)
    (hFrontA : Queue.front bMetaRead bMetaWrite bPayRead bPayWrite rowA.tx = ok (some m))
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want)
    (hFit : m.len.val ≤ 1452) :
    iface.InterfaceOf.pull_phase borrowTcpSocketsMemory borrowUdpSockMem iface1 sSync =
      ok (false, iface1, { sSync with udp_quiet := false }) := by
  have hTcpPull : sockets.tcp.TcpSockets.pull_reports borrowTcpSocketsMemory sSync.tcp
      iface1.stack.last_now = ok (false, sSync.tcp) := by
    unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    simp [hTcpRep]
  have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count sSync.udp.udp.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row sSync.udp.udp.rows 0#usize =
      ok (some rowA) := by
    rw [hRows]; exact borrow_rows_get0 rowA rowB
  have hWaiting : sockets.udp.UdpSockets.waiting borrowUdpSockMem sSync.udp = ok true := by
    have hTx0 : sockets.udp.UdpSockets.tx_len borrowUdpSockMem sSync.udp 0#usize = ok rowA.tx.len := by
      unfold sockets.udp.UdpSockets.tx_len
      have hR0' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          sSync.udp.udp.rows 0#usize = ok (some rowA) := hR0
      simp only [hR0', Std.bind_ok]
    have hGt : rowA.tx.len > 0#usize := hTxPos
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
        borrowUdpMem sSync.udp.udp iface1.stack.last_now = ok (.Nothing, sSync.udp.udp) := by
    unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    have hFirst : Udp.first borrowUdpMem sSync.udp.udp 0#usize = ok (some m) := by
      unfold Udp.first; simp only [hR0, Std.bind_ok]; exact hFrontA
    have hUnspec : unspecified_source borrowUdpMem m sSync.udp.udp.bootstrap = ok false := by
      unfold unspecified_source; rw [hBoot]; simp [hEnt]
    rw [hSendErr]
    simp only [hDefAt, ↓reduceIte,
      borrow_udp_next_sender_zero sSync.udp.udp rowA rowB hRows hTurn hTxPos, Std.bind_ok,
      uncurry_apply_pair, hFirst, hUnspec, Bool.false_eq_true,
      borrow_udp_sendable_held sSync.udp.udp m portA hS4 hS6 hRem hEnt hFit]
  have hPullAll : sockets.udp.UdpSockets.pull_all borrowUdpSockMem sSync.udp iface1.stack.last_now =
      ok sSync.udp := by
    unfold sockets.udp.UdpSockets.pull_all sockets.udp.UdpSockets.rows
    have hCnt' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        sSync.udp.udp.rows = ok 2#usize := hCnt
    rw [hCnt', Std.bind_ok]
    simp only [show ¬ (2#usize : Usize) = 1#usize by decide, ↓reduceIte]
    unfold sockets.udp.UdpSockets.pull_heads
    rw [sockets.udp.UdpSockets.pull_heads_loop]
    unfold sockets.udp.pull_once
    have hP' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst sSync.udp.udp iface1.stack.last_now =
        ok (.Nothing, sSync.udp.udp) := hUdpPull
    simp only [hP', Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  have hSync6 : Stack.sync6 iface1.stack = ok (false, iface1.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6
    simp [hGenEq]
  have hPT : sockets.SocketSet.Insts.Fictionet_stackUpper.pull borrowTcpSocketsMemory borrowUdpSockMem
      sSync iface1.stack.last_now = ok { sSync with udp_quiet := false } := by
    change sockets.upper.SocketSet.pull_transports borrowTcpSocketsMemory borrowUdpSockMem
      sSync iface1.stack.last_now = _
    unfold sockets.upper.SocketSet.pull_transports
    have hIsNone : core.option.Option.is_none sSync.udp.udp.send_error = true := by simp [hSendErr]
    simp only [hTcpPull, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      hIsNone, hWaiting, hPullAll]
    simp
  have hMaint : Stack.poll_maintenance_now
      (sockets.SocketSet.Insts.Fictionet_stackUpper borrowTcpSocketsMemory borrowUdpSockMem)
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
    {R MB : Usize} {ifaceN : iface.InterfaceOf R MB} {ss : AppBorrowSockets}
    {rowA rowB : BorrowRow}
    (hOwedUp : ifaceN.stack.link.owed_up_len = 0#usize)
    (hLinkDue : ifaceN.stack.link_due = core.num.U64.MAX)
    (hLastLe : ifaceN.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hGenEq : ifaceN.stack.generation = ifaceN.stack.ip.host.six.changes)
    (hTcpRep : ss.tcp.host.reports_owed = false)
    (hRows : ss.udp.udp.rows = mkSlice [rowA, rowB] (by simp))
    (hSendErr : ss.udp.udp.send_error = none)
    (hEmptyA : rowA.tx.len = 0#usize) (hEmptyB : rowB.tx.len = 0#usize) :
    iface.InterfaceOf.pull_phase borrowTcpSocketsMemory borrowUdpSockMem ifaceN ss =
      ok (true, ifaceN, { ss with udp_quiet := true }) := by
  have hTcpPull : sockets.tcp.TcpSockets.pull_reports borrowTcpSocketsMemory ss.tcp
      ifaceN.stack.last_now = ok (false, ss.tcp) := by
    unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    simp [hTcpRep]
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
  have hSync6 : Stack.sync6 ifaceN.stack = ok (false, ifaceN.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6; simp [hGenEq]
  have hPT : sockets.SocketSet.Insts.Fictionet_stackUpper.pull borrowTcpSocketsMemory borrowUdpSockMem
      ss ifaceN.stack.last_now = ok { ss with udp_quiet := true } := by
    change sockets.upper.SocketSet.pull_transports borrowTcpSocketsMemory borrowUdpSockMem
      ss ifaceN.stack.last_now = _
    unfold sockets.upper.SocketSet.pull_transports
    have hIsNone : core.option.Option.is_none ss.udp.udp.send_error = true := by simp [hSendErr]
    simp only [hTcpPull, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      hIsNone, hNotWaiting]
    simp
  have hMaint : Stack.poll_maintenance_now
      (sockets.SocketSet.Insts.Fictionet_stackUpper borrowTcpSocketsMemory borrowUdpSockMem)
      ifaceN.stack ss = ok (false, ifaceN.stack, { ss with udp_quiet := true }) := by
    unfold Stack.poll_maintenance_now Stack.pull
    rw [stack_pull_idle_link hOwedUp hLinkDue hLastLe]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hPT, hSync6]
  unfold iface.InterfaceOf.pull_phase
  rw [hMaint, Std.bind_ok]
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

#print axioms borrow_udp_next_sender_zero
#print axioms borrow_udp_next_sender_none
#print axioms borrow_udp_sendable_held
#print axioms borrow_pull_phase_queued
#print axioms borrow_pull_phase_empty

end StackGlue.Poll
