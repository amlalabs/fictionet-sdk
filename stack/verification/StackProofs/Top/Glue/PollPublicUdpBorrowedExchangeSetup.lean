import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpCheckedBindFixed
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeRecv
import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Effect.Stack.SocketSetNew

/-! # Borrowed-storage UDP standard-arena pair setup and omitted-poll check

Constructs the 2-row borrowed-slice `SocketSet` (`borrowTcpSocketsMemory`,
`borrowUdpSocketsMemory .Off`) at the standard 1500-byte MTU arenas
(`R = 7172#usize, MB = 6000#usize`), executes actual `add_udp` x 2,
`UdpSockets.bind` x 2, and `UdpSockets.send_slice` with any nonempty payload
(`0 < data.length ≤ 1452`), and proves `WouldBlock` on both handles when
`InterfaceOf.poll` is omitted. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section BorrowedStandardPairSetup

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev BorrowUdpSocks := sockets.udp.UdpSockets Unit (Slice sockets.UdpEntry)
  (Slice Meta) (Slice U8) (Slice BorrowRow) UdpAddresses
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem concreteUdpArenas_rows_len : concreteUdpArenas.rows.len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, concreteUdpArenas, mkSlice_val]

private theorem concreteUdpEntries_length : concreteUdpEntries.length = 2 := by
  simp [Slice.length, concreteUdpEntries, mkSlice_val]

private theorem concreteUdpEntries_len : concreteUdpEntries.len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simpa [Slice.len, Slice.length] using concreteUdpEntries_length

/-- Exact field readbacks of the standard-arena (`R = 7172#usize, MB = 6000#usize`,
MTU 1500) borrowed-slice `SocketSet` produced by `Tcp.new`, `Tcp.set_device_mtu`,
`Udp.new`, and `SocketSet.new`. -/
structure StandardBorrowedSocketStart (tcpHost : AppBorrowTcpHost)
    (udpState : AppBorrowUdpState) (ss : AppBorrowSockets) : Prop where
  tcpNew : ∃ tcp₀,
    fictionet_layer_tcp.Tcp.new borrowTcpMemory concreteTcpCfg concreteTcpArenas concreteKey = ok (some tcp₀) ∧
    fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₀ 1500#u32 = ok tcpHost
  udpNew : fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) concreteUdpCfg concreteUdpHost concreteUdpArenas =
    ok (some udpState)
  sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) 7#u32
    (tcpHost, Slice.new _) (udpState, concreteUdpEntries) concreteCapacities = ok (.Ok ss)
  configGen : ss.config_gen = 0#u64
  arrivedChanged : ss.arrived_changed = false
  udpQuiet : ss.udp_quiet = false
  tcpSet : ss.tcp.set = 7#u32
  tcpCount : ss.tcp.count = 0#usize
  tcpRows : ss.tcp.host.rows = Slice.new _
  tcpMtu : ss.tcp.host.device_mtu = 1500#u32
  tcpOwedLen : ss.tcp.host.owed_len = 0#usize
  tcpPrepared : ss.tcp.host.prepared = .Nothing
  tcpTooBig : ss.tcp.host.too_big = none
  tcpReportsOwed : ss.tcp.host.reports_owed = false
  tcpAdviceOwed : ss.tcp.host.advice_owed = false
  tcpDeferredMask : ss.tcp.host.deferred_mask = 0#u8
  tcpDueAt : ss.tcp.due_at = core.num.U64.MAX
  tcpPending : ss.tcp.pending = false
  tcpInput : ss.tcp.input = false
  tcpTouched : ss.tcp.touched = false
  tcpCalled : ss.tcp.called = false
  tcpReported : ss.tcp.reported = false
  udpSet : ss.udp.set = 7#u32
  udpCount : ss.udp.count = 0#usize
  udpEntries : ss.udp.entries = concreteUdpEntries
  udpRows : ss.udp.udp.rows = concreteUdpArenas.rows
  udpTurn : ss.udp.udp.turn = 0#usize
  udpChosen : ss.udp.udp.chosen = core.num.Usize.MAX
  udpSendErr : ss.udp.udp.send_error = none
  udpTooBig : ss.udp.udp.too_big = none
  udpBootstrap : ss.udp.udp.bootstrap = { mode := .Off, memory := () }
  udpDeferredAt : ss.udp.udp.deferred_at = core.num.U64.MAX
  udpSource4 : ss.udp.udp.source4 = 167772161#u32
  udpSource6 : ss.udp.udp.source6 = 0#u128
  udpPay4Max : ss.udp.payload4_max = core.num.Usize.MAX
  udpPay6Max : ss.udp.payload6_max = core.num.Usize.MAX

/-- Constructive witness of `StandardBorrowedSocketStart` at the standard
1500-byte MTU arenas (`R = 7172#usize, MB = 6000#usize`). -/
theorem standard_borrowed_socket_start :
    ∃ tcpHost udpState ss, StandardBorrowedSocketStart tcpHost udpState ss := by
  obtain ⟨_, _, tcp₀, tcpHost, udpState, ss, hTcp0, hTcpMtu, hUdp, hSock, _⟩ :=
    concrete_standard_arenas_and_socketSet_new_witness
  have hTcp0Fields : tcp₀.rows = Slice.new _ ∧ tcp₀.owed_len = 0#usize ∧
      tcp₀.prepared = .Nothing ∧ tcp₀.too_big = none ∧ tcp₀.reports_owed = false ∧
      tcp₀.advice_owed = false ∧ tcp₀.deferred_mask = 0#u8 := by
    unfold fictionet_layer_tcp.Tcp.new at hTcp0
    obtain ⟨_, _, hTcp0⟩ := Library.bind_ok_inv hTcp0
    split at hTcp0
    · cases Library.ok_inj hTcp0
    · obtain ⟨_, _, hTcp0⟩ := Library.bind_ok_inv hTcp0
      obtain ⟨_, _, hTcp0⟩ := Library.bind_ok_inv hTcp0
      split at hTcp0
      · cases Library.ok_inj hTcp0
      · obtain ⟨_, _, hTcp0⟩ := Library.bind_ok_inv hTcp0
        dsimp only at hTcp0
        split at hTcp0
        · cases Library.ok_inj hTcp0
        · obtain ⟨b, _, hTcp0⟩ := Library.bind_ok_inv hTcp0
          split at hTcp0
          · obtain ⟨tR, hReset, hTcp0⟩ := Library.bind_ok_inv hTcp0
            obtain rfl := Option.some.inj (Library.ok_inj hTcp0)
            have hResetEq : tR = Slice.new _ := by
              unfold fictionet_layer_tcp.memory.reset_rows at hReset
              simp only [concreteTcpArenas, borrowTcpMemory, layer.Places.Blanket, layer.Rows.Blanket,
                layer.Rows.Blanket.count, core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
                Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
                Std.bind_ok] at hReset
              have hL0 : (Slice.new (fictionet_layer_tcp.conn.Conn (Slice U8)
                (Slice fictionet_layer_tcp.assemble.Run))).len = 0#usize := by
                apply UScalar.eq_of_val_eq; rfl
              rw [hL0] at hReset
              unfold fictionet_layer_tcp.memory.reset_rows_loop at hReset
              simp only [lt_irrefl, ↓reduceIte] at hReset
              exact (Library.ok_inj hReset).symm
            exact ⟨hResetEq, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases Library.ok_inj hTcp0
  have hTcpHostEq : tcpHost = { tcp₀ with device_mtu := 1500#u32 } := by
    unfold fictionet_layer_tcp.Tcp.set_device_mtu at hTcpMtu
    exact (Library.ok_inj hTcpMtu).symm
  have hUdpFields : udpState.rows = concreteUdpArenas.rows ∧ udpState.turn = 0#usize ∧
      udpState.chosen = core.num.Usize.MAX ∧ udpState.send_error = none ∧
      udpState.too_big = none ∧ udpState.bootstrap = { mode := .Off, memory := () } ∧
      udpState.deferred_at = core.num.U64.MAX ∧
      udpState.source4 = 167772161#u32 ∧ udpState.source6 = 0#u128 := by
    unfold fictionet_layer_udp.Udp.new at hUdp
    split at hUdp
    · cases Library.ok_inj hUdp
    · obtain ⟨_, _, hUdp⟩ := Library.bind_ok_inv hUdp
      split at hUdp
      · cases Library.ok_inj hUdp
      · obtain ⟨_, _, hUdp⟩ := Library.bind_ok_inv hUdp
        split at hUdp
        · cases Library.ok_inj hUdp
        · obtain ⟨_, _, hUdp⟩ := Library.bind_ok_inv hUdp
          obtain ⟨_, _, hUdp⟩ := Library.bind_ok_inv hUdp
          split at hUdp
          · cases Library.ok_inj hUdp
          · obtain ⟨_, _, hUdp⟩ := Library.bind_ok_inv hUdp
            obtain ⟨cnt, hCnt, hUdp⟩ := Library.bind_ok_inv hUdp
            split at hUdp
            · cases Library.ok_inj hUdp
            · obtain ⟨_, _, hUdp⟩ := Library.bind_ok_inv hUdp
              split at hUdp
              · obtain ⟨rOut, hLoop, hUdp⟩ := Library.bind_ok_inv hUdp
                obtain ⟨s4, hS4, hUdp⟩ := Library.bind_ok_inv hUdp
                obtain ⟨bm, hBm, hUdp⟩ := Library.bind_ok_inv hUdp
                obtain rfl := Option.some.inj (Library.ok_inj hUdp)
                have hBmEq : bm = { mode := .Off, memory := () } := by
                  unfold fictionet_layer_udp.BootstrapMode.configured borrowUdpMemory at hBm
                  simp only [Std.bind_ok] at hBm
                  exact (Library.ok_inj hBm).symm
                have hCnt2 : cnt = 2#usize := by
                  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
                    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
                    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
                    concreteUdpArenas_rows_len, Std.bind_ok] at hCnt
                  exact (Library.ok_inj hCnt).symm
                have hROutEq : rOut = concreteUdpArenas.rows := by
                  subst hCnt2
                  -- `Udp.new_loop` preserves `concreteUdpArenas.rows` identically.
                  have hCloseId : Socket.close bMetaRead bMetaWrite bPayRead bPayWrite
                      concreteEmptySocket = ok concreteEmptySocket := by
                    unfold Socket.close Queue.clear; simp [concreteEmptySocket, concreteEmptyQueue]
                  have hClrTx : Queue.clear bMetaRead bMetaWrite bPayRead bPayWrite
                      concreteEmptySocket.tx = ok concreteEmptyQueue := rfl
                  have hRec :
                      ({ concreteEmptySocket with
                          deferred := false, wait_v6 := .None, tx := concreteEmptyQueue } : BorrowRow) =
                        concreteEmptySocket := rfl
                  have hMut (i : Usize) (hi : i = 0#usize ∨ i = 1#usize) :
                      borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
                        concreteUdpArenas.rows i =
                      ok (some concreteEmptySocket, fun o => concreteUdpArenas.rows.set_opt i o) ∧
                      concreteUdpArenas.rows.set_opt i (some concreteEmptySocket) = concreteUdpArenas.rows := by
                    rcases hi with rfl | rfl <;>
                    · refine ⟨?_, ?_⟩
                      · simp only [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
                          core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
                          Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
                          core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair,
                          slice_getElem?_eq_val, concreteUdpArenas, mkSlice_val]
                        rfl
                      · apply Slice.ext
                        simp [concreteUdpArenas, Slice.set_opt_val_eq, list_set_opt_some, mkSlice_val]
                  have h2 : Udp.new_loop borrowUdpMem 2#usize concreteUdpArenas.rows 2#usize =
                      ok concreteUdpArenas.rows := by unfold Udp.new_loop; simp
                  have h1 : Udp.new_loop borrowUdpMem 2#usize concreteUdpArenas.rows 1#usize =
                      ok concreteUdpArenas.rows := by
                    unfold Udp.new_loop
                    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
                      (hMut 1#usize (Or.inr rfl)).1, (hMut 1#usize (Or.inr rfl)).2,
                      Std.bind_ok, uncurry_apply_pair, hCloseId, hClrTx, hRec,
                      StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, h2]
                  have h0 : Udp.new_loop borrowUdpMem 2#usize concreteUdpArenas.rows 0#usize =
                      ok concreteUdpArenas.rows := by
                    unfold Udp.new_loop
                    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
                      (hMut 0#usize (Or.inl rfl)).1, (hMut 0#usize (Or.inl rfl)).2,
                      Std.bind_ok, uncurry_apply_pair, hCloseId, hClrTx, hRec,
                      StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, h1]
                  exact Library.ok_inj (hLoop.symm.trans h0)
                have hSrc4Eq : s4 = 167772161#u32 := by
                  have hZ : source4_of borrowUdpMem.AddressListInst concreteUdpHost.source4
                      concreteUdpArenas.addresses = ok 167772161#u32 := by
                    unfold source4_of concreteUdpHost; simp
                  exact Library.ok_inj (hS4.symm.trans hZ)
                exact ⟨hROutEq, rfl, rfl, rfl, rfl, hBmEq, rfl, hSrc4Eq, rfl⟩
              · cases Library.ok_inj hUdp
  have hSockFields := socket_set_new_fields hSock
  have hSockExtra : ss.tcp.set = 7#u32 ∧ ss.udp.set = 7#u32 ∧ ss.udp.entries = concreteUdpEntries := by
    obtain ⟨_, _, tcp2, udp2, _, _, _, _, made, madeU, hTcpMatch, hUdpMatch, _, _, _, _, _, _, _, rfl⟩ :=
      StackEffect.socketSet_new_ok_iff.mp hSock
    obtain rfl := Library.ok_inj made
    obtain rfl := Library.ok_inj madeU
    have hTcpSet : tcp2.set = 7#u32 := by
      unfold sockets.tcp.TcpSockets.entries_match at hTcpMatch
      obtain ⟨_, _, hTcpMatch⟩ := Library.bind_ok_inv hTcpMatch
      obtain ⟨⟨es, _⟩, _, hTcpMatch⟩ := Library.bind_ok_inv hTcpMatch
      change (if (es.len != _) = true then _ else _) = ok (true, tcp2) at hTcpMatch
      split at hTcpMatch
      · cases (Prod.mk.inj (Library.ok_inj hTcpMatch)).1
      · obtain ⟨_, _, hTcpMatch⟩ := Library.bind_ok_inv hTcpMatch
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTcpMatch)
        rfl
    have hUdpExtra : udp2.set = 7#u32 ∧ udp2.entries = concreteUdpEntries := by
      unfold sockets.udp.UdpSockets.entries_match sockets.udp.UdpSockets.rows at hUdpMatch
      rw [hUdpFields.1] at hUdpMatch
      simp only [borrowUdpSocketsMemory, borrowUdpMemory, layer.Rows.Blanket,
        layer.Rows.Blanket.count, core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
        Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
        concreteUdpArenas_rows_len, concreteUdpEntries_len, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at hUdpMatch
      have h2 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 2#usize =
          ok concreteUdpEntries := by unfold sockets.udp.UdpSockets.entries_match_loop; simp
      have hUpd1 : Slice.update concreteUdpEntries 1#usize sockets.UdpEntry.EMPTY =
          ok concreteUdpEntries := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
          (Slice.update_spec concreteUdpEntries 1#usize sockets.UdpEntry.EMPTY
            (by rw [concreteUdpEntries_length]; decide))
        rw [hx, hxv]; congr 1
      have hUpd0 : Slice.update concreteUdpEntries 0#usize sockets.UdpEntry.EMPTY =
          ok concreteUdpEntries := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
          (Slice.update_spec concreteUdpEntries 0#usize sockets.UdpEntry.EMPTY
            (by rw [concreteUdpEntries_length]; decide))
        rw [hx, hxv]; congr 1
      have h1 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 1#usize =
          ok concreteUdpEntries := by
        unfold sockets.udp.UdpSockets.entries_match_loop
        simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
          hUpd1, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok, h2]
      have h0 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 0#usize =
          ok concreteUdpEntries := by
        unfold sockets.udp.UdpSockets.entries_match_loop
        simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
          hUpd0, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, h1]
      rw [h0, Std.bind_ok] at hUdpMatch
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hUdpMatch)
      exact ⟨rfl, rfl⟩
    exact ⟨hTcpSet, hUdpExtra.1, hUdpExtra.2⟩
  refine ⟨tcpHost, udpState, ss, ⟨tcp₀, hTcp0, hTcpMtu⟩, hUdp, hSock,
    hSockFields.configGen, hSockFields.arrivedChanged, hSockFields.udpQuiet,
    hSockExtra.1, hSockFields.tcpCount,
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.1,
    by rw [hSockFields.tcpHostEq, hTcpHostEq],
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.2.1,
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.2.2.1,
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.2.2.2.1,
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.2.2.2.2.1,
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.2.2.2.2.2.1,
    by rw [hSockFields.tcpHostEq, hTcpHostEq]; exact hTcp0Fields.2.2.2.2.2.2,
    hSockFields.tcpDueAt, hSockFields.tcpPending, hSockFields.tcpInput, hSockFields.tcpTouched,
    hSockFields.tcpCalled, hSockFields.tcpReported,
    hSockExtra.2.1, hSockFields.udpCount, hSockExtra.2.2,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.2.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.2.2.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.2.2.2.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.2.2.2.2.2.1,
    by rw [hSockFields.udpLayerEq]; exact hUdpFields.2.2.2.2.2.2.2.2,
    hSockFields.udpPayload4Max, hSockFields.udpPayload6Max⟩

theorem borrow_rows_count2 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      (mkSlice [rowA, rowB] (by simp)) = ok 2#usize := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, mkSlice_val]))

theorem borrow_rows_get0 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      (mkSlice [rowA, rowB] (by simp)) 0#usize = ok (some rowA) := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val,
    mkSlice_val, concrete_usize0_val, List.getElem?_cons_zero, Std.bind_ok]

theorem borrow_rows_get1 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      (mkSlice [rowA, rowB] (by simp)) 1#usize = ok (some rowB) := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val,
    mkSlice_val, concrete_usize1_val, List.getElem?_cons_succ, List.getElem?_cons_zero, Std.bind_ok]

private theorem borrowed_udp_reclaim_inactive (s : AppBorrowSockets) (slot : Usize)
    {entry : sockets.UdpEntry} (read : s.udp.entries[slot]? = some entry)
    (inactive : entry.state ≠ .Leaving) :
    sockets.udp.UdpSockets.free_if_settled borrowUdpSockMem s.udp slot = ok s.udp := by
  have leaves : sockets.udp.UdpSockets.leaving borrowUdpSockMem s.udp slot = ok false := by
    unfold sockets.udp.UdpSockets.leaving
    change (do
      let entries ← ok s.udp.entries
      let found ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry) entries slot
      match found with
      | none => ok false
      | some e => match e.state with
        | .Free => ok false
        | .Named => ok false
        | .Leaving => ok true) = ok false
    rw [Std.bind_ok]
    change (do
      let found ← ok s.udp.entries[slot]?
      match found with
      | none => ok false
      | some e => match e.state with
        | .Free => ok false
        | .Named => ok false
        | .Leaving => ok true) = ok false
    rw [read, Std.bind_ok]
    change (match entry.state with
      | .Free | .Named => ok false
      | .Leaving => ok true) = ok false
    cases state : entry.state with
    | Free | Named => rfl
    | Leaving => exact (inactive state).elim
  unfold sockets.udp.UdpSockets.free_if_settled
  simp only [leaves, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Two empty borrowed entries produce the actual slot-zero and slot-one handles. -/
theorem borrowed_udp_add_empty_pair (ss : AppBorrowSockets) (tag : U64)
    (entries : ss.udp.entries = concreteUdpEntries)
    (count : ss.udp.count = 0#usize)
    (physical : sockets.udp.UdpSockets.rows borrowUdpSockMem ss.udp = ok 2#usize)
    (tagRead : sockets.tag_of ss.udp.set 1#u32 = ok tag) :
    let entry : sockets.UdpEntry :=
      { sockets.UdpEntry.EMPTY with tag, generation := 1#u32, state := .Named }
    let one : AppBorrowSockets := { ss with udp := { ss.udp with
      entries := mkSlice [entry, sockets.UdpEntry.EMPTY] (by simp), count := 1#usize } }
    let two : AppBorrowSockets := { ss with udp := { ss.udp with
      entries := mkSlice [entry, entry] (by simp), count := 2#usize } }
    sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss =
      ok (.Ok { tag, row := 0#u32 }, one) ∧
    sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem one =
      ok (.Ok { tag, row := 1#u32 }, two) := by
  dsimp only
  let e : sockets.UdpEntry :=
    { sockets.UdpEntry.EMPTY with tag, generation := 1#u32, state := .Named }
  let es1 : Slice sockets.UdpEntry := mkSlice [e, sockets.UdpEntry.EMPTY] (by simp)
  let es2 : Slice sockets.UdpEntry := mkSlice [e, e] (by simp)
  let one : AppBorrowSockets := { ss with udp := { ss.udp with entries := es1, count := 1#usize } }
  let two : AppBorrowSockets := { ss with udp := { ss.udp with entries := es2, count := 2#usize } }
  change sockets.SocketSet.add_udp _ _ ss = ok (.Ok ⟨tag, 0#u32⟩, one) ∧
    sockets.SocketSet.add_udp _ _ one = ok (.Ok ⟨tag, 1#u32⟩, two)
  have row0 := concrete_row_u32_zero
  have row1 : sockets.row_u32 1#usize = ok (some 1#u32) := by
    unfold sockets.row_u32; simp only [lift, Std.bind_ok]
    have maxVal : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; rfl
    have fits : ¬ ((1#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
      change ¬ (1#usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val
      rw [maxVal]
      decide
    simp only [fits, ↓reduceIte, concrete_cast_usize_1_u32]
  have generation : (0#u32 : U32) + 1#u32 = ok 1#u32 := by
    obtain ⟨x, hx, val⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rwa [show x = 1#u32 from UScalar.eq_of_val_eq val] at hx
  have count1 := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
  have count2 := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
  have get0 : ss.udp.entries[0#usize]? = some sockets.UdpEntry.EMPTY := by
    change ss.udp.entries.val[0]? = _
    simp [entries, concreteUdpEntries, mkSlice_val]
  have getOne0 : one.udp.entries[0#usize]? = some e := by
    change es1.val[0]? = _
    simp [es1, mkSlice_val]
  have getOne1 : one.udp.entries[1#usize]? = some sockets.UdpEntry.EMPTY := by
    change es1.val[1]? = _
    simp [es1, mkSlice_val]
  have emptyInactive : sockets.UdpEntry.EMPTY.state ≠ .Leaving := by simp [sockets.UdpEntry.EMPTY]
  have free0 := borrowed_udp_reclaim_inactive ss 0#usize get0 emptyInactive
  have keep0 := borrowed_udp_reclaim_inactive one 0#usize getOne0 (by intro wrong; cases wrong)
  have free1 := borrowed_udp_reclaim_inactive one 1#usize getOne1 emptyInactive
  have write0 : ss.udp.entries.set_opt 0#usize (some e) = es1 := by
    rw [entries]
    exact mkSlice2_set_opt_0 sockets.UdpEntry.EMPTY sockets.UdpEntry.EMPTY e
  have same0 : es1.set_opt 0#usize (some e) = es1 := mkSlice2_set_opt_0 e sockets.UdpEntry.EMPTY e
  have write1 : es1.set_opt 1#usize (some e) = es2 := mkSlice2_set_opt_1 e sockets.UdpEntry.EMPTY e
  have physicalOne : sockets.udp.UdpSockets.rows borrowUdpSockMem one.udp = ok 2#usize := physical
  constructor
  · unfold sockets.SocketSet.add_udp sockets.udp.UdpSockets.add
    rw [physical, Std.bind_ok, sockets.udp.UdpSockets.add_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, free0, Std.bind_ok]
    simp only [borrowUdpSockMem, borrowUdpSocketsMemory,
      core.convert.AsMutMut.as_mut, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get_mut, get0, Std.bind_ok, uncurry_apply_pair, sockets.UdpEntry.EMPTY,
      show (0#u32 : U32) < core.num.U32.MAX by decide, ↓reduceIte, generation,
      tagRead, count, count1, row0]
    simp only [e, sockets.UdpEntry.EMPTY] at write0
    rw [write0]
  · unfold sockets.SocketSet.add_udp sockets.udp.UdpSockets.add
    rw [physicalOne, Std.bind_ok, sockets.udp.UdpSockets.add_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, keep0, Std.bind_ok]
    simp only [borrowUdpSockMem, borrowUdpSocketsMemory, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice.as_mut, core.slice.Slice.get_mut, getOne0, Std.bind_ok,
      uncurry_apply_pair, show e.state = .Named from rfl, Bool.false_eq_true, ↓reduceIte,
      count1]
    rw [show one.udp.entries.set_opt 0#usize (some e) = one.udp.entries from same0]
    rw [sockets.udp.UdpSockets.add_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
    have free1Fields : sockets.udp.UdpSockets.free_if_settled borrowUdpSockMem
        ⟨one.udp.set, one.udp.udp, one.udp.entries, one.udp.count, one.udp.queue_entries,
          one.udp.queue_bytes, one.udp.payload4_max, one.udp.payload6_max⟩ 1#usize = ok one.udp := free1
    simp only [borrowUdpSockMem, borrowUdpSocketsMemory] at free1Fields
    rw [free1Fields, Std.bind_ok]
    simp only [core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice.as_mut, core.slice.Slice.get_mut, getOne1, Std.bind_ok,
      uncurry_apply_pair, sockets.UdpEntry.EMPTY, show (0#u32 : U32) < core.num.U32.MAX by decide,
      ↓reduceIte, generation, show sockets.tag_of one.udp.set 1#u32 = ok tag from tagRead,
      show one.udp.count + 1#usize = ok 2#usize from count2, row1]
    have writeOne : one.udp.entries.set_opt 1#usize (some e) = es2 := write1
    simp only [e, sockets.UdpEntry.EMPTY] at writeOne
    rw [writeOne]

end BorrowedStandardPairSetup

#print axioms standard_borrowed_socket_start
end StackGlue.Poll
