import StackProofs.Top.Glue.PollPublicUdpLifecycleHandles
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import StackProofs.Top.Glue.PollUdpRetainedReachabilityAudit
import FictionetLayerUdp.Groups.Udp_bind_loop0

/-! # Layer-call equivalence for `close`, `remove_udp`, `recv`, `recv_slice`, and `send_slice` source audit

Proves:
1. Exact `Udp.call .Close` equivalence for `UdpSockets.close` and
   `SocketSet.remove_udp` on empty-reset rows, paired with the explicit
   non-empty send-queue clearing divergence.
2. Exact `Udp.call .Receive` equivalence for `UdpSockets.recv` and
   `UdpSockets.recv_slice`.
3. Exact source-selection and `SourceCheck` audit on `UdpSockets.send_slice`
   covering implicit unbound sends, bound-address sends, acquiring IPv4
   bootstrap sends, and explicit-source sends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section CloseRemoveRecvAndSendAudit

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Predicate capturing a row whose TX queue is already at its reset empty
origin (`start = 0, len = 0, tail = 0`) and has no pending IPv6 wait. -/
def UdpRowTxEmptyReset (sock : Socket U P) : Prop :=
  sock.tx.start = 0#usize ∧ sock.tx.len = 0#usize ∧ sock.tx.tail = 0#usize ∧
  sock.wait_v6 = WaitV6.None

/-- When row `slot` satisfies `UdpRowTxEmptyReset`, `UdpSockets.close` yields
the exact same `Udp` layer state as `Udp.call (.Close slot)`. -/
theorem udpSockets_close_eq_udp_call_of_empty_reset
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize}
    (now : U64) (out : Slice U8)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hEmpty : ∀ row, (udpRowsOf udp).row us.udp.rows slot = ok (some row) → UdpRowTxEmptyReset row)
    (hClose : sockets.udp_calls.UdpSockets.close udp us h = ok (.Ok (), us')) :
    Udp.call (udpMemOf udp) us.udp now (.Close slot) out =
      ok (some (.Closed slot), us'.udp, out) := by
  unfold sockets.udp_calls.UdpSockets.close at hClose
  rw [hRowOf, Std.bind_ok] at hClose
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hClose
  obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
  rw [hRowMut, Std.bind_ok] at hClose
  obtain ⟨tRows, hTRows, hClose⟩ := Library.bind_ok_inv hClose
  obtain ⟨⟨_, _⟩, _, hClose⟩ := Library.bind_ok_inv hClose
  obtain ⟨⟨o1, _⟩, _, hClose⟩ := Library.bind_ok_inv hClose
  have hUdpEq : us'.udp = { us.udp with rows := tRows } := by
    cases o1 <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hClose); rfl)
  rw [hUdpEq]
  unfold Udp.call
  simp only [hRowMut, Std.bind_ok, uncurry_apply_pair]
  cases oRow with
  | none =>
    obtain rfl := Library.ok_inj hTRows; rfl
  | some row =>
    obtain ⟨hSt, hLn, hTl, hW⟩ := hEmpty row hRead
    obtain ⟨row1, hSockClose, hTail⟩ := Library.bind_ok_inv hTRows
    obtain ⟨q, hClr, hRet⟩ := Library.bind_ok_inv hTail
    obtain rfl := Library.ok_inj hRet
    unfold Queue.clear at hClr
    obtain rfl := Library.ok_inj hClr
    have hCloseKeep : row1.tx = row.tx ∧ row1.wait_v6 = row.wait_v6 := by
      unfold Socket.close at hSockClose
      obtain ⟨_, _, hSockClose⟩ := Library.bind_ok_inv hSockClose
      obtain rfl := Library.ok_inj hSockClose
      exact ⟨rfl, rfl⟩
    have hSameRow :
        ({ row1 with
            wait_v6 := WaitV6.None
            tx := { row1.tx with start := 0#usize, len := 0#usize, tail := 0#usize } } : Socket U P) = row1 := by
      cases row1 with
      | mk port defd wv addr c4 c6 rem boot rx tx =>
        cases tx with
        | mk meta_ pay st ln tl =>
          obtain ⟨hTxEq, hWvEq⟩ := hCloseKeep
          have hSt1 : st = 0#usize := (congrArg Queue.start hTxEq).trans hSt
          have hLn1 : ln = 0#usize := (congrArg Queue.len hTxEq).trans hLn
          have hTl1 : tl = 0#usize := (congrArg Queue.tail hTxEq).trans hTl
          have hW1 : wv = WaitV6.None := hWvEq.trans hW
          subst hSt1 hLn1 hTl1 hW1
          rfl
    simp only [hSockClose, Std.bind_ok]
    rw [hSameRow]

/-- When row `slot` satisfies `UdpRowTxEmptyReset` and `row.deferred = false`,
`SocketSet.remove_udp` yields the exact same `Udp` layer state as
`Udp.call (.Close slot)`. -/
theorem socketSet_remove_udp_eq_udp_call_of_empty_reset
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {ss ss' : Socks} {h : sockets.UdpHandle} {slot : Usize}
    (now : U64) (out : Slice U8)
    (hRowOf : sockets.udp.UdpSockets.row_of udp ss.udp h = ok (.Ok slot))
    (hEmpty : ∀ row, (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some row) →
      UdpRowTxEmptyReset row ∧ row.deferred = false)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss h = ok (.Ok (), ss')) :
    Udp.call (udpMemOf udp) ss.udp.udp now (.Close slot) out =
      ok (some (.Closed slot), ss'.udp.udp, out) := by
  unfold sockets.SocketSet.remove_udp at hRem
  rw [hRowOf, Std.bind_ok] at hRem
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
  obtain ⟨us', hUsRem, hTail⟩ := Library.bind_ok_inv hRem
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
  unfold sockets.udp.UdpSockets.remove at hUsRem
  obtain ⟨usMid, hClear, hUsRem⟩ := Library.bind_ok_inv hUsRem
  unfold sockets.udp.UdpSockets.clear_row at hClear
  obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 ss.udp.udp.rows slot
  rw [hRowMut, Std.bind_ok] at hClear
  obtain ⟨tRows, hTRows, hClear⟩ := Library.bind_ok_inv hClear
  obtain ⟨⟨_, _⟩, _, hClear⟩ := Library.bind_ok_inv hClear
  obtain ⟨⟨o1, _⟩, _, hClear⟩ := Library.bind_ok_inv hClear
  have hMidUdp : usMid.udp = { ss.udp.udp with rows := tRows } := by
    cases o1 <;> (obtain rfl := Library.ok_inj hClear; rfl)
  have hUdpEq : us'.udp = { ss.udp.udp with rows := tRows } := by
    obtain ⟨⟨_, _⟩, _, hUsRem⟩ := Library.bind_ok_inv hUsRem
    obtain ⟨⟨_, _⟩, _, hUsRem⟩ := Library.bind_ok_inv hUsRem
    obtain ⟨_, _, hUsRem⟩ := Library.bind_ok_inv hUsRem
    obtain ⟨_, _, hUsRem⟩ := Library.bind_ok_inv hUsRem
    obtain rfl := Library.ok_inj hUsRem
    exact hMidUdp
  change Udp.call (udpMemOf udp) ss.udp.udp now (.Close slot) out = ok (some (.Closed slot), us'.udp, out)
  rw [hUdpEq]
  unfold Udp.call
  simp only [hRowMut, Std.bind_ok, uncurry_apply_pair]
  cases oRow with
  | none => obtain rfl := Library.ok_inj hTRows; rfl
  | some row =>
    obtain ⟨⟨hSt, hLn, hTl, hW⟩, hDef⟩ := hEmpty row hRead
    obtain ⟨row1, hSockClose, hTail2⟩ := Library.bind_ok_inv hTRows
    obtain ⟨q, hClr, hRet⟩ := Library.bind_ok_inv hTail2
    obtain rfl := Library.ok_inj hRet
    unfold Queue.clear at hClr
    obtain rfl := Library.ok_inj hClr
    have hCloseKeep : row1.tx = row.tx ∧ row1.wait_v6 = row.wait_v6 ∧ row1.deferred = row.deferred := by
      unfold Socket.close at hSockClose
      obtain ⟨_, _, hSockClose⟩ := Library.bind_ok_inv hSockClose
      obtain rfl := Library.ok_inj hSockClose
      exact ⟨rfl, rfl, rfl⟩
    have hSameRow :
        ({ row1 with
            deferred := false
            wait_v6 := WaitV6.None
            tx := { row1.tx with start := 0#usize, len := 0#usize, tail := 0#usize } } : Socket U P) = row1 := by
      cases row1 with
      | mk port defd wv addr c4 c6 rem boot rx tx =>
        cases tx with
        | mk meta_ pay st ln tl =>
          obtain ⟨hTxEq, hWvEq, hDefEq⟩ := hCloseKeep
          have hSt1 : st = 0#usize := (congrArg Queue.start hTxEq).trans hSt
          have hLn1 : ln = 0#usize := (congrArg Queue.len hTxEq).trans hLn
          have hTl1 : tl = 0#usize := (congrArg Queue.tail hTxEq).trans hTl
          have hW1 : wv = WaitV6.None := hWvEq.trans hW
          have hD1 : defd = false := hDefEq.trans hDef
          subst hSt1 hLn1 hTl1 hW1 hD1
          rfl
    simp only [hSockClose, Std.bind_ok]
    rw [hSameRow]

/-- Explicit divergence witness for non-empty TX queues: when row `slot` has
`row.tx.len ≠ 0#usize`, `UdpSockets.close` clears `sock'.tx.len = 0#usize`,
whereas `Udp.call .Close slot` preserves `sock''.tx.len = row.tx.len ≠ 0#usize`. -/
theorem udpSockets_close_clears_tx_unlike_udp_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    (now : U64) (out : Slice U8)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hRead : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (hNonEmpty : row.tx.len ≠ 0#usize)
    (hClose : sockets.udp_calls.UdpSockets.close udp us h = ok (.Ok (), us')) :
    ∃ uLayer sockFacade sockLayer,
      Udp.call (udpMemOf udp) us.udp now (.Close slot) out = ok (some (.Closed slot), uLayer, out) ∧
      (udpRowsOf udp).row us'.udp.rows slot = ok (some sockFacade) ∧
      (udpRowsOf udp).row uLayer.rows slot = ok (some sockLayer) ∧
      sockFacade.tx.len = 0#usize ∧
      sockLayer.tx.len = row.tx.len ∧
      sockFacade.tx.len ≠ sockLayer.tx.len := by
  obtain ⟨oRow, rowBack, hR0, hRowMut⟩ := udpRows.1 us.udp.rows slot
  obtain rfl := Library.ok_inj (hR0.symm.trans hRead)
  unfold sockets.udp_calls.UdpSockets.close at hClose
  rw [hRowOf, Std.bind_ok] at hClose
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, hRowMut] at hClose
  obtain ⟨tRows, hTRows, hClose⟩ := Library.bind_ok_inv hClose
  obtain ⟨row1, hSockClose, hClr⟩ := Library.bind_ok_inv hTRows
  obtain ⟨q, hQ, hRet⟩ := Library.bind_ok_inv hClr
  obtain rfl := Library.ok_inj hRet
  unfold Queue.clear at hQ
  obtain rfl := Library.ok_inj hQ
  obtain ⟨⟨_, _⟩, _, hClose⟩ := Library.bind_ok_inv hClose
  obtain ⟨⟨o1, _⟩, _, hClose⟩ := Library.bind_ok_inv hClose
  let rowCleared : Socket U P :=
    { row1 with
      wait_v6 := WaitV6.None
      tx := { row1.tx with start := 0#usize, len := 0#usize, tail := 0#usize } }
  have hUdpEq : us'.udp = { us.udp with rows := rowBack (some rowCleared) } := by
    cases o1 <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hClose); rfl)
  have hRow1Tx : row1.tx = row.tx := by
    unfold Socket.close at hSockClose
    obtain ⟨_, _, hSockClose⟩ := Library.bind_ok_inv hSockClose
    obtain rfl := Library.ok_inj hSockClose
    rfl
  obtain ⟨_, hFacRow⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut rowCleared
  obtain ⟨_, hLayRow⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row1
  refine ⟨{ us.udp with rows := rowBack (some row1) }, rowCleared, row1, ?_, ?_, ?_, rfl, by rw [hRow1Tx], ?_⟩
  · unfold Udp.call; simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockClose]
  · rw [hUdpEq, hFacRow slot]; simp only [↓reduceIte]
  · rw [hLayRow slot]; simp only [↓reduceIte]
  · rw [hRow1Tx]; exact hNonEmpty.symm

/-- Exact layer-call equivalence for `UdpSockets.recv`: whenever `Socket.receive`
copies the front datagram into a sufficiently large scratch slice `scratch`,
`Udp.call (.Receive slot) scratch` yields the exact same `Udp` layer state as
`UdpSockets.recv`. -/
theorem udpSockets_recv_eq_udp_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize}
    {res : Slice U8 × sockets.udp.UdpTo}
    (now : U64) {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage)}
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hRecv : sockets.udp_calls.UdpSockets.recv udp us h = ok (.Ok res, us'))
    (hSockRecv : ∀ row q,
      (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
      Queue.pop
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.rx = ok q →
      Socket.receive
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row slot scratch =
        ok (ans, { row with rx := q }, scratch')) :
    Udp.call (udpMemOf udp) us.udp now (.Receive slot) scratch =
      ok (ans, us'.udp, scratch') := by
  unfold sockets.udp_calls.UdpSockets.recv at hRecv
  rw [hRowOf, Std.bind_ok] at hRecv
  dsimp only at hRecv
  obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
  rw [hRowMut, Std.bind_ok] at hRecv
  cases oRow with
  | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
  | some row =>
    simp only [uncurry_apply_pair] at hRecv
    obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
    cases o1 with
    | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
    | some m =>
      obtain ⟨q, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
      unfold Udp.call
      simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockRecv row q hRead hPop]

/-- Exact layer-call equivalence for `UdpSockets.recv_slice` on any `Ok` return
(and equally on `Truncated`, which also pops `row.rx`). -/
theorem udpSockets_recv_slice_eq_udp_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize}
    {out out' : Slice U8} {res : Usize × sockets.udp.UdpTo}
    (now : U64) {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage)}
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hRecv : sockets.udp_calls.UdpSockets.recv_slice udp us h out = ok (.Ok res, us', out'))
    (hSockRecv : ∀ row q,
      (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
      Queue.pop
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.rx = ok q →
      Socket.receive
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row slot scratch =
        ok (ans, { row with rx := q }, scratch')) :
    Udp.call (udpMemOf udp) us.udp now (.Receive slot) scratch =
      ok (ans, us'.udp, scratch') := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at hRecv
  rw [hRowOf, Std.bind_ok] at hRecv
  dsimp only at hRecv
  obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
  rw [hRowMut, Std.bind_ok] at hRecv
  cases oRow with
  | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
  | some row =>
    simp only [uncurry_apply_pair] at hRecv
    obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
    cases o1 with
    | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
    | some m =>
      obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨q, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
      split at hRecv
      · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        unfold Udp.call
        simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockRecv row q hRead hPop]
      · cases (Prod.mk.inj (Library.ok_inj hRecv)).1

/-- Exact enqueue source-selection audit on `UdpSockets.send_slice`: extracts
the exact `(local, remote, source)` passed to `Queue.push` and proves all four
source-selection cases (unspecified zero on unbound implicit send, bound
address on bound implicit send, `SourceCheck.Unspecified` on acquiring IPv4
bootstrap `0.0.0.0`, and `Socket.source_of` on explicit sources). -/
theorem udpSockets_send_slice_source_audit
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us h data to_ = ok (.Ok (), us')) :
    ∃ slot row loc rem sc q,
      sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot) ∧
      (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
      sockets.udp_calls.ends_of
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row to_ data.len (us.payload4_max, us.payload6_max) = ok (.Ok (loc, rem, sc)) ∧
      (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with tx := q }) ∧
      rem = to_.remote.address ∧
      (to_.local = none → row.address = none → (toAddress loc).zero = true) ∧
      (∀ l, to_.local = some l → loc = l ∧
        Socket.source_of
          (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row l = ok sc) ∧
      (∀ l, to_.local = none → row.address = some l → loc = l) ∧
      (row.bootstrap = .Acquiring → to_.local = some (.V4 (Array.repeat 4#usize 0#u8)) →
        sc = SourceCheck.Unspecified) := by
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  obtain ⟨r, hRowOf, hSend⟩ := Library.bind_ok_inv hSend
  cases r with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj hSend)).1
  | Ok slot =>
    dsimp only at hSend
    obtain ⟨es, eBack, _, hMutE, _⟩ := entriesLaw us.entries
    rw [hMutE, Std.bind_ok] at hSend
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hSend
    cases hGet : es[slot]? with
    | none => rw [hGet] at hSend; cases (Prod.mk.inj (Library.ok_inj hSend)).1
    | some eSlot =>
      rw [hGet] at hSend
      dsimp only at hSend
      obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
      simp only [hRowMut, Std.bind_ok, uncurry_apply_pair] at hSend
      cases oRow with
      | none => cases (Prod.mk.inj (Library.ok_inj hSend)).1
      | some row =>
        obtain ⟨r1, hEnds, hSend⟩ := Library.bind_ok_inv hSend
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨rErr, hFr, hSend⟩ := Library.bind_ok_inv hSend
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
          obtain ⟨_, _, hFr⟩ := Library.bind_ok_inv hFr
          obtain rfl := Library.ok_inj hFr
          cases (Prod.mk.inj (Library.ok_inj hSend)).1
        | Ok ends =>
          rcases ends with ⟨loc, rem, sc⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨⟨b, q⟩, _, hSend⟩ := Library.bind_ok_inv hSend
          simp only [uncurry_apply_pair] at hSend
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hSend
            cases (Prod.mk.inj (Library.ok_inj hSend)).1
          | true =>
            simp only [↓reduceIte] at hSend
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            obtain ⟨hRem, hUnb, hExp, hBnd⟩ := udpSockets_ends_of_symbolic_audit hEnds
            obtain ⟨_, hRowW⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with tx := q }
            have hExpSc : ∀ l, to_.local = some l →
                Socket.source_of
                  (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
                  (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
                  (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
                  (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row l = ok sc := by
              intro l hLoc
              unfold sockets.udp_calls.ends_of at hEnds
              split at hEnds
              · cases Library.ok_inj hEnds
              · cases hRemA : to_.remote.address with
                | V4 _ =>
                  rw [hRemA] at hEnds; simp only [lift, Std.bind_ok] at hEnds
                  split at hEnds
                  · cases Library.ok_inj hEnds
                  · change (if _ then _ else _) = ok (core.result.Result.Ok (loc, rem, sc)) at hEnds
                    split at hEnds
                    · cases Library.ok_inj hEnds
                    · rw [hLoc] at hEnds
                      cases l with
                      | V4 _ =>
                        obtain ⟨sc', hSc', hTail⟩ := Library.bind_ok_inv hEnds
                        obtain ⟨_, _, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hTail))
                        exact hSc'
                      | V6 _ => cases Library.ok_inj hEnds
                | V6 _ =>
                  rw [hRemA] at hEnds; simp only [lift, Std.bind_ok] at hEnds
                  split at hEnds
                  · cases Library.ok_inj hEnds
                  · change (if _ then _ else _) = ok (core.result.Result.Ok (loc, rem, sc)) at hEnds
                    split at hEnds
                    · cases Library.ok_inj hEnds
                    · rw [hLoc] at hEnds
                      cases l with
                      | V4 _ => cases Library.ok_inj hEnds
                      | V6 _ =>
                        obtain ⟨sc', hSc', hTail⟩ := Library.bind_ok_inv hEnds
                        obtain ⟨_, _, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hTail))
                        exact hSc'
            have hBootSc : row.bootstrap = .Acquiring →
                to_.local = some (.V4 (Array.repeat 4#usize 0#u8)) →
                sc = SourceCheck.Unspecified := by
              intro hAcq hZ
              have hSc := hExpSc _ hZ
              unfold Socket.source_of at hSc
              have hZero32 : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by decide
              simp only [hAcq, Std.bind_ok, ↓reduceIte, lift, hZero32] at hSc
              exact (Library.ok_inj hSc).symm
            exact ⟨slot, row, loc, rem, sc, q, hRowOf, hRead, hEnds,
              by rw [hRowW slot]; simp only [↓reduceIte], hRem, hUnb,
              fun l hl => ⟨hExp l hl, hExpSc l hl⟩, hBnd, hBootSc⟩

end CloseRemoveRecvAndSendAudit

#print axioms udpSockets_close_eq_udp_call_of_empty_reset
#print axioms socketSet_remove_udp_eq_udp_call_of_empty_reset
#print axioms udpSockets_close_clears_tx_unlike_udp_call
#print axioms udpSockets_recv_eq_udp_call
#print axioms udpSockets_recv_slice_eq_udp_call
#print axioms udpSockets_send_slice_source_audit

end StackGlue.Poll
