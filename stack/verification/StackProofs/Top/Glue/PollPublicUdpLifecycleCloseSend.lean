import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandles
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseLayer
import StackProofs.Top.Glue.PollUdpSendEndsAudit
import FictionetLayerUdp

/-! # Layer-call equivalence for `close`, `remove_udp`, `recv`, `recv_slice`, and `send_slice` source audit

Proves:
1. Exact `Udp.call .Close` equivalence for `UdpSockets.close` and
   `SocketSet.remove_udp`, with datagrams queued or not.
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

/-- The public close is the layer's own `Close`, with datagrams queued or not. An
empty row that is still deferred is left out: the public close also clears its
deferral. -/
theorem udpSockets_close_eq_udp_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {capacity : Usize} {h : sockets.UdpHandle} {slot : Usize}
    (now : U64) (out : Slice U8)
    (table : UdpSocketOccupiedTable udp us capacity) (minted : h.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hKept : ∀ row, (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
      row.tx.len = 0#usize → row.deferred = false)
    (hClose : sockets.udp_calls.UdpSockets.close udp us h = ok (.Ok (), us')) :
    Udp.call (udpMemOf udp) us.udp now (.Close slot) out =
      ok (some (.Closed slot), us'.udp, out) := by
  obtain ⟨_, slot', _, _, row, closed⟩ := udpSockets_close_outcome udpRows entriesLaw table minted hClose
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (closed.lookup.symm.trans hRowOf))
  exact closed.layer_call_exact udpRows injective
    (fun sock is empty => hKept sock (is ▸ closed.priorRow) empty) now out

/-- `SocketSet.remove_udp` is the same layer call. -/
theorem socketSet_remove_udp_eq_udp_call
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : Socks} {capacity : Usize} {h : sockets.UdpHandle} {slot : Usize}
    (now : U64) (out : Slice U8)
    (table : UdpSocketOccupiedTable udp ss.udp capacity) (minted : h.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp ss.udp h = ok (.Ok slot))
    (hKept : ∀ row, (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some row) →
      row.tx.len = 0#usize → row.deferred = false)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss h = ok (.Ok (), ss')) :
    Udp.call (udpMemOf udp) ss.udp.udp now (.Close slot) out =
      ok (some (.Closed slot), ss'.udp.udp, out) := by
  unfold sockets.SocketSet.remove_udp at hRem
  obtain ⟨⟨_, us'⟩, hClose, hRem⟩ := Library.bind_ok_inv hRem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRem)
  exact udpSockets_close_eq_udp_call udpRows injective entriesLaw now out table minted hRowOf hKept hClose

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

/-- Exact layer-call equivalence for `UdpSockets.recv_slice` on any `Ok` return.
A `Truncated` return keeps the datagram, so it is not this call. -/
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
      split at hRecv
      · cases (Prod.mk.inj (Library.ok_inj hRecv)).1
      · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨q, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        unfold Udp.call
        simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockRecv row q hRead hPop]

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
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st h data to_ = ok (.Ok (), us')) :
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
      obtain ⟨limits, limitsAt, hSend⟩ := Library.bind_ok_inv hSend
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
          have hEnds := udpSendEnds_taken (udpSendEnds_of (table := us) limitsAt hEnds)
          rcases ends with ⟨loc, rem, sc⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨c, _, hSend⟩ := Library.bind_ok_inv hSend
          split at hSend
          rotate_left
          obtain ⟨u, _, hSend⟩ := Library.bind_ok_inv hSend
          split at hSend
          · cases (Prod.mk.inj (Library.ok_inj hSend)).1
          all_goals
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
                    rw [hRemA] at hEnds; simp only [lift, Std.bind_ok, uncurry_apply_pair] at hEnds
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

#print axioms udpSockets_close_eq_udp_call
#print axioms socketSet_remove_udp_eq_udp_call
#print axioms udpSockets_recv_eq_udp_call
#print axioms udpSockets_recv_slice_eq_udp_call
#print axioms udpSockets_send_slice_source_audit

end StackGlue.Poll
