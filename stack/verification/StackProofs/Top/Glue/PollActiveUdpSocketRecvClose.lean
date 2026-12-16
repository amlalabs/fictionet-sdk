import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # Active UDP `recv` and `recv_slice` over retained history

Covers `UdpSockets.recv` and `UdpSockets.recv_slice`, indexed by exact native
return values. Close and `remove_udp` are in `PollActiveUdpSocketClose`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveUdpRecv

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private abbrev uRefM (udp : sockets.UdpMemory UM UE U P Rows Addr) := (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev uMutM (udp : sockets.UdpMemory UM UE U P Rows Addr) := (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev uRefP (udp : sockets.UdpMemory UM UE U P Rows Addr) := (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev uMutP (udp : sockets.UdpMemory UM UE U P Rows Addr) := (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst

/-- Helper: updating only `row.rx` at `slot` preserves `RetainedTableAccepted`
for every `cNow`, `q`, `n`, and `tagged` (since `row.tx` is untouched). -/
private theorem retainedTableAccepted_of_rx_only_update
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {u u' : UdpState} {slot : Usize} {row : Socket U P} {qRx : Queue U P}
    {cNow : Cfg} {q : Udp.Host.RunWithResolution} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRead : (udpRowsOf udp).row u.rows slot = ok (some row))
    (hSlot : (udpRowsOf udp).row u'.rows slot = ok (some { row with rx := qRx }))
    (hOther : ∀ j, j ≠ slot → (udpRowsOf udp).row u'.rows j = (udpRowsOf udp).row u.rows j)
    (hAcc : RetainedTableAccepted (udpMemOf udp) cNow q n u tagged) :
    RetainedTableAccepted (udpMemOf udp) cNow q n u' tagged := by
  intro j sj hj hRj
  by_cases hjs : j = slot
  · subst hjs; rw [hSlot] at hRj; obtain rfl := Option.some.inj (Library.ok_inj hRj.symm); exact hAcc j row hj hRead
  · rw [hOther j hjs] at hRj; exact hAcc j sj hj hRj

/-- Native `UdpSockets.recv` indexed by its exact return value `res`:
- On `Err .InvalidHandle` or `Err .WouldBlock`, proves `UdpRowsExtEq`
  (preserving `RetainedTableAccepted`, `UdpConfiguredStable`, and `RetainedUdpStable`).
- On `Ok pair`, proves `UdpSocketTableInv`, preserves `RetainedTableAccepted`
  and all rows `j ≠ slot` verbatim, and matches `Udp.call (.Receive slot)`. -/
theorem udpSockets_recv_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hRecv : sockets.udp_calls.UdpSockets.recv udp us h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.entries = us.entries ∧ us'.count = us.count ∧
    us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    match res with
    | .Err _ => UdpRowsExtEq (udpMemOf udp) us.udp us'.udp
    | .Ok _ =>
      ∃ (slot : Usize) (row : Socket U P) (qRx : Queue U P),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        Queue.pop (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx = ok qRx ∧
        (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with rx := qRx }) ∧
        (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
        (∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
        (∀ cNow q n tagged,
          RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
          RetainedTableAccepted (udpMemOf udp) cNow q n us'.udp tagged) ∧
        (∀ (now : U64) (scratch scratch' : Slice U8) ans,
          Socket.receive (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row slot scratch =
            ok (ans, { row with rx := qRx }, scratch') →
          Udp.call (udpMemOf udp) us.udp now (.Receive slot) scratch =
            ok (ans, us'.udp, scratch')) := by
  obtain ⟨inv', hEnt, hCnt, hTB, hCh⟩ :=
    udpSockets_recv_preserves_tableInv udpRows inv hNz hRecv
  refine ⟨inv', hEnt, hCnt, hTB, hCh, ?_⟩
  unfold sockets.udp_calls.UdpSockets.recv at hRecv
  obtain ⟨r, hRowOf, hRecv⟩ := Library.bind_ok_inv hRecv
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
    exact UdpRowsExtEq.refl (udpMemOf udp) us.udp
  | Ok slot =>
    dsimp only at hRecv
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hRecv
    cases oRow with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
      dsimp only
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact UdpRowsExtEq.refl (udpMemOf udp) us.udp
    | some row =>
      obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
      cases o1 with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        exact UdpRowsExtEq.of_row_write_same udpRows hRead hRowMut
      | some m =>
        obtain ⟨qRx, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv; obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with rx := qRx }
        have hSlot : (udpRowsOf udp).row (rowBack (some { row with rx := qRx })) slot =
            ok (some { row with rx := qRx }) := by rw [hr slot]; simp
        have hOther : ∀ j, j ≠ slot →
            (udpRowsOf udp).row (rowBack (some { row with rx := qRx })) j =
            (udpRowsOf udp).row us.udp.rows j := fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]
        refine ⟨slot, row, qRx, hRowOf, hRead, hPop, hSlot, hc, hOther,
          fun cNow q n tagged hAcc => retainedTableAccepted_of_rx_only_update hRead hSlot hOther hAcc,
          fun now scratch scratch' ans hSockR => ?_⟩
        unfold Udp.call
        simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockR]

/-- `Err .Truncated` writes nothing: the caller's buffer and the sockets are
those it was given, and the datagram is still first in the row. The storage law
says that writing back the row just read changes nothing. -/
theorem udpSockets_recv_slice_truncated_keeps
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (writeSame : ∀ t i s back, (udpRowsOf udp).row_mut t i = ok (some s, back) → back (some s) = t)
    {us us' : UdpSocks} {h : sockets.UdpHandle} {out out' : Slice U8}
    (hRecv : sockets.udp_calls.UdpSockets.recv_slice udp us h out = ok (.Err .Truncated, us', out')) :
    out' = out ∧ us' = us := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at hRecv
  obtain ⟨r, _, hRecv⟩ := Library.bind_ok_inv hRecv
  cases r with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
  | Ok slot =>
    obtain ⟨⟨oRow, rowBack⟩, hRowMut, hRecv⟩ := Library.bind_ok_inv hRecv
    simp only [uncurry_apply_pair] at hRecv
    cases oRow with
    | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
    | some row =>
      obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
      cases o1 with
      | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
      | some m =>
        obtain ⟨payload, _, hRecv⟩ := Library.bind_ok_inv hRecv
        split at hRecv
        · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          exact ⟨rfl, by rw [writeSame _ _ _ _ hRowMut]⟩
        · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          cases (Prod.mk.inj (Library.ok_inj hRecv)).1

/-- Native `UdpSockets.recv_slice` indexed by its exact return value `res`:
- On `Err .InvalidHandle` or `Err .WouldBlock`: exact stutter (`out' = out` and
  `UdpRowsExtEq`).
- On `Err .Truncated`: the same stutter. The returned row still has the same
  first datagram, which is longer than `out`.
- On `Ok (n, ut)`: mutating `row.rx.pop()` matching `Udp.call (.Receive slot)`,
  preserving `RetainedTableAccepted` and all rows `j ≠ slot`. -/
theorem udpSockets_recv_slice_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {out out' : Slice U8}
    {res : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hRecv : sockets.udp_calls.UdpSockets.recv_slice udp us h out = ok (res, us', out')) :
    UdpSocketTableInv udp us' ∧
    us'.entries = us.entries ∧ us'.count = us.count ∧
    us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    match res with
    | .Err .InvalidHandle | .Err .WouldBlock =>
      out' = out ∧ UdpRowsExtEq (udpMemOf udp) us.udp us'.udp
    | .Err .Truncated =>
      out' = out ∧ UdpRowsExtEq (udpMemOf udp) us.udp us'.udp ∧ us' = { us with udp := us'.udp } ∧
      ∃ (slot : Usize) (row : Socket U P) (m : Meta) (payload : Slice U8),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        (udpRowsOf udp).row us'.udp.rows slot = ok (some row) ∧
        Queue.front (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx = ok (some m) ∧
        Queue.data (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx m = ok payload ∧
        out.length < payload.length
    | .Ok _ =>
      ∃ (slot : Usize) (row : Socket U P) (qRx : Queue U P),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        Queue.pop (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx = ok qRx ∧
        (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with rx := qRx }) ∧
        (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
        (∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
        (∀ cNow q n tagged,
          RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
          RetainedTableAccepted (udpMemOf udp) cNow q n us'.udp tagged) ∧
        (∀ (now : U64) (scratch scratch' : Slice U8) ans,
          Socket.receive (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row slot scratch =
            ok (ans, { row with rx := qRx }, scratch') →
          Udp.call (udpMemOf udp) us.udp now (.Receive slot) scratch =
            ok (ans, us'.udp, scratch')) := by
  obtain ⟨inv', hEnt, hCnt, hTB, hCh⟩ :=
    udpSockets_recv_slice_preserves_tableInv udpRows inv hNz hRecv
  refine ⟨inv', hEnt, hCnt, hTB, hCh, ?_⟩
  unfold sockets.udp_calls.UdpSockets.recv_slice at hRecv
  obtain ⟨r, hRowOf, hRecv⟩ := Library.bind_ok_inv hRecv
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
    exact ⟨rfl, UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
  | Ok slot =>
    dsimp only at hRecv
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hRecv
    cases oRow with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
      dsimp only
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨rfl, UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
    | some row =>
      obtain ⟨o1, hFront, hRecv⟩ := Library.bind_ok_inv hRecv
      cases o1 with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        exact ⟨rfl, UdpRowsExtEq.of_row_write_same udpRows hRead hRowMut⟩
      | some m =>
        obtain ⟨payload, hData, hRecv⟩ := Library.bind_ok_inv hRecv
        split at hRecv
        · next hShort =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          have unwritten := UdpRowsExtEq.of_row_write_same udpRows hRead hRowMut
          exact ⟨rfl, unwritten, rfl, slot, row, m, payload, hRowOf, hRead, (unwritten.rowEq slot).trans hRead, hFront, hData, by simpa [Slice.length] using hShort⟩
        · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨qRx, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with rx := qRx }
          have hSlot : (udpRowsOf udp).row (rowBack (some { row with rx := qRx })) slot =
              ok (some { row with rx := qRx }) := by rw [hr slot]; simp
          have hOther : ∀ j, j ≠ slot →
              (udpRowsOf udp).row (rowBack (some { row with rx := qRx })) j =
              (udpRowsOf udp).row us.udp.rows j := fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]
          refine ⟨slot, row, qRx, hRowOf, hRead, hPop, hSlot, hc, hOther,
            fun cNow q n tagged hAcc => retainedTableAccepted_of_rx_only_update hRead hSlot hOther hAcc,
            fun now scratch scratch' ans hSockR => ?_⟩
          unfold Udp.call
          simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockR]

end ActiveUdpRecv

#print axioms udpSockets_recv_retained_outcome
#print axioms udpSockets_recv_slice_truncated_keeps
#print axioms udpSockets_recv_slice_retained_outcome

end StackGlue.Poll
