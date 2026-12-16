import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # Active UDP `recv`, `recv_slice` (`Truncated`), `close`, and `remove_udp` over retained history

Covers `UdpSockets.recv`, `UdpSockets.recv_slice` (including mutating `Err .Truncated`),
`UdpCloseClearTxModelStep` (discarded vs surviving TX queue accounting),
`UdpSockets.close`, and `SocketSet.remove_udp` indexed by exact native return values. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveUdpRecvAndClose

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

/-- Exact `Udp.call (.Receive slot)` equivalence for `UdpSockets.recv_slice` on
`Err .Truncated`: truncation does NOT stutter — it leaves `out' = out` while
popping the front datagram from `row.rx`, yielding the exact same `Udp` layer
state as `Udp.call (.Receive slot)`. -/
theorem udpSockets_recv_slice_truncated_eq_udp_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize}
    {out out' : Slice U8} (now : U64) {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hRecv : sockets.udp_calls.UdpSockets.recv_slice udp us h out = ok (.Err .Truncated, us', out'))
    (hSockRecv : ∀ row q,
      (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
      Queue.pop (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx = ok q →
      Socket.receive (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row slot scratch =
        ok (ans, { row with rx := q }, scratch')) :
    out' = out ∧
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
      obtain ⟨payload, _, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨out1, hOut1, hRecv⟩ := Library.bind_ok_inv hRecv
      obtain ⟨q, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
      by_cases hFits : Slice.len payload ≤ Slice.len out
      · simp only [hFits, ↓reduceIte] at hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        cases (Prod.mk.inj (Library.ok_inj hRecv)).1
      · simp only [hFits, ↓reduceIte] at hOut1 hRecv
        obtain rfl := Library.ok_inj hOut1
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        refine ⟨rfl, ?_⟩
        unfold Udp.call
        simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockRecv row q hRead hPop]

/-- Native `UdpSockets.recv_slice` indexed by its exact return value `res`:
- On `Err .InvalidHandle` or `Err .WouldBlock`: exact stutter (`out' = out` and
  `UdpRowsExtEq`).
- On `Err .Truncated`: `out' = out` AND mutating `row.rx.pop()` matching
  `Udp.call (.Receive slot)` (NOT a stutter!), preserving `RetainedTableAccepted`
  and all rows `j ≠ slot`.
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
      out' = out ∧
      ∃ (slot : Usize) (row : Socket U P) (m : Meta) (payload : Slice U8) (qRx : Queue U P),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        Queue.front (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx = ok (some m) ∧
        Queue.data (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row.rx m = ok payload ∧
        out.length < payload.length ∧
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
            ok (ans, us'.udp, scratch'))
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
        obtain ⟨out1, hOut1, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨qRx, hPop, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with rx := qRx }
        have hSlot : (udpRowsOf udp).row (rowBack (some { row with rx := qRx })) slot =
            ok (some { row with rx := qRx }) := by rw [hr slot]; simp
        have hOther : ∀ j, j ≠ slot →
            (udpRowsOf udp).row (rowBack (some { row with rx := qRx })) j =
            (udpRowsOf udp).row us.udp.rows j := fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]
        by_cases hFits : Slice.len payload ≤ Slice.len out
        · simp only [hFits, ↓reduceIte] at hRecv
          obtain ⟨ut, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          refine ⟨slot, row, qRx, hRowOf, hRead, hPop, hSlot, hc, hOther,
            fun cNow q n tagged hAcc => retainedTableAccepted_of_rx_only_update hRead hSlot hOther hAcc,
            fun now scratch scratch' ans hSockR => ?_⟩
          unfold Udp.call
          simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockR]
        · simp only [hFits, ↓reduceIte] at hOut1 hRecv
          obtain rfl := Library.ok_inj hOut1
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          have hTruncLen : out.length < payload.length := by
            have h1 : ¬ (Slice.len payload).val ≤ (Slice.len out).val := hFits
            rw [slice_len_val, slice_len_val] at h1; omega
          refine ⟨rfl, slot, row, m, payload, qRx, hRowOf, hRead, hFront, hData, hTruncLen,
            hPop, hSlot, hc, hOther,
            fun cNow q n tagged hAcc => retainedTableAccepted_of_rx_only_update hRead hSlot hOther hAcc,
            fun now scratch scratch' ans hSockR => ?_⟩
          unfold Udp.call
          simp only [hRowMut, Std.bind_ok, uncurry_apply_pair, hSockR]

/-- Surviving tagged pending sends after discarding every queued datagram on row `slot`. -/
def pendingSurvivingAfterClose (slot : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) :
    List (Usize × Udp.Host.PendingSend) :=
  tagged.filter (fun p => decide (p.1 ≠ slot))

theorem pendingAtRow_surviving_other (slot j : Usize) (hNe : j ≠ slot)
    (tagged : List (Usize × Udp.Host.PendingSend)) :
    pendingAtRow j (pendingSurvivingAfterClose slot tagged) = pendingAtRow j tagged := by
  induction tagged with
  | nil => rfl
  | cons a rest ih =>
    unfold pendingSurvivingAfterClose pendingAtRow at ih ⊢
    by_cases hAs : a.1 = slot
    · have hDec : decide (a.1 ≠ slot) = false := decide_eq_false (not_not.mpr hAs)
      have hAj : a.1 ≠ j := fun h => hNe (h.symm.trans hAs)
      simp only [List.filter_cons, hDec, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hAj, ih]
    · have hDec : decide (a.1 ≠ slot) = true := decide_eq_true hAs
      simp only [List.filter_cons, hDec, ↓reduceIte, List.filterMap_cons, ih]

theorem pendingAtRow_surviving_self (slot : Usize)
    (tagged : List (Usize × Udp.Host.PendingSend)) :
    pendingAtRow slot (pendingSurvivingAfterClose slot tagged) = [] := by
  induction tagged with
  | nil => rfl
  | cons a rest ih =>
    unfold pendingSurvivingAfterClose pendingAtRow at ih ⊢
    by_cases hAs : a.1 = slot
    · have hDec : decide (a.1 ≠ slot) = false := decide_eq_false (not_not.mpr hAs)
      simp only [List.filter_cons, hDec, Bool.false_eq_true, ↓reduceIte, ih]
    · have hDec : decide (a.1 ≠ slot) = true := decide_eq_true hAs
      simp only [List.filter_cons, hDec, ↓reduceIte, List.filterMap_cons, hAs, ih]

theorem pendingSurvivingAfterClose_length_add_discarded (slot : Usize)
    (tagged : List (Usize × Udp.Host.PendingSend)) :
    (pendingSurvivingAfterClose slot tagged).length + (pendingAtRow slot tagged).length =
      tagged.length := by
  induction tagged with
  | nil => rfl
  | cons a rest ih =>
    unfold pendingSurvivingAfterClose pendingAtRow at ih ⊢
    by_cases hAs : a.1 = slot
    · have hDec : decide (a.1 ≠ slot) = false := decide_eq_false (not_not.mpr hAs)
      rw [List.filter_cons, hDec]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hAs, List.length_cons]; omega
    · have hDec : decide (a.1 ≠ slot) = true := decide_eq_true hAs
      rw [List.filter_cons, hDec]
      simp only [↓reduceIte, List.filterMap_cons, hAs, List.length_cons]; omega

theorem pendingSurvivingAfterClose_eq_self_of_empty (slot : Usize)
    {tagged : List (Usize × Udp.Host.PendingSend)} (hEmpty : pendingAtRow slot tagged = []) :
    pendingSurvivingAfterClose slot tagged = tagged := by
  induction tagged with
  | nil => rfl
  | cons a rest ih =>
    unfold pendingSurvivingAfterClose at ih ⊢; unfold pendingAtRow at hEmpty
    by_cases hAs : a.1 = slot
    · simp only [List.filterMap_cons, hAs, ↓reduceIte] at hEmpty; cases hEmpty
    · simp only [List.filterMap_cons, hAs, ↓reduceIte] at hEmpty
      have hDec : decide (a.1 ≠ slot) = true := decide_eq_true hAs
      simp only [List.filter_cons, hDec, ↓reduceIte, ih hEmpty]

/-- Exact model-level accounting of discarding row `slot`'s queued TX datagrams
on `UdpSockets.close` or `SocketSet.remove_udp`: partitions `tagged` into the
discarded occurrences `pendingAtRow slot tagged` and the surviving occurrences
`tagged' = pendingSurvivingAfterClose slot tagged`, keeping `q'` consistent
with `tagged'` and preserving every other row `j ≠ slot` verbatim. -/
structure UdpCloseClearTxModelStep (slot : Usize)
    (tagged tagged' : List (Usize × Udp.Host.PendingSend))
    (q q' : Udp.Host.RunWithResolution) : Prop where
  survivingEq : tagged' = pendingSurvivingAfterClose slot tagged
  discardedCount : tagged'.length + (pendingAtRow slot tagged).length = tagged.length
  slotEmpty : pendingAtRow slot tagged' = []
  otherRowsEq : ∀ j, j ≠ slot → pendingAtRow j tagged' = pendingAtRow j tagged
  pendingEq : q'.pending = tagged'.map Prod.snd
  agreesAfter : q'.agrees
  sendingSub : ∀ t ∈ q'.udp.sending, t ∈ q.udp.sending
  hostPortsEq : q'.udp.host.ports = q.udp.host.ports
  hostBootEq : q'.udp.host.bootstrap = q.udp.host.bootstrap

/-- Construct the post-clear retained model state `q'` for any `Udp.Host.RunWithResolution`
backed by `tagged`, accounting for every discarded and surviving queued occurrence. -/
theorem udpCloseClearTxModelStep_exists (slot : Usize)
    (tagged : List (Usize × Udp.Host.PendingSend)) (q : Udp.Host.RunWithResolution)
    (hMap : tagged.map Prod.snd = q.pending) (hAgrees : q.agrees) :
    ∃ q',
      UdpCloseClearTxModelStep slot tagged (pendingSurvivingAfterClose slot tagged) q q' ∧
      (pendingAtRow slot tagged = [] → pendingSurvivingAfterClose slot tagged = tagged) := by
  let tagged' := pendingSurvivingAfterClose slot tagged
  let q' : Udp.Host.RunWithResolution :=
    { udp := { q.udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken }
      pending := tagged'.map Prod.snd }
  have hSub : ∀ t ∈ q'.udp.sending, t ∈ q.udp.sending := by
    intro t ht
    rw [← hAgrees, ← hMap]
    obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hps
    have heOrig : e ∈ tagged := (List.mem_filter.mp he).1
    exact List.mem_map.mpr ⟨e.2, List.mem_map.mpr ⟨e, heOrig, rfl⟩, rfl⟩
  exact ⟨q', ⟨rfl, pendingSurvivingAfterClose_length_add_discarded slot tagged,
    pendingAtRow_surviving_self slot tagged, fun j hj => pendingAtRow_surviving_other slot j hj tagged,
    rfl, rfl, hSub, rfl, rfl⟩, fun hEmpty => pendingSurvivingAfterClose_eq_self_of_empty slot hEmpty⟩

/-- Clearing row `slot`'s TX queue with `Queue.clear` preserves
`RetainedTableAccepted` across the entire table relative to the surviving
history `(tagged', q')` of `UdpCloseClearTxModelStep`: row `slot` satisfies
`View []` matching `pendingAtRow slot tagged' = []`, and every other row
`j ≠ slot` keeps its exact `RetainedAcceptedEntry` provenance verbatim. -/
theorem retainedTableAccepted_after_clear_tx
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {cNow : Cfg} {q q' : Udp.Host.RunWithResolution} {n slot : Usize}
    {u u' : UdpState} {row row1 : Socket U P}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    (hStep : UdpCloseClearTxModelStep slot tagged tagged' q q')
    (hRead : (udpRowsOf udp).row u.rows slot = ok (some row))
    (hTxEq : row1.tx = row.tx)
    (hSlot : (udpRowsOf udp).row u'.rows slot = ok (some { row1 with tx := cleared row1.tx }))
    (hOther : ∀ j, j ≠ slot → (udpRowsOf udp).row u'.rows j = (udpRowsOf udp).row u.rows j)
    (hAcc : RetainedTableAccepted (udpMemOf udp) cNow q n u tagged) :
    RetainedTableAccepted (udpMemOf udp) cNow q' n u' tagged' := by
  intro j sj hj hRj
  by_cases hjs : j = slot
  · subst hjs
    rw [hSlot] at hRj
    obtain rfl := Option.some.inj (Library.ok_inj hRj.symm)
    obtain ⟨es, met, pay, hV, _, _⟩ := hAcc j row hj hRead
    rw [← hTxEq] at hV
    have hClrV := (clear_view (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) hV).2
    refine ⟨[], met, pay, hClrV, by simp [hStep.slotEmpty], fun k hk1 _ => by simp at hk1⟩
  · rw [hOther j hjs] at hRj
    obtain ⟨es, met, pay, hV, hLen, hEnt⟩ := hAcc j sj hj hRj
    refine ⟨es, met, pay, hV, by rw [hStep.otherRowsEq j hjs]; exact hLen, fun k hk1 hk2 => ?_⟩
    have hRec := hEnt k hk1 (by rw [← hStep.otherRowsEq j hjs]; exact hk2)
    have hPsEq : (pendingAtRow j tagged')[k]'hk2 =
        (pendingAtRow j tagged)[k]'(by rw [← hStep.otherRowsEq j hjs]; exact hk2) := by
      simp [hStep.otherRowsEq j hjs]
    rw [hPsEq, hStep.hostPortsEq, hStep.hostBootEq]
    exact hRec

/-- Native `UdpSockets.close` indexed by its exact return value `res`:
- On `Err ()`, exact stutter `us' = us`.
- On `Ok ()`, proves `UdpSocketTableInv`, `e'.pending = Pending.NONE`,
  `e'.icmp = none`, all rows `j ≠ slot` verbatim unchanged, row `slot` reset to
  `port = 0`, `wait_v6 = None`, `tx = cleared row.tx`, exact `Udp.call (.Close slot)`
  equivalence when `UdpRowTxEmptyReset row`, AND exact discarded-vs-surviving
  `UdpCloseClearTxModelStep` + `RetainedTableAccepted` preservation when
  queued TX datagrams are cleared. -/
theorem udpSockets_close_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hClose : sockets.udp_calls.UdpSockets.close udp us h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    match res with
    | .Err _ => us' = us
    | .Ok _ =>
      ∃ (slot : Usize),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
          es'[slot]? = some e' ∧ e'.icmp = none ∧ e'.pending = sockets.udp.Pending.NONE) ∧
        (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
        (∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
        (∀ row, (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
          ∃ row1,
            Socket.close (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row = ok row1 ∧
            row1.tx = row.tx ∧
            (udpRowsOf udp).row us'.udp.rows slot =
              ok (some { row1 with wait_v6 := .None, tx := cleared row1.tx }) ∧
            (∀ (now : U64) (out : Slice U8), UdpRowTxEmptyReset row →
              Udp.call (udpMemOf udp) us.udp now (.Close slot) out =
                ok (some (fictionet_interface_datagrams_with_ports.FromUdp.Closed slot), us'.udp, out)) ∧
            (∀ (cNow : Cfg) (q : Udp.Host.RunWithResolution) (n : Usize)
              (tagged : List (Usize × Udp.Host.PendingSend)),
              tagged.map Prod.snd = q.pending → q.agrees →
              RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
              ∃ q',
                UdpCloseClearTxModelStep slot tagged (pendingSurvivingAfterClose slot tagged) q q' ∧
                RetainedTableAccepted (udpMemOf udp) cNow q' n us'.udp
                  (pendingSurvivingAfterClose slot tagged))) := by
  obtain ⟨inv', hCnt, hTB, hCh⟩ :=
    udpSockets_close_preserves_tableInv udpRows entriesLaw inv hNz hClose
  refine ⟨inv', hCnt, hTB, hCh, ?_⟩
  have hCloseOrig := hClose
  unfold sockets.udp_calls.UdpSockets.close at hClose
  obtain ⟨r, hRowOf, hClose⟩ := Library.bind_ok_inv hClose
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hClose
    obtain ⟨r1, hFr, hClose⟩ := Library.bind_ok_inv hClose
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
    obtain ⟨e1, hFrom, hFr⟩ := Library.bind_ok_inv hFr
    unfold core.convert.FromSame at hFrom; obtain rfl := Library.ok_inj hFrom
    obtain rfl := Library.ok_inj hFr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hClose)
    rfl
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hClose
    obtain ⟨_, esE, eSlot, _, hRef, _, _, hGetSlot, _, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hClose
    obtain ⟨tRows, hTRows, hClose⟩ := Library.bind_ok_inv hClose
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hClose
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hClose
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hClose)
    let eUpd : sockets.UdpEntry := { eSlot with icmp := none, pending := sockets.udp.Pending.NONE }
    have hSlotLt : slot.val < esE.val.length := by
      rw [slice_getElem?_eq_val] at hGetSlot; exact (List.getElem?_eq_some_iff.mp hGetSlot).1
    have hEntPost : ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref
        (eBack (esE.set_opt slot (some eUpd))) = ok es' ∧
        es'[slot]? = some e' ∧ e'.icmp = none ∧ e'.pending = sockets.udp.Pending.NONE :=
      ⟨esE.set_opt slot (some eUpd), eUpd,
        hView0 _ (by simp [Slice.length, Slice.set_opt_val_eq]),
        slice_set_opt_some_getElem?_self esE slot eUpd hSlotLt, rfl, rfl⟩
    cases oRow with
    | none =>
      obtain rfl := Library.ok_inj hTRows
      dsimp only
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨slot, hRowOf, hEntPost, rfl, fun _ _ => rfl,
        fun row hR => by rw [hRead] at hR; cases Library.ok_inj hR⟩
    | some row =>
      obtain ⟨row1, hSockClose, hClr⟩ := Library.bind_ok_inv hTRows
      obtain ⟨qClr, hQClr, hRet⟩ := Library.bind_ok_inv hClr
      obtain rfl := Library.ok_inj hRet
      have hQClrEq : qClr = cleared row1.tx := by
        unfold Queue.clear at hQClr; exact (Library.ok_inj hQClr).symm
      subst hQClrEq
      have hTxKeep : row1.tx = row.tx := by
        unfold Socket.close at hSockClose
        obtain ⟨_, _, hSockClose⟩ := Library.bind_ok_inv hSockClose
        obtain rfl := Library.ok_inj hSockClose; rfl
      obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut
        { row1 with wait_v6 := .None, tx := cleared row1.tx }
      have hSlotR : (udpRowsOf udp).row (rowBack (some { row1 with wait_v6 := .None, tx := cleared row1.tx }))
          slot = ok (some { row1 with wait_v6 := .None, tx := cleared row1.tx }) := by rw [hr slot]; simp
      have hOtherR : ∀ j, j ≠ slot →
          (udpRowsOf udp).row (rowBack (some { row1 with wait_v6 := .None, tx := cleared row1.tx })) j =
          (udpRowsOf udp).row us.udp.rows j := fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]
      refine ⟨slot, hRowOf, hEntPost, hc, hOtherR, fun row0 hR0 => ?_⟩
      rw [hRead] at hR0; obtain rfl := Option.some.inj (Library.ok_inj hR0)
      refine ⟨row1, hSockClose, hTxKeep, hSlotR, fun now out hEmpty => ?_,
        fun cNow q n tagged hMap hAgr hAcc => ?_⟩
      · exact udpSockets_close_eq_udp_call_of_empty_reset udpRows now out hRowOf
          (fun r hR => by rw [hRead] at hR; obtain rfl := Option.some.inj (Library.ok_inj hR); exact hEmpty)
          hCloseOrig
      · obtain ⟨q', hStep, _⟩ := udpCloseClearTxModelStep_exists slot tagged q hMap hAgr
        let uAfter : UdpState := { us.udp with rows := rowBack (some { row1 with wait_v6 := .None, tx := cleared row1.tx }) }
        exact ⟨q', hStep,
          retainedTableAccepted_after_clear_tx (u' := uAfter) (row1 := { row1 with wait_v6 := .None })
            hStep hRead hTxKeep hSlotR hOtherR hAcc⟩

/-- Native `SocketSet.remove_udp` indexed by its exact return value `res`:
- On `Err ()`, exact stutter `ss' = ss`.
- On `Ok ()`, proves `ss'.tcp = ss.tcp`, `UdpSocketTableInv udp ss'.udp`,
  stale-handle invalidation (`row_of ss'.udp h = ok (.Err ())`), `count`
  decrement, all rows `j ≠ slot` verbatim unchanged, row `slot` reset with
  `deferred = false`, `wait_v6 = None`, `tx = cleared row.tx`, exact
  `Udp.call (.Close slot)` equivalence when `UdpRowTxEmptyReset row ∧ row.deferred = false`,
  AND exact `UdpCloseClearTxModelStep` + `RetainedTableAccepted` preservation
  when queued TX datagrams are cleared. -/
theorem socketSet_remove_udp_retained_outcome
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : Socks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp ss.udp) (hNz : h.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss h = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧ UdpSocketTableInv udp ss'.udp ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧ ss'.udp.udp.chosen = ss.udp.udp.chosen ∧
    match res with
    | .Err _ => ss' = ss
    | .Ok _ =>
      ss'.udp.count = core.num.Usize.saturating_sub ss.udp.count 1#usize ∧
      sockets.udp.UdpSockets.row_of udp ss'.udp h = ok (core.result.Result.Err ()) ∧
      ∃ (slot : Usize),
        sockets.udp.UdpSockets.row_of udp ss.udp h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).count ss'.udp.udp.rows = (udpRowsOf udp).count ss.udp.udp.rows ∧
        (∀ j, j ≠ slot →
          (udpRowsOf udp).row ss'.udp.udp.rows j = (udpRowsOf udp).row ss.udp.udp.rows j) ∧
        (∀ row, (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some row) →
          ∃ row1,
            Socket.close (uRefM udp) (uMutM udp) (uRefP udp) (uMutP udp) row = ok row1 ∧
            row1.tx = row.tx ∧
            (udpRowsOf udp).row ss'.udp.udp.rows slot =
              ok (some { row1 with deferred := false, wait_v6 := .None, tx := cleared row1.tx }) ∧
            (∀ (now : U64) (out : Slice U8), UdpRowTxEmptyReset row → row.deferred = false →
              Udp.call (udpMemOf udp) ss.udp.udp now (.Close slot) out =
                ok (some (fictionet_interface_datagrams_with_ports.FromUdp.Closed slot), ss'.udp.udp, out)) ∧
            (∀ (cNow : Cfg) (q : Udp.Host.RunWithResolution) (n : Usize)
              (tagged : List (Usize × Udp.Host.PendingSend)),
              tagged.map Prod.snd = q.pending → q.agrees →
              RetainedTableAccepted (udpMemOf udp) cNow q n ss.udp.udp tagged →
              ∃ q',
                UdpCloseClearTxModelStep slot tagged (pendingSurvivingAfterClose slot tagged) q q' ∧
                RetainedTableAccepted (udpMemOf udp) cNow q' n ss'.udp.udp
                  (pendingSurvivingAfterClose slot tagged))) := by
  cases res with
  | Err _ =>
    unfold sockets.SocketSet.remove_udp at hRem
    obtain ⟨r, _, hRem⟩ := Library.bind_ok_inv hRem
    cases r with
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
      obtain ⟨_, _, hRem⟩ := Library.bind_ok_inv hRem
      cases (Prod.mk.inj (Library.ok_inj hRem)).1
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
      obtain ⟨r1, hFr, hRem⟩ := Library.bind_ok_inv hRem
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
      obtain ⟨e1, hFrom, hFr⟩ := Library.bind_ok_inv hFr
      unfold core.convert.FromSame at hFrom; obtain rfl := Library.ok_inj hFrom
      obtain rfl := Library.ok_inj hFr
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRem)
      exact ⟨rfl, inv, rfl, rfl, rfl⟩
  | Ok _ =>
    obtain ⟨hTcpEq, _, _, hTB, hCh, inv', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hStale, _⟩ := socketSet_remove_udp_spec udpRows entriesLaw inv hNz hRem
    have hRemOrig := hRem
    unfold sockets.SocketSet.remove_udp at hRem
    obtain ⟨r, hRowOf, hRem⟩ := Library.bind_ok_inv hRem
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
      obtain ⟨r1, hFr, hRem⟩ := Library.bind_ok_inv hRem
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
      obtain ⟨_, _, hFr⟩ := Library.bind_ok_inv hFr
      obtain rfl := Library.ok_inj hFr
      cases (Prod.mk.inj (Library.ok_inj hRem)).1
    | Ok slot =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
      obtain ⟨us', hUsRem, hTail⟩ := Library.bind_ok_inv hRem
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
      obtain ⟨_, esE, eOld, _, hRefE, _, _, hGetOld, _, _⟩ := (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
      unfold sockets.udp.UdpSockets.remove at hUsRem
      obtain ⟨usMid, hClear, hUsRem⟩ := Library.bind_ok_inv hUsRem
      unfold sockets.udp.UdpSockets.clear_row at hClear
      obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 ss.udp.udp.rows slot
      rw [hRowMut, Std.bind_ok] at hClear
      obtain ⟨tRows, hTRows, hClear⟩ := Library.bind_ok_inv hClear
      obtain ⟨esM1, back1, hRefM1, hMut1, hView1⟩ := entriesLaw ss.udp.entries
      obtain rfl := Library.ok_inj (hRefE.symm.trans hRefM1)
      rw [hMut1, Std.bind_ok] at hClear
      simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetOld] at hClear
      obtain rfl := Library.ok_inj hClear
      let eMid : sockets.UdpEntry := { eOld with icmp := none, pending := sockets.udp.Pending.NONE }
      let esMid := esE.set_opt slot (some eMid)
      have hSlotLt : slot.val < esE.val.length := by
        rw [slice_getElem?_eq_val] at hGetOld; exact (List.getElem?_eq_some_iff.mp hGetOld).1
      have hRefMid := hView1 esMid (by simp [esMid, Slice.length, Slice.set_opt_val_eq])
      have hGetMid : esMid[slot]? = some eMid := slice_set_opt_some_getElem?_self esE slot eMid hSlotLt
      obtain ⟨esM2, back2, hRefM2, hMut2, _⟩ := entriesLaw (back1 esMid)
      obtain rfl := Library.ok_inj (hRefMid.symm.trans hRefM2)
      rw [hMut2, Std.bind_ok] at hUsRem
      simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetMid, lift] at hUsRem
      obtain rfl := Library.ok_inj hUsRem
      refine ⟨hTcpEq, inv', hTB, hCh, rfl, hStale, ?_⟩
      cases oRow with
      | none =>
        obtain rfl := Library.ok_inj hTRows
        rw [udpRows.2.2.2 ss.udp.udp.rows slot rowBack hRowMut]
        refine ⟨slot, hRowOf, rfl, fun _ _ => rfl,
          fun row hR => by rw [hRead] at hR; cases Library.ok_inj hR⟩
      | some row =>
        obtain ⟨row1, hSockClose, hClr⟩ := Library.bind_ok_inv hTRows
        obtain ⟨qClr, hQClr, hRet⟩ := Library.bind_ok_inv hClr
        obtain rfl := Library.ok_inj hRet
        have hQClrEq : qClr = cleared row1.tx := by
          unfold Queue.clear at hQClr; exact (Library.ok_inj hQClr).symm
        subst hQClrEq
        have hTxKeep : row1.tx = row.tx := by
          unfold Socket.close at hSockClose
          obtain ⟨_, _, hSockClose⟩ := Library.bind_ok_inv hSockClose
          obtain rfl := Library.ok_inj hSockClose; rfl
        obtain ⟨hc, hr⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut
          { row1 with deferred := false, wait_v6 := .None, tx := cleared row1.tx }
        have hSlotR : (udpRowsOf udp).row (rowBack (some { row1 with deferred := false, wait_v6 := .None, tx := cleared row1.tx }))
            slot = ok (some { row1 with deferred := false, wait_v6 := .None, tx := cleared row1.tx }) := by rw [hr slot]; simp
        have hOtherR : ∀ j, j ≠ slot →
            (udpRowsOf udp).row (rowBack (some { row1 with deferred := false, wait_v6 := .None, tx := cleared row1.tx })) j =
            (udpRowsOf udp).row ss.udp.udp.rows j := fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]
        refine ⟨slot, hRowOf, hc, hOtherR, fun row0 hR0 => ?_⟩
        rw [hRead] at hR0; obtain rfl := Option.some.inj (Library.ok_inj hR0)
        refine ⟨row1, hSockClose, hTxKeep, hSlotR, fun now out hEmpty hDef => ?_,
          fun cNow q n tagged hMap hAgr hAcc => ?_⟩
        · exact socketSet_remove_udp_eq_udp_call_of_empty_reset udpRows now out hRowOf
            (fun r hR => by rw [hRead] at hR; obtain rfl := Option.some.inj (Library.ok_inj hR); exact ⟨hEmpty, hDef⟩)
            hRemOrig
        · obtain ⟨q', hStep, _⟩ := udpCloseClearTxModelStep_exists slot tagged q hMap hAgr
          let uAfter : UdpState := { ss.udp.udp with rows := rowBack (some { row1 with deferred := false, wait_v6 := .None, tx := cleared row1.tx }) }
          exact ⟨q', hStep,
            retainedTableAccepted_after_clear_tx (u' := uAfter) (row1 := { row1 with deferred := false, wait_v6 := .None })
              hStep hRead hTxKeep hSlotR hOtherR hAcc⟩

end ActiveUdpRecvAndClose

#print axioms udpSockets_recv_retained_outcome
#print axioms udpSockets_recv_slice_truncated_eq_udp_call
#print axioms udpSockets_recv_slice_retained_outcome
#print axioms pendingAtRow_surviving_other
#print axioms pendingAtRow_surviving_self
#print axioms pendingSurvivingAfterClose_length_add_discarded
#print axioms pendingSurvivingAfterClose_eq_self_of_empty
#print axioms udpCloseClearTxModelStep_exists
#print axioms retainedTableAccepted_after_clear_tx
#print axioms udpSockets_close_retained_outcome
#print axioms socketSet_remove_udp_retained_outcome

end StackGlue.Poll
