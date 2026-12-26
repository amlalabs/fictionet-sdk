import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! # Translated TCP `listen`, `leave`, `remove_tcp`, and `release_tcp` handle proofs

Builds on `PollPublicNetListenerHandlesCore.lean` to prove entry-table metadata
preservation for `TcpSockets.listen`, slot teardown for `leave` and
`free_if_settled`, and immediate handle invalidation plus other-slot
preservation for `SocketSet.remove_tcp` and `SocketSet.release_tcp`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

section NetListenerHandles

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-! ### `TcpSockets.listen` entry-table preservation -/

private theorem tcpSockets_open_refused_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {a b : TcpSocks} {call err res}
    (h : sockets.tcp_calls.TcpSockets.open_refused tcp a call err = ok (res, b)) :
    b.set = a.set ∧ b.count = a.count ∧ TcpEntriesMetaEq tcp a b := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at h
  obtain ⟨flag, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨b1, a1⟩, hPull, h⟩ := Library.bind_ok_inv h
    have ⟨hS1, hC1, hM1⟩ := tcpSockets_pull_reports_metaEq entriesLaw hPull
    cases b1 with
    | true =>
      obtain ⟨⟨tha, _⟩, _, h⟩ := Library.bind_ok_inv h
      cases tha <;> (cases (Library.ok_pair_inj h).2; exact ⟨hS1, hC1, hM1⟩)
    | false =>
      cases (Library.ok_pair_inj h).2; exact ⟨hS1, hC1, hM1⟩
  · cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl, .refl tcp a⟩

private theorem tcpSockets_open_passive_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {a b : TcpSocks} {slot port bound res}
    (h : sockets.tcp_calls.TcpSockets.open_passive tcp a slot port bound = ok (res, b)) :
    b.set = a.set ∧ b.count = a.count ∧ TcpEntriesMetaEq tcp a b := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at h
  obtain ⟨⟨tha, _⟩, _, h⟩ := Library.bind_ok_inv h
  cases tha with
  | Named _ | Taken | Received _ | Status _ =>
    cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl, .refl tcp a⟩
  | Refused _ =>
    have ⟨hS, hC, hM⟩ := tcpSockets_open_refused_metaEq entriesLaw h
    exact ⟨hS, hC, hM⟩

private theorem tcpSockets_listen_after_tw_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {a b : TcpSocks} {slot port bound res}
    (h : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp a slot port bound = ok (res, b)) :
    b.set = a.set ∧ b.count = a.count ∧ TcpEntriesMetaEq tcp a b := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at h
  pop h; obtain ⟨flag, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨a1, hAb, h⟩ := Library.bind_ok_inv h
    have pAb : a1.set = a.set ∧ a1.count = a.count ∧ a1.entries = a.entries := by
      unfold sockets.tcp_calls.TcpSockets.abort_before_open at hAb
      pop hAb; obtain ⟨⟨_, bAb⟩, _, hAb⟩ := Library.bind_ok_inv hAb
      cases bAb with
      | true =>
        unfold sockets.tcp.TcpSockets.mark_input at hAb
        cases Library.ok_inj hAb; exact ⟨rfl, rfl, rfl⟩
      | false =>
        cases Library.ok_inj hAb; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨⟨r3, a2⟩, hOp2, h⟩ := Library.bind_ok_inv h
    have ⟨hS2, hC2, hM2⟩ := tcpSockets_open_passive_metaEq entriesLaw hOp2
    cases r3 with
    | Ok _ =>
      cases (Library.ok_pair_inj h).2
      exact ⟨hS2.trans pAb.1, hC2.trans pAb.2.1, fun es hRef => hM2 es (pAb.2.2.symm ▸ hRef)⟩
    | Err _ =>
      cases (Library.ok_pair_inj h).2
      exact ⟨hS2.trans pAb.1, hC2.trans pAb.2.1, fun es hRef => hM2 es (pAb.2.2.symm ▸ hRef)⟩
  · cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl, .refl tcp a⟩

private theorem tcpSockets_finish_open_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {a b : TcpSocks} {slot : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {ep : sockets.ListenEndpoint}
    (hf : sockets.tcp.TcpSockets.finish_open tcp a slot nm ep = ok b) :
    b.set = a.set ∧ b.count = a.count ∧ TcpEntriesMetaEq tcp a b := by
  unfold sockets.tcp.TcpSockets.finish_open at hf
  pop hf
  obtain ⟨⟨es, back⟩, hMut, hf⟩ := Library.bind_ok_inv hf
  obtain ⟨⟨o, gb⟩, hGet, hf⟩ := Library.bind_ok_inv hf
  have hBackEq : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
      ok (es[slot]?, fun y => es.set_opt slot y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  have ⟨hO, hGb⟩ := Prod.mk.inj (Library.ok_inj (hGet.symm.trans hBackEq))
  subst hO; subst hGb
  obtain ⟨⟨t, _⟩, ht, hf⟩ := Library.bind_ok_inv hf
  have hM : TcpEntriesMetaEq tcp a { a with entries := t } := by
    cases hAt : es[slot]? with
    | none =>
      rw [hAt] at ht; cases (Library.ok_pair_inj ht).1
      have hm := slice_entries_meta_update entriesLaw hMut (slot := slot) (f := id)
        (fun _ => ⟨rfl, rfl, rfl⟩)
      rw [hAt] at hm; exact hm
    | some e =>
      rw [hAt] at ht; cases (Library.ok_pair_inj ht).1
      have hm := slice_entries_meta_update entriesLaw hMut (slot := slot)
        (f := fun x =>
          { x with opened := some nm.generation, listen := ep, icmp := none, abandoned := 0#u64, room := 0#usize,
                   shown := 0#usize })
        (fun _ => ⟨rfl, rfl, rfl⟩)
      rw [hAt] at hm; exact hm
  obtain ⟨a1, hMark, hf⟩ := Library.bind_ok_inv hf
  unfold sockets.tcp.TcpSockets.mark_input at hMark
  cases Library.ok_inj hMark
  have ⟨hS, hC, hE⟩ := tcpSockets_give_changed_keeps_meta hf
  refine ⟨hS, hC, fun es0 hRef0 => ?_⟩
  obtain ⟨es', hRef', hLen, hAt⟩ := hM es0 hRef0
  exact ⟨es', by rw [hE]; exact hRef', hLen, hAt⟩

theorem tcpSockets_listen_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {ep : sockets.ListenEndpoint} {res}
    (hL : sockets.tcp_calls.TcpSockets.listen tcp ts h ep = ok (res, ts')) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ TcpEntriesMetaEq tcp ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen at hL
  obtain ⟨r, _, hL⟩ := Library.bind_ok_inv hL
  cases r with
  | Err _ => cases (Library.ok_pair_inj hL).2; exact ⟨rfl, rfl, .refl tcp ts⟩
  | Ok slot =>
    dsimp only at hL
    split at hL
    · cases (Library.ok_pair_inj hL).2; exact ⟨rfl, rfl, .refl tcp ts⟩
    · pop hL
      obtain ⟨⟨r1, ts1⟩, h1, hL⟩ := Library.bind_ok_inv hL
      have ⟨hS1, hC1, hM1⟩ := tcpSockets_open_passive_metaEq entriesLaw h1
      cases r1 with
      | Ok nm =>
        obtain ⟨ts2, hF, hL⟩ := Library.bind_ok_inv hL
        cases (Library.ok_pair_inj hL).2
        have ⟨hS2, hC2, hM2⟩ := tcpSockets_finish_open_metaEq entriesLaw hF
        exact ⟨hS2.trans hS1, hC2.trans hC1, hM1.trans hM2⟩
      | Err _ =>
        obtain ⟨⟨r2, ts2⟩, h2, hL⟩ := Library.bind_ok_inv hL
        have ⟨hS2, hC2, hM2⟩ := tcpSockets_listen_after_tw_metaEq entriesLaw h2
        cases r2 with
        | Ok nm =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hL
          obtain ⟨ts3, hF, hL⟩ := Library.bind_ok_inv hL
          cases (Library.ok_pair_inj hL).2
          have ⟨hS3, hC3, hM3⟩ := tcpSockets_finish_open_metaEq entriesLaw hF
          exact ⟨hS3.trans (hS2.trans hS1), hC3.trans (hC2.trans hC1), (hM1.trans hM2).trans hM3⟩
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hL
          obtain ⟨_, rfl⟩ := hL
          exact ⟨hS2.trans hS1, hC2.trans hC1, hM1.trans hM2⟩

/-! ### `leave`, `free_if_settled`, `remove_tcp`, and `release_tcp` invalidation -/

theorem tcpSockets_leave_slot_spec {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {slot : Usize}
    (hLeave : sockets.tcp.TcpSockets.leave tcp ts slot = ok ts') :
    ts'.set = ts.set ∧
    ts'.count = core.num.Usize.saturating_sub ts.count 1#usize ∧
    ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
      ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
        es'.length = es.length ∧
        (∀ e, es[slot]? = some e →
          ∃ e', es'[slot]? = some e' ∧ e'.tag = 0#u64 ∧ e'.state = .Leaving ∧ e'.generation = e.generation) ∧
        (∀ j, j ≠ slot → es'[j]? = es[j]?) := by
  unfold sockets.tcp.TcpSockets.leave at hLeave
  obtain ⟨⟨es, back⟩, hMut, hLeave⟩ := Library.bind_ok_inv hLeave
  obtain ⟨⟨o, gb⟩, hGet, hLeave⟩ := Library.bind_ok_inv hLeave
  have hBackEq : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
      ok (es[slot]?, fun y => es.set_opt slot y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  have ⟨hO, hGb⟩ := Prod.mk.inj (Library.ok_inj (hGet.symm.trans hBackEq))
  subst hO; subst hGb
  obtain ⟨t, ht, hLeave⟩ := Library.bind_ok_inv hLeave
  simp only [lift, Std.bind_ok] at hLeave
  unfold sockets.tcp.TcpSockets.mark_input at hLeave
  cases Library.ok_inj hLeave
  obtain ⟨esRef, back0, hRef, hMut0, hView⟩ := entriesLaw ts.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut0.symm.trans hMut))
  refine ⟨rfl, rfl, fun es0 hRef0 => ?_⟩
  obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
  cases hAt : esRef[slot]? with
  | none =>
    rw [hAt] at ht; cases Library.ok_inj ht
    refine ⟨esRef.set_opt slot none, hView _ (by simp [Slice.length]),
      by simp [Slice.length], (fun _ hS => by cases hS),
      fun j _ => slice_set_opt_none_getElem? esRef slot j⟩
  | some e =>
    rw [hAt] at ht; cases Library.ok_inj ht
    have hi : slot.val < esRef.val.length := (List.getElem?_eq_some_iff.mp hAt).1
    refine ⟨esRef.set_opt slot (some { e with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }),
      hView _ (by simp [Slice.length]), by simp [Slice.length], ?_, ?_⟩
    · intro e0 h0
      cases Option.some.inj h0
      exact ⟨_, slice_set_opt_some_getElem?_self esRef slot _ hi, rfl, rfl, rfl⟩
    · intro j hNe
      exact slice_set_opt_some_getElem?_ne esRef slot j _ (Ne.symm hNe)

theorem tcpSockets_free_if_settled_slot_spec {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {slot : Usize}
    (hFree : sockets.tcp.TcpSockets.free_if_settled tcp ts slot = ok ts') :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧
    ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
      ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
        es'.length = es.length ∧
        ∀ i e e', es[i]? = some e → es'[i]? = some e' →
          e'.tag = e.tag ∧ e'.generation = e.generation ∧ (i ≠ slot → e'.state = e.state) := by
  unfold sockets.tcp.TcpSockets.free_if_settled at hFree
  obtain ⟨⟨_, ts1⟩, hPull, hFree⟩ := Library.bind_ok_inv hFree
  have ⟨hS1, hC1, hM1⟩ := tcpSockets_pull_reports_metaEq entriesLaw hPull
  obtain ⟨⟨b, _⟩, _, hFree⟩ := Library.bind_ok_inv hFree
  cases b with
  | true =>
    simp only at hFree
    obtain ⟨⟨es1, back⟩, hMut, hFree⟩ := Library.bind_ok_inv hFree
    obtain ⟨⟨o, gb⟩, hGet, hFree⟩ := Library.bind_ok_inv hFree
    have hBackEq : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es1 slot =
        ok (es1[slot]?, fun y => es1.set_opt slot y) := by
      unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
    have ⟨hO, hGb⟩ := Prod.mk.inj (Library.ok_inj (hGet.symm.trans hBackEq))
    subst hO; subst hGb
    obtain ⟨es1Ref, back1, hRef1, hMut1, hView1⟩ := entriesLaw ts1.entries
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut1.symm.trans hMut))
    cases hAt : es1Ref[slot]? with
    | none =>
      rw [hAt] at hFree; cases Library.ok_inj hFree
      refine ⟨hS1, hC1, fun es hRef => ?_⟩
      obtain ⟨es1', hRef1', hLen1, hAt1⟩ := hM1 es hRef
      obtain rfl := Library.ok_inj (hRef1.symm.trans hRef1')
      refine ⟨es1Ref.set_opt slot none, hView1 _ (by simp [Slice.length]),
        by simp [Slice.length, hLen1], fun i e e' h1 h2 => ?_⟩
      rw [slice_set_opt_none_getElem?] at h2
      have p := hAt1 i e e' h1 h2
      exact ⟨p.2.1, p.2.2, fun _ => p.1⟩
    | some eS =>
      rw [hAt] at hFree; cases Library.ok_inj hFree
      refine ⟨hS1, hC1, fun es hRef => ?_⟩
      obtain ⟨es1', hRef1', hLen1, hAt1⟩ := hM1 es hRef
      obtain rfl := Library.ok_inj (hRef1.symm.trans hRef1')
      have hiS : slot.val < es1Ref.val.length := (List.getElem?_eq_some_iff.mp hAt).1
      refine ⟨es1Ref.set_opt slot (some { eS with state := .Free }),
        hView1 _ (by simp [Slice.length]),
        by simp [Slice.length, hLen1], fun i e e' h1 h2 => ?_⟩
      by_cases hEq : i = slot
      · subst hEq
        have hSet := slice_set_opt_some_getElem?_self es1Ref i { eS with state := .Free } hiS
        cases Option.some.inj (hSet.symm.trans h2)
        have p := hAt1 i e eS h1 hAt
        exact ⟨p.2.1, p.2.2, fun hNe => (hNe rfl).elim⟩
      · have hSet := slice_set_opt_some_getElem?_ne es1Ref slot i { eS with state := .Free } (Ne.symm hEq)
        have p := hAt1 i e e' h1 (hSet.symm.trans h2)
        exact ⟨p.2.1, p.2.2, fun _ => p.1⟩
  | false =>
    simp only at hFree
    cases Library.ok_inj hFree
    refine ⟨hS1, hC1, fun es hRef => ?_⟩
    obtain ⟨es1, hRef1, hLen1, hAt1⟩ := hM1 es hRef
    exact ⟨es1, hRef1, hLen1, fun i e e' h1 h2 =>
      ⟨(hAt1 i e e' h1 h2).2.1, (hAt1 i e e' h1 h2).2.2, fun _ => (hAt1 i e e' h1 h2).1⟩⟩

private theorem tcpSockets_remove_invalidates_handle {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {slot : Usize}
    (hNz : h.tag ≠ 0#u64) (hSlot : slot = UScalar.cast .Usize h.row)
    (hRef0 : ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es ∧
      ∃ e, es[slot]? = some e)
    (hRem : sockets.tcp.TcpSockets.remove tcp ts slot = ok ts') :
    ts'.set = ts.set ∧
    ts'.count = core.num.Usize.saturating_sub ts.count 1#usize ∧
    sockets.tcp.TcpSockets.row_of tcp ts' h = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp ts' h = ok (.Err ()) ∧
    (∀ hOther res, hOther.row ≠ h.row →
      sockets.tcp.TcpSockets.row_of tcp ts hOther = ok res →
      sockets.tcp.TcpSockets.row_of tcp ts' hOther = ok res) := by
  unfold sockets.tcp.TcpSockets.remove at hRem
  pop hRem; pop hRem; pop hRem
  obtain ⟨ts1, hLeave, hRem⟩ := Library.bind_ok_inv hRem
  have ⟨hS1, hC1, hLSpec⟩ := tcpSockets_leave_slot_spec entriesLaw hLeave
  have ⟨hS2, hC2, hFSpec⟩ := tcpSockets_free_if_settled_slot_spec entriesLaw hRem
  obtain ⟨es, hRef, e, hAt⟩ := hRef0
  obtain ⟨es1, hRef1, hLen1, hAt1, hOther1⟩ := hLSpec es hRef
  obtain ⟨e1, hE1, hTag0, _, _⟩ := hAt1 e hAt
  obtain ⟨es2, hRef2, hLen2, hAt2⟩ := hFSpec es1 hRef1
  have hRowErr : sockets.tcp.TcpSockets.row_of tcp ts' h = ok (.Err ()) := by
    apply tcpSockets_row_of_err_of_ne hRef2
    intro e2 hE2; rw [← hSlot] at hE2
    have hTagEq := (hAt2 slot e1 e2 hE1 hE2).1
    rw [hTagEq, hTag0]; exact hNz.symm
  refine ⟨hS2.trans hS1, hC2.trans hC1, hRowErr, tcpSockets_status_err_of_row_of_err hRowErr, ?_⟩
  intro hOther res hNeRow hRowO
  unfold sockets.tcp.TcpSockets.row_of at hRowO ⊢
  simp only [lift, Std.bind_ok] at hRowO ⊢
  rw [hRef, Std.bind_ok] at hRowO
  rw [hRef2, Std.bind_ok]
  obtain ⟨o, hGet, hRowO⟩ := Library.bind_ok_inv hRowO
  have hGet' : es[UScalar.cast .Usize hOther.row]? = o := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at hGet
    exact Library.ok_inj hGet
  have hGet2 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es2
      (UScalar.cast .Usize hOther.row) = ok es2[UScalar.cast .Usize hOther.row]? := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice; rfl
  rw [hGet2, Std.bind_ok]
  have hNeSlot : UScalar.cast .Usize hOther.row ≠ slot := by
    rw [hSlot]; intro hEq; apply hNeRow
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val hEq
    rw [u32_cast_usize_val, u32_cast_usize_val] at hv
    exact hv
  cases o with
  | none =>
    have hGe : es.val.length ≤ (UScalar.cast .Usize hOther.row).val := List.getElem?_eq_none_iff.mp hGet'
    have hNone2 : es2[UScalar.cast .Usize hOther.row]? = none := by
      apply List.getElem?_eq_none
      have hL : es2.val.length = es.val.length := hLen2.trans hLen1
      omega
    rw [hNone2]; exact hRowO
  | some eO =>
    have hAt1O : es1[UScalar.cast .Usize hOther.row]? = some eO := (hOther1 _ hNeSlot).trans hGet'
    have hLt2 : (UScalar.cast .Usize hOther.row).val < es2.val.length := by
      have hL : es2.val.length = es.val.length := hLen2.trans hLen1
      rw [hL]; exact (List.getElem?_eq_some_iff.mp hGet').1
    have hE2 : es2[UScalar.cast .Usize hOther.row]? =
        some (es2.val[(UScalar.cast .Usize hOther.row).val]'hLt2) := by
      rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem hLt2
    rw [hE2]
    have hTagEq := (hAt2 _ eO (es2.val[(UScalar.cast .Usize hOther.row).val]'hLt2) hAt1O hE2).1
    dsimp only at hRowO ⊢; rw [hTagEq]; exact hRowO

theorem socketSet_remove_tcp_invalidates_handle
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {h : sockets.TcpHandle}
    (hNz : h.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_tcp tcp udp ss h = ok (.Ok (), ss')) :
    ss'.udp = ss.udp ∧ ss'.tcp.set = ss.tcp.set ∧
    ss'.tcp.count = core.num.Usize.saturating_sub ss.tcp.count 1#usize ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp h = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp ss'.tcp h = ok (.Err ()) ∧
    (∀ hOther res, hOther.row ≠ h.row →
      sockets.tcp.TcpSockets.row_of tcp ss.tcp hOther = ok res →
      sockets.tcp.TcpSockets.row_of tcp ss'.tcp hOther = ok res) := by
  unfold sockets.SocketSet.remove_tcp at hRem
  obtain ⟨r, hRow, hRem⟩ := Library.bind_ok_inv hRem
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hRem
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
    obtain ⟨ts', hRm, hRem⟩ := Library.bind_ok_inv hRem
    cases (Library.ok_pair_inj hRem).2
    obtain ⟨es, e, hRef, hSlot, hAt, _⟩ := tcpSockets_row_of_ok_iff.mp hRow
    have p := tcpSockets_remove_invalidates_handle entriesLaw hNz hSlot ⟨es, hRef, e, hAt⟩ hRm
    exact ⟨rfl, p⟩

theorem socketSet_release_tcp_invalidates_handle
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {h : sockets.TcpHandle}
    (hNz : h.tag ≠ 0#u64)
    (hRel : sockets.SocketSet.release_tcp tcp udp ss h = ok (.Ok (), ss')) :
    ss'.udp = ss.udp ∧ ss'.tcp.set = ss.tcp.set ∧
    ss'.tcp.count = core.num.Usize.saturating_sub ss.tcp.count 1#usize ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp h = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp ss'.tcp h = ok (.Err ()) := by
  unfold sockets.SocketSet.release_tcp at hRel
  obtain ⟨r, hRow, hRel⟩ := Library.bind_ok_inv hRel
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hRel
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRel
    obtain ⟨ts', hRelease, hRel⟩ := Library.bind_ok_inv hRel
    cases (Library.ok_pair_inj hRel).2
    obtain ⟨es, e, hRef, hSlot, hAt, _⟩ := tcpSockets_row_of_ok_iff.mp hRow
    unfold sockets.tcp.TcpSockets.release at hRelease
    obtain ⟨o, _, hRelease⟩ := Library.bind_ok_inv hRelease
    obtain ⟨⟨ts1, released⟩, hStep, hRelease⟩ := Library.bind_ok_inv hRelease
    have hSame1 : ts1.set = ss.tcp.set ∧ ts1.count = ss.tcp.count ∧ ts1.entries = ss.tcp.entries := by
      cases o with
      | none => cases Library.ok_inj hStep; exact ⟨rfl, rfl, rfl⟩
      | some _ => pop hStep; pop hStep; cases Library.ok_inj hStep; exact ⟨rfl, rfl, rfl⟩
    cases released with
    | true =>
      have ⟨hS, hC, hLSpec⟩ := tcpSockets_leave_slot_spec entriesLaw hRelease
      obtain ⟨es1, hRef1, _, hAt1, _⟩ := hLSpec es (hSame1.2.2.symm ▸ hRef)
      obtain ⟨e1, hE1, hTag0, _, _⟩ := hAt1 e hAt
      have hErr : sockets.tcp.TcpSockets.row_of tcp ts' h = ok (.Err ()) := by
        apply tcpSockets_row_of_err_of_ne hRef1
        intro e2 hE2; rw [← hSlot] at hE2
        cases Option.some.inj (hE1.symm.trans hE2); rw [hTag0]; exact hNz.symm
      exact ⟨rfl, hS.trans hSame1.1, hC.trans (by rw [hSame1.2.1]), hErr,
        tcpSockets_status_err_of_row_of_err hErr⟩
    | false =>
      have p := tcpSockets_remove_invalidates_handle entriesLaw hNz hSlot
        ⟨es, hSame1.2.2.symm ▸ hRef, e, hAt⟩ hRelease
      exact ⟨rfl, p.1.trans hSame1.1, p.2.1.trans (by rw [hSame1.2.1]), p.2.2.1, p.2.2.2.1⟩

end NetListenerHandles

#print axioms tcpSockets_listen_metaEq
#print axioms socketSet_remove_tcp_invalidates_handle
#print axioms socketSet_release_tcp_invalidates_handle

end StackGlue.Poll
