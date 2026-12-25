import StackProofs.Effect.CountedUserTimeout
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedOps
import StackProofs.Top.Glue.PollPublicFullRangeApplicationsStorage
import FictionetStack.Groups.sockets_Endpoint
import FictionetStack.Groups.sockets_tcp_TcpSockets_options
import FictionetStack.Groups.sockets_tcp_TcpSockets_status

/-! # Core translated TCP socket-table handle, status, and options proofs

Foundational handle and entry-table metadata lemmas directly on the
Aeneas-translated `FictionetStack` TCP socket operations (`TcpSockets.row_of`,
`status`, `options`, `pull_reports`, `give_changed`, and `set_options`), plus
`SliceMutId` for both standard borrowed `&mut [TcpEntry]` and owned
`Vec<TcpEntry>` storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

section NetListenerHandlesCore

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- Roundtrip identity for unchanged `as_mut` writes: writing back the exact
slice returned by `as_mut` leaves the container equal to the original value.
Holds for both standard borrowed `&mut [T]` and owned `Vec<T>` storage. -/
def SliceMutId {X T : Type} (m : core.convert.AsMut X (Slice T)) : Prop :=
  ∀ x s back, core.convert.AsMut.as_mut m x = ok (s, back) → back s = x

theorem borrowTcpEntries_sliceMutId :
    SliceMutId borrowTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst := by
  intro x s back h
  change ok (x, fun y => y) = ok (s, back) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
  rfl

theorem vecTcpEntries_sliceMutId :
    SliceMutId vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
  fun v s back h => sliceKeeps_vec sockets.TcpEntry v s back h

theorem u32_val_lt_usize_bits (x : U32) : x.val < 2 ^ UScalarTy.Usize.numBits := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalarTy.numBits, h]; omega
  | inr h => simp [UScalarTy.numBits, h]; omega

theorem u32_cast_usize_val (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (u32_val_lt_usize_bits x)]

/-- Entry-table metadata preservation on `TcpSockets`: `as_ref` preserves slice
length and per-slot `(state, tag, generation)`. -/
def TcpEntriesMetaEq (tcp : sockets.TcpMemory TM TE B G C O) (ts ts' : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (i : Usize) (e e' : sockets.TcpEntry), es[i]? = some e → es'[i]? = some e' →
        e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation

theorem TcpEntriesMetaEq.refl (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) :
    TcpEntriesMetaEq tcp ts ts :=
  fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩

theorem TcpEntriesMetaEq.trans {tcp : sockets.TcpMemory TM TE B G C O} {a b c : TcpSocks}
    (h1 : TcpEntriesMetaEq tcp a b) (h2 : TcpEntriesMetaEq tcp b c) :
    TcpEntriesMetaEq tcp a c := by
  intro esA hRefA
  obtain ⟨esB, hRefB, hLen1, hAt1⟩ := h1 esA hRefA
  obtain ⟨esC, hRefC, hLen2, hAt2⟩ := h2 esB hRefB
  refine ⟨esC, hRefC, hLen2.trans hLen1, fun i eA eC hA hC => ?_⟩
  have hiB : i.val < esB.val.length := by
    have hiA : i.val < esA.val.length := (List.getElem?_eq_some_iff.mp hA).1
    have hL : esB.val.length = esA.val.length := hLen1
    omega
  have hB : esB[i]? = some (esB.val[i.val]'hiB) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem hiB
  have p1 := hAt1 i eA (esB.val[i.val]'hiB) hA hB
  have p2 := hAt2 i (esB.val[i.val]'hiB) eC hB hC
  exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.trans p1.2.2⟩

theorem list_set_opt_none {α : Type} (l : List α) (k : Nat) :
    l.set_opt k none = l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons hd tl ih => cases k <;> simp [List.set_opt, ih]

theorem slice_set_opt_none_getElem? {α : Type} (s : Slice α) (slot i : Usize) :
    (s.set_opt slot none)[i]? = s[i]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_none]

theorem slice_entries_meta_update {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts : TcpSocks} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    {slot : Usize} {f : sockets.TcpEntry → sockets.TcpEntry}
    (hMut : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries = ok (es, back))
    (hKeep : ∀ e, (f e).state = e.state ∧ (f e).tag = e.tag ∧ (f e).generation = e.generation) :
    let es' := match es[slot]? with
      | none => es.set_opt slot none
      | some e => es.set_opt slot (some (f e))
    TcpEntriesMetaEq tcp ts { ts with entries := back es' } := by
  intro es'
  obtain ⟨esRef, back0, hRef, hMut0, hView⟩ := entriesLaw ts.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut0.symm.trans hMut))
  intro es0 hRef0
  obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
  have hLen' : es'.length = esRef.length := by
    dsimp only [es']
    cases esRef[slot]? <;> simp [Slice.length]
  refine ⟨es', hView es' hLen', hLen', fun i e e' hg1 hg2 => ?_⟩
  cases hSlot : esRef[slot]? with
  | none =>
    dsimp only [es'] at hg2
    rw [hSlot, slice_set_opt_none_getElem?] at hg2
    cases Option.some.inj (hg1.symm.trans hg2)
    exact ⟨rfl, rfl, rfl⟩
  | some eS =>
    dsimp only [es'] at hg2
    rw [hSlot] at hg2
    by_cases hEq : i = slot
    · subst hEq
      have hi : i.val < esRef.val.length := (List.getElem?_eq_some_iff.mp hg1).1
      have hSame := Option.some.inj (hSlot.symm.trans hg1)
      subst hSame
      have hAt := slice_set_opt_some_getElem?_self esRef i (f eS) hi
      cases Option.some.inj (hAt.symm.trans hg2)
      exact hKeep eS
    · have hAt := slice_set_opt_some_getElem?_ne esRef slot i (f eS) (Ne.symm hEq)
      cases Option.some.inj (hg1.symm.trans (hAt.symm.trans hg2))
      exact ⟨rfl, rfl, rfl⟩

/-! ### `TcpSockets.row_of`, `status`, and `options` -/

theorem tcpSockets_row_of_ok_iff {tcp : sockets.TcpMemory TM TE B G C O}
    {ts : TcpSocks} {h : sockets.TcpHandle} {slot : Usize} :
    sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ↔
      ∃ es e,
        tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es ∧
        slot = UScalar.cast .Usize h.row ∧
        es[slot]? = some e ∧ e.tag = h.tag := by
  constructor
  · intro hr
    unfold sockets.tcp.TcpSockets.row_of at hr
    simp only [lift, Std.bind_ok] at hr
    obtain ⟨es, hRef, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨o, hGet, hr⟩ := Library.bind_ok_inv hr
    have hGet' : es[UScalar.cast .Usize h.row]? = o := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at hGet
      exact Library.ok_inj hGet
    cases o with
    | none => cases Library.ok_inj hr
    | some e =>
      dsimp only at hr
      split at hr
      · rename_i hTag
        cases core.result.Result.Ok.inj (Library.ok_inj hr)
        exact ⟨es, e, hRef, rfl, hGet', hTag⟩
      · cases Library.ok_inj hr
  · rintro ⟨es, e, hRef, rfl, hGet, hTag⟩
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, hRef]
    have hGet' : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es
        (UScalar.cast .Usize h.row) = ok (some e) := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
      simpa using congrArg Result.ok hGet
    rw [hGet', Std.bind_ok]
    simp [hTag]

theorem tcpSockets_row_of_err_of_ne {tcp : sockets.TcpMemory TM TE B G C O}
    {ts : TcpSocks} {h : sockets.TcpHandle} {es : Slice sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (hNe : ∀ e, es[UScalar.cast .Usize h.row]? = some e → e.tag ≠ h.tag) :
    sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ()) := by
  unfold sockets.tcp.TcpSockets.row_of
  simp only [lift, Std.bind_ok, hRef]
  have hGet' : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es
      (UScalar.cast .Usize h.row) = ok es[UScalar.cast .Usize h.row]? := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    rfl
  rw [hGet', Std.bind_ok]
  cases hAt : es[UScalar.cast .Usize h.row]? with
  | none => rfl
  | some e => simp [hNe e hAt]

theorem tcpSockets_row_of_of_entriesMetaEq {tcp : sockets.TcpMemory TM TE B G C O}
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {res}
    (hMeta : TcpEntriesMetaEq tcp ts ts')
    (hr : sockets.tcp.TcpSockets.row_of tcp ts h = ok res) :
    sockets.tcp.TcpSockets.row_of tcp ts' h = ok res := by
  unfold sockets.tcp.TcpSockets.row_of at hr ⊢
  simp only [lift, Std.bind_ok] at hr ⊢
  obtain ⟨es, hRef, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨es', hRef', hLen, hAt⟩ := hMeta es hRef
  rw [hRef', Std.bind_ok]
  obtain ⟨o, hGet, hr⟩ := Library.bind_ok_inv hr
  have hGet' : es[UScalar.cast .Usize h.row]? = o := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at hGet
    exact Library.ok_inj hGet
  have hGet2 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es'
      (UScalar.cast .Usize h.row) = ok es'[UScalar.cast .Usize h.row]? := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice; rfl
  rw [hGet2, Std.bind_ok]
  cases o with
  | none =>
    have hGe : es.val.length ≤ (UScalar.cast .Usize h.row).val :=
      List.getElem?_eq_none_iff.mp hGet'
    have hNone' : es'[UScalar.cast .Usize h.row]? = none := by
      apply List.getElem?_eq_none
      have hL : es'.val.length = es.val.length := hLen
      omega
    rw [hNone']; exact hr
  | some e =>
    have hLt : (UScalar.cast .Usize h.row).val < es'.val.length := by
      have hL : es'.val.length = es.val.length := hLen
      rw [hL]; exact (List.getElem?_eq_some_iff.mp hGet').1
    have he' : es'[UScalar.cast .Usize h.row]? = some (es'.val[(UScalar.cast .Usize h.row).val]'hLt) := by
      rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem hLt
    rw [he']
    have hTagEq := (hAt _ e (es'.val[(UScalar.cast .Usize h.row).val]'hLt) hGet' he').2.1
    dsimp only at hr ⊢
    rw [hTagEq]; exact hr

theorem tcpSockets_status_ok_spec {tcp : sockets.TcpMemory TM TE B G C O}
    {ts : TcpSocks} {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
    (hSt : sockets.tcp.TcpSockets.status tcp ts h = ok (.Ok st)) :
    ∃ slot, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      sockets.tcp.TcpSockets.status_at tcp ts slot = ok st := by
  unfold sockets.tcp.TcpSockets.status at hSt
  obtain ⟨r, hRow, hSt⟩ := Library.bind_ok_inv hSt
  cases r with
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSt
    obtain ⟨st', hAt, hSt⟩ := Library.bind_ok_inv hSt
    cases core.result.Result.Ok.inj (Library.ok_inj hSt)
    exact ⟨slot, hRow, hAt⟩
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hSt

theorem tcpSockets_status_err_of_row_of_err {tcp : sockets.TcpMemory TM TE B G C O}
    {ts : TcpSocks} {h : sockets.TcpHandle}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
    sockets.tcp.TcpSockets.status tcp ts h = ok (.Err ()) := by
  unfold sockets.tcp.TcpSockets.status
  rw [hRow, Std.bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `status` refuses only a handle the lookup refuses. -/
theorem tcpSockets_status_err_spec {tcp : sockets.TcpMemory TM TE B G C O}
    {ts : TcpSocks} {h : sockets.TcpHandle} {e : sockets.InvalidHandle}
    (hSt : sockets.tcp.TcpSockets.status tcp ts h = ok (.Err e)) :
    sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ()) := by
  unfold sockets.tcp.TcpSockets.status at hSt
  obtain ⟨r, hRow, hSt⟩ := Library.bind_ok_inv hSt
  cases r with
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSt
    obtain ⟨st', hAt, hSt⟩ := Library.bind_ok_inv hSt
    cases Library.ok_inj hSt
  | Err u => exact hRow

theorem tcpSockets_options_ok_spec {tcp : sockets.TcpMemory TM TE B G C O}
    {ts : TcpSocks} {h : sockets.TcpHandle} {opts : sockets.tcp.TcpOptions}
    (hOpts : sockets.tcp.TcpSockets.options tcp ts h = ok (.Ok opts)) :
    ∃ slot, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) := by
  unfold sockets.tcp.TcpSockets.options at hOpts
  obtain ⟨r, hRow, hOpts⟩ := Library.bind_ok_inv hOpts
  cases r with
  | Ok slot => exact ⟨slot, hRow⟩
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hOpts

/-! ### `pull_reports`, `give_changed`, and `set_options` entry-table preservation -/

private theorem tcpSockets_keep_report_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {nm rep}
    (h : sockets.tcp.TcpSockets.keep_report tcp ts nm rep = ok ts') :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ TcpEntriesMetaEq tcp ts ts' := by
  unfold sockets.tcp.TcpSockets.keep_report at h
  obtain ⟨⟨es, back⟩, hMut, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, gb⟩, hGet, h⟩ := Library.bind_ok_inv h
  have hBackEq : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es nm.row =
      ok (es[nm.row]?, fun y => es.set_opt nm.row y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  have ⟨hO, hGb⟩ := Prod.mk.inj (Library.ok_inj (hGet.symm.trans hBackEq))
  subst hO; subst hGb
  cases hAt : es[nm.row]? with
  | none =>
    rw [hAt] at h; cases Library.ok_inj h
    have hM := slice_entries_meta_update entriesLaw hMut (slot := nm.row) (f := id)
      (fun _ => ⟨rfl, rfl, rfl⟩)
    rw [hAt] at hM; exact ⟨rfl, rfl, hM⟩
  | some e =>
    rw [hAt] at h
    obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
    cases b with
    | false =>
      dsimp only at h
      cases Library.ok_inj h
      have hM := slice_entries_meta_update entriesLaw hMut (slot := nm.row) (f := id)
        (fun _ => ⟨rfl, rfl, rfl⟩)
      rw [hAt] at hM; exact ⟨rfl, rfl, hM⟩
    | true =>
      dsimp only at h
      cases rep with
      | Icmp _ _ _ =>
        obtain ⟨im, _, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        have hM := slice_entries_meta_update entriesLaw hMut (slot := nm.row)
          (f := fun x => { x with icmp := some im }) (fun _ => ⟨rfl, rfl, rfl⟩)
        rw [hAt] at hM; exact ⟨rfl, rfl, hM⟩
      | Abandoned octets =>
        obtain ⟨ab, _, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        have hM := slice_entries_meta_update entriesLaw hMut (slot := nm.row)
          (f := fun x => { x with abandoned := ab }) (fun _ => ⟨rfl, rfl, rfl⟩)
        rw [hAt] at hM; exact ⟨rfl, rfl, hM⟩
      | ClosedNormally | Aborted | Refused | UserTimeout | Closing | ExcessiveRetransmission | Urgent _ =>
        cases Library.ok_inj h
        have hM := slice_entries_meta_update entriesLaw hMut (slot := nm.row) (f := id)
          (fun _ => ⟨rfl, rfl, rfl⟩)
        rw [hAt] at hM; exact ⟨rfl, rfl, hM⟩

private theorem tcpSockets_pull_one_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {now : U64} {b : Bool}
    (h : sockets.tcp.TcpSockets.pull_one tcp ts now = ok (b, ts')) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ TcpEntriesMetaEq tcp ts ts' := by
  unfold sockets.tcp.TcpSockets.pull_one at h
  obtain ⟨⟨p, t⟩, _, h⟩ := Library.bind_ok_inv h
  cases p with
  | Taken | Nothing => cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl, .refl tcp ts⟩
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ => cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl, .refl tcp ts⟩
    | Report trr =>
      obtain ⟨ts1, hK, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      have ⟨hS, hC, hM⟩ := tcpSockets_keep_report_metaEq entriesLaw hK
      exact ⟨hS, hC, hM⟩

theorem tcpSockets_pull_reports_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {now : U64} {b : Bool}
    (h : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (b, ts')) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ TcpEntriesMetaEq tcp ts ts' := by
  have hLoop : ∀ (a c : TcpSocks),
      sockets.tcp.TcpSockets.keep_reports_loop tcp a now = ok c →
      c.set = a.set ∧ c.count = a.count ∧ TcpEntriesMetaEq tcp a c := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ a c, loop a = ok c →
        c.set = a.set ∧ c.count = a.count ∧ TcpEntriesMetaEq tcp a c)
    · exact Loop.answers_admissible1 _
    · intro loop ih a c hr
      obtain ⟨⟨more, mid⟩, h1, hr⟩ := Library.bind_ok_inv hr
      have ⟨hS1, hC1, hM1⟩ := tcpSockets_pull_one_metaEq entriesLaw h1
      cases more with
      | false => cases Library.ok_inj hr; exact ⟨hS1, hC1, hM1⟩
      | true =>
        have ⟨hS2, hC2, hM2⟩ := ih mid c hr
        exact ⟨hS2.trans hS1, hC2.trans hC1, hM1.trans hM2⟩
  unfold sockets.tcp.TcpSockets.pull_reports at h
  obtain ⟨⟨more, ts1⟩, h1, h⟩ := Library.bind_ok_inv h
  have ⟨hS1, hC1, hM1⟩ := tcpSockets_pull_one_metaEq entriesLaw h1
  cases more with
  | false =>
    cases (Library.ok_pair_inj h).2; exact ⟨hS1, hC1, hM1⟩
  | true =>
    obtain ⟨ts2, h2, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    have ⟨hS2, hC2, hM2⟩ := hLoop ts1 ts' h2
    exact ⟨hS2.trans hS1, hC2.trans hC1, hM1.trans hM2⟩

theorem tcpSockets_set_options_err_eq {tcp : sockets.TcpMemory TM TE B G C O}
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {opts : sockets.tcp.TcpOptions}
    {err : sockets.tcp.OptionsError}
    (hSet : sockets.tcp.TcpSockets.set_options tcp ts h opts = ok (.Err err, ts')) :
    ts' = ts := by
  unfold sockets.tcp.TcpSockets.set_options at hSet
  obtain ⟨r, _, hSet⟩ := Library.bind_ok_inv hSet
  cases r with
  | Err _ => cases (Library.ok_pair_inj hSet).2; rfl
  | Ok _ =>
    obtain ⟨⟨_, b⟩, _, hSet⟩ := Library.bind_ok_inv hSet
    cases b with
    | true => dsimp only at hSet; cases (Library.ok_pair_inj hSet).2; rfl
    | false =>
      dsimp only at hSet
      pop hSet; pop hSet; pop hSet; pop hSet; pop hSet; pop hSet; pop hSet
      obtain ⟨o2, _, hSet⟩ := Library.bind_ok_inv hSet
      cases o2 with
      | none => cases Library.ok_inj hSet
      | some _ => pop hSet; cases Library.ok_inj hSet

/-- Why `set_options` refused: the lookup refused the handle, or the hop limit asked for is 0. -/
theorem tcpSockets_set_options_err_spec {tcp : sockets.TcpMemory TM TE B G C O}
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {opts : sockets.tcp.TcpOptions}
    {err : sockets.tcp.OptionsError}
    (hSet : sockets.tcp.TcpSockets.set_options tcp ts h opts = ok (.Err err, ts')) :
    (err = .InvalidHandle ∧ sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) ∨
      (err = .InvalidOption ∧ opts.hop_limit = some 0#u8) := by
  unfold sockets.tcp.TcpSockets.set_options at hSet
  obtain ⟨r, hRow, hSet⟩ := Library.bind_ok_inv hSet
  cases r with
  | Err _ =>
    cases (Library.ok_pair_inj hSet).1
    exact .inl ⟨rfl, hRow⟩
  | Ok _ =>
    obtain ⟨⟨o, b⟩, hop, hSet⟩ := Library.bind_ok_inv hSet
    cases b with
    | true =>
      dsimp only at hSet
      cases (Library.ok_pair_inj hSet).1
      refine .inr ⟨rfl, ?_⟩
      cases limit : opts.hop_limit with
      | none => rw [limit] at hop; cases (Library.ok_pair_inj hop).2
      | some i =>
        rw [limit] at hop
        obtain ⟨b1, inner, hop⟩ := Library.bind_ok_inv hop
        cases (Library.ok_pair_inj hop).2
        split at inner
        · rfl
        · cases Library.ok_inj inner
    | false =>
      dsimp only at hSet
      pop hSet; pop hSet; pop hSet; pop hSet; pop hSet; pop hSet; pop hSet
      obtain ⟨o2, _, hSet⟩ := Library.bind_ok_inv hSet
      cases o2 with
      | none => cases Library.ok_inj hSet
      | some _ => pop hSet; cases Library.ok_inj hSet

theorem tcpSockets_give_changed_keeps_meta {tcp : sockets.TcpMemory TM TE B G C O}
    {ts ts' : TcpSocks} {nm old new}
    (h : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts') :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.entries = ts.entries := by
  have hGive : ∀ {a b : TcpSocks} {s},
      sockets.tcp.TcpSockets.give tcp a nm s = ok b →
      b.set = a.set ∧ b.count = a.count ∧ b.entries = a.entries := by
    intro a b s hg
    unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input at hg
    simp only [Std.bind_ok] at hg
    pop hg; cases Library.ok_inj hg; exact ⟨rfl, rfl, rfl⟩
  have hOpt : ∀ {a b : TcpSocks} {cond : Bool} {s},
      (if cond then sockets.tcp.TcpSockets.give tcp a nm s else ok a) = ok b →
      b.set = a.set ∧ b.count = a.count ∧ b.entries = a.entries := by
    intro a b cond s ho
    split at ho
    · exact hGive ho
    · cases Library.ok_inj ho; exact ⟨rfl, rfl, rfl⟩
  unfold sockets.tcp.TcpSockets.give_changed at h
  obtain ⟨same, _, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl⟩
  · unfold sockets.tcp.TcpSockets.give_each at h
    obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
    simp only [counted, Std.bind_ok] at h
    obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
    obtain ⟨s2, h2, h⟩ := Library.bind_ok_inv h
    obtain ⟨s3, h3, h⟩ := Library.bind_ok_inv h
    obtain ⟨b0, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s4, h4, h⟩ := Library.bind_ok_inv h
    obtain ⟨s5, h5, h⟩ := Library.bind_ok_inv h
    obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s6, h6, h⟩ := Library.bind_ok_inv h
    obtain ⟨s7, h7, h⟩ := Library.bind_ok_inv h
    have p1 := hOpt h1; have p2 := hOpt h2; have p3 := hOpt h3
    have p4 : s4.set = s3.set ∧ s4.count = s3.count ∧ s4.entries = s3.entries := by
      split at h4
      · cases Library.ok_inj h4; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h4
        exact hGive h4
    have p5 := hOpt h5
    have p6 : s6.set = s5.set ∧ s6.count = s5.count ∧ s6.entries = s5.entries := by
      split at h6
      · cases Library.ok_inj h6; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h6
        exact hGive h6
    have p7 := hOpt h7
    have p8 : ts'.set = s7.set ∧ ts'.count = s7.count ∧ ts'.entries = s7.entries := by
      split at h
      · obtain ⟨s8, h8a, h8b⟩ := Library.bind_ok_inv h
        have q1 := hGive h8a; have q2 := hGive h8b
        exact ⟨q2.1.trans q1.1, q2.2.1.trans q1.2.1, q2.2.2.trans q1.2.2⟩
      · cases Library.ok_inj h; exact ⟨rfl, rfl, rfl⟩
    exact ⟨p8.1.trans (p7.1.trans (p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))))),
      p8.2.1.trans (p7.2.1.trans (p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))))),
      p8.2.2.trans (p7.2.2.trans (p6.2.2.trans (p5.2.2.trans (p4.2.2.trans (p3.2.2.trans (p2.2.2.trans p1.2.2))))))⟩

theorem tcpSockets_set_options_metaEq {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {opts : sockets.tcp.TcpOptions} {res}
    (hSet : sockets.tcp.TcpSockets.set_options tcp ts h opts = ok (res, ts')) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ TcpEntriesMetaEq tcp ts ts' := by
  unfold sockets.tcp.TcpSockets.set_options at hSet
  obtain ⟨r, _, hSet⟩ := Library.bind_ok_inv hSet
  cases r with
  | Err _ => cases (Library.ok_pair_inj hSet).2; exact ⟨rfl, rfl, .refl tcp ts⟩
  | Ok slot =>
    obtain ⟨⟨o, b⟩, _, hSet⟩ := Library.bind_ok_inv hSet
    cases b with
    | true => dsimp only at hSet; cases (Library.ok_pair_inj hSet).2; exact ⟨rfl, rfl, .refl tcp ts⟩
    | false =>
      dsimp only at hSet
      pop hSet; obtain ⟨i, _, hSet⟩ := Library.bind_ok_inv hSet
      obtain ⟨i1, _, hSet⟩ := Library.bind_ok_inv hSet
      obtain ⟨i2, _, hSet⟩ := Library.bind_ok_inv hSet
      obtain ⟨⟨es, back⟩, hMut, hSet⟩ := Library.bind_ok_inv hSet
      obtain ⟨⟨o1, gb⟩, hGet, hSet⟩ := Library.bind_ok_inv hSet
      have hBackEq : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
          ok (es[slot]?, fun y => es.set_opt slot y) := by
        unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
      have ⟨hO, hGb⟩ := Prod.mk.inj (Library.ok_inj (hGet.symm.trans hBackEq))
      subst hO; subst hGb
      obtain ⟨t, ht, hSet⟩ := Library.bind_ok_inv hSet
      have hMid : TcpEntriesMetaEq tcp ts { ts with entries := t } := by
        have hM := slice_entries_meta_update entriesLaw hMut (slot := slot)
          (f := fun e => { e with settings :=
            { ack_delay_ms := i, timestamps := opts.timestamps, nagle := opts.nagle_enabled,
              hop_limit := o, tos := opts.tos, algorithm := opts.congestion_control,
              user_timeout_us := i1, keep_alive_ms := i2 } })
          (fun _ => ⟨rfl, rfl, rfl⟩)
        cases hAt : es[slot]? with
        | none => rw [hAt] at ht hM; cases Library.ok_inj ht; exact hM
        | some e => rw [hAt] at ht hM; cases Library.ok_inj ht; exact hM
      obtain ⟨o2, _, hSet⟩ := Library.bind_ok_inv hSet
      cases o2 with
      | none => cases (Library.ok_pair_inj hSet).2; exact ⟨rfl, rfl, hMid⟩
      | some _ =>
        obtain ⟨ts1, hG, hSet⟩ := Library.bind_ok_inv hSet
        cases (Library.ok_pair_inj hSet).2
        have ⟨hS, hC, hE⟩ := tcpSockets_give_changed_keeps_meta hG
        refine ⟨hS, hC, fun es0 hRef0 => ?_⟩
        obtain ⟨es', hRef', hLen, hAt⟩ := hMid es0 hRef0
        exact ⟨es', by rw [hE]; exact hRef', hLen, hAt⟩

end NetListenerHandlesCore

#print axioms borrowTcpEntries_sliceMutId
#print axioms vecTcpEntries_sliceMutId
#print axioms tcpSockets_status_ok_spec
#print axioms tcpSockets_options_ok_spec
#print axioms tcpSockets_set_options_err_eq
#print axioms tcpSockets_set_options_metaEq

end StackGlue.Poll
