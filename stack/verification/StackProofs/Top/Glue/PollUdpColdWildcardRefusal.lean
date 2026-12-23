import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend

/-! # Cold UDP wildcard public `send_slice` refusal staging and invariance

Separates all four public `sockets.udp_calls.UdpSockets.send_slice` refusal
returns (`InvalidHandle`, `Unaddressable`, `TooLarge`, `WouldBlock`) by staging
boundary (`PublicSendSliceRefusalStage`), proving that every refused call
preserves every row and non-row field of `us.udp`, preserves all socket
metadata fields, and preserves both `RetainedUdpBundleRel` and
`ColdWildcardAdmissionRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardRefusal

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
private abbrev uRowsRef (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Staging-boundary classification of a refused public `UdpSockets.send_slice`
call (`Err err`): separates `InvalidHandle` (before/after `row_of`),
`Unaddressable` (address/port check in `ends_of`; `Unaddressable` also when the
source is named and the stack does not hold it now), `TooLarge` (public
`payload{4,6}_max` check in `ends_of`, distinct from lower `Udp.pull`'s
`DoesNotFit`), and `WouldBlock` (full TX queue in `Queue.push`). -/
inductive PublicSendSliceRefusalStage (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us us' : UdpSocks) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (h : sockets.UdpHandle)
    (data : Slice U8) (to_ : sockets.udp.UdpTo) : sockets.udp.UdpSendError → Prop where
  | invalidHandleBeforeSlot
      (hRowErr : ∃ e, sockets.udp.UdpSockets.row_of udp us h = ok (.Err e))
      (hUnchanged : us' = us) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .InvalidHandle
  | invalidHandleMissingEntry {slot : Usize}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hNoEntry : ∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
        es.val[slot.val]? = none)
      (hEntriesSame : ∀ es es',
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        es' = es) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .InvalidHandle
  | invalidHandleMissingRow {slot : Usize}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hNoRow : (udpRowsOf udp).row us.udp.rows slot = ok none)
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .InvalidHandle
  | unaddressable {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsErr : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Err .Unaddressable))
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .Unaddressable
  | unheld {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {loc rem : addresses.Address} {sc : SourceCheck}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsOk : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Ok (loc, rem, sc)))
      (hNamed : sc ≠ .Unspecified)
      (hUnheld : UdpSourceUnheld st loc)
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .Unaddressable
  | tooLarge {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsErr : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Err .TooLarge))
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .TooLarge
  | wouldBlock {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {loc rem : addresses.Address} {sc : SourceCheck}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsOk : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Ok (loc, rem, sc)))
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .WouldBlock

/-- Every refused public `UdpSockets.send_slice` (`Err err`) leaves every row
and non-row field of `us.udp` identically preserved, preserves all socket
metadata fields, classifies the exact staging boundary (`InvalidHandle`,
`Unaddressable`, `TooLarge`, `WouldBlock`), and preserves both
`RetainedUdpBundleRel` and `ColdWildcardAdmissionRel`. -/
theorem coldWildcardAdmission_send_slice_refused
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {err : sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err err, us')) :
    (∀ j, (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
    (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
    us'.udp = { us.udp with rows := us'.udp.rows } ∧
    us'.set = us.set ∧ us'.count = us.count ∧
    us'.queue_entries = us.queue_entries ∧ us'.queue_bytes = us.queue_bytes ∧
    us'.payload4_max = us.payload4_max ∧ us'.payload6_max = us.payload6_max ∧
    PublicSendSliceRefusalStage udp us us' st handle data to_ err := by
  have clears : ∀ {slot : Usize} {entry : sockets.UdpEntry},
      UdpSplitEntryWritten udp us.entries us'.entries slot entry (udpEntryGivenUp entry) →
      ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX := by
    intro slot entry written es' read e' at_
    obtain ⟨new, readNew, now⟩ := written.now
    obtain rfl := Library.ok_inj (readNew.symm.trans read)
    obtain rfl := Option.some.inj (now.symm.trans at_)
    rfl
  cases udpSockets_send_slice_call storage.rows entriesLaw hSend with
  | invalidHandle stale =>
    exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .invalidHandleBeforeSlot ⟨_, stale⟩ rfl⟩
  | refused selected now entries frame =>
    have clear := clears entries
    refine ⟨fun _ => by rw [frame], by rw [frame], by rw [frame], by rw [frame], by rw [frame], by rw [frame],
      by rw [frame], by rw [frame], by rw [frame], ?_⟩
    cases now with
    | noRow _ missing => exact .invalidHandleMissingRow selected.selected missing clear
    | ends read refused =>
      obtain ⟨⟨_, _⟩, _, ends⟩ := Library.bind_ok_inv refused
      rcases ends_of_err_inv ends with rfl | rfl
      · exact .unaddressable selected.selected read selected.read refused clear
      · exact .tooLarge selected.selected read selected.read refused clear
    | unheld read found named unheld =>
      exact .unheld selected.selected read selected.read found named unheld clear
  | full selected read found _ _ mutRow entries frame =>
    have same_ := udpSplitRowsSame_of_back storage.rows mutRow
    exact ⟨fun j => by rw [frame]; exact same_.rows j, by rw [frame]; exact same_.count, by rw [frame],
      by rw [frame], by rw [frame], by rw [frame], by rw [frame], by rw [frame], by rw [frame],
      .wouldBlock selected.selected read selected.read found (clears entries)⟩

/-- Transfer `RetainedUdpBundleRel` across any refused `UdpSockets.send_slice`. -/
theorem retainedUdpBundleRel_of_send_slice_refused
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {err : sockets.udp.UdpSendError}
    (rel : RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n us.udp l h)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err err, us')) :
    RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n us'.udp l h ∧
    PublicSendSliceRefusalStage udp us us' st handle data to_ err := by
  obtain ⟨hRows, hCnt, hUdpEq, _, _, _, _, _, _, hStage⟩ :=
    coldWildcardAdmission_send_slice_refused storage entriesLaw hSend
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  have hSlots : Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us'.udp.rows =
      Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us.udp.rows :=
    udpSlotCount_replace (uRowsRef (udpMemOf udp)) b0.count (hCnt.trans b0.count)
      (fun j _ => by simp only [hRows j])
  have b' : RetainedUdpNormalBody (udpMemOf udp) (cfgWithLive c₀ q0.live) us'.udp q0.res
      (ups (projectUdpHistory h)) n tagged0 :=
    { config := by rw [hUdpEq]; exact b0.config,
      bootstrapMode := by rw [hUdpEq]; exact b0.bootstrapMode,
      ephemeral := by rw [hUdpEq]; exact b0.ephemeral,
      count := hCnt.trans b0.count,
      slots := hSlots.trans b0.slots,
      ports := fun p => by
        rw [b0.ports p]; constructor
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound⟩, rfl⟩,
      nodup := b0.nodup,
      apart := fun i j si sj hi hj hRi hRj => b0.apart i j si sj hi hj (hRows i ▸ hRi) (hRows j ▸ hRj),
      heldPorts := b0.heldPorts,
      errs := by rw [hUdpEq]; exact b0.errs,
      sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := ⟨b0.boot.mode, fun p => by
          rw [b0.boot.ports p]; constructor
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
        fun i sk hi hRi => b0.boot.acquiring i sk hi (hRows i ▸ hRi)⟩,
      agrees := b0.agrees, queueMap := b0.queueMap,
      heads := fun i sk hi hRi => b0.heads i sk hi (hRows i ▸ hRi),
      emptyRow := fun i hi hRi => b0.emptyRow i hi (hRows i ▸ hRi),
      fifo := fun i sk hi hRi => b0.fifo i sk hi (hRows i ▸ hRi),
      tailsReady := b0.tailsReady,
      tagPresent := fun e he => by
        obtain ⟨hi, sk, hSk⟩ := b0.tagPresent e he; exact ⟨hi, sk, (hRows e.1).trans hSk⟩,
      emptyReady := fun i sk hi hRi => b0.emptyReady i sk hi (hRows i ▸ hRi) }
  exact ⟨⟨q0, tagged0, ⟨st0.run, st0.kept, by rw [hUdpEq]; exact st0.notUnfit, b', st0.slotSound⟩⟩, hStage⟩

/-- Transfer `ColdWildcardAdmissionRel` across any refused `UdpSockets.send_slice`. -/
theorem coldWildcardAdmission_of_send_slice_refused
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {err : sockets.udp.UdpSendError}
    (rel : ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us.udp l h occ pos phase wcLog)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err err, us')) :
    ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us'.udp l h occ pos phase wcLog ∧
    PublicSendSliceRefusalStage udp us us' st handle data to_ err := by
  obtain ⟨hRows, hCnt, hUdpEq, _, _, _, _, _, _, hStage⟩ :=
    coldWildcardAdmission_send_slice_refused storage entriesLaw hSend
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  have hSlots : Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us'.udp.rows =
      Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us.udp.rows :=
    udpSlotCount_replace (uRowsRef (udpMemOf udp)) b0.count (hCnt.trans b0.count)
      (fun j _ => by simp only [hRows j])
  have b' : ColdWildcardBody (udpMemOf udp) (cfgWithLive c₀ q0.live) us'.udp q0.res
      (ups (projectUdpHistory h)) n tagged0 occ pos phase :=
    { slotLt := b0.slotLt,
      config := by rw [hUdpEq]; exact b0.config,
      bootstrapMode := by rw [hUdpEq]; exact b0.bootstrapMode,
      ephemeral := by rw [hUdpEq]; exact b0.ephemeral,
      count := hCnt.trans b0.count,
      slots := hSlots.trans b0.slots,
      ports := fun p => by
        rw [b0.ports p]; constructor
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound⟩, rfl⟩,
      nodup := b0.nodup,
      apart := fun i j si sj hi hj hRi hRj => b0.apart i j si sj hi hj (hRows i ▸ hRi) (hRows j ▸ hRj),
      heldPorts := b0.heldPorts,
      errs := by rw [hUdpEq]; exact b0.errs,
      sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := ⟨b0.boot.mode, fun p => by
          rw [b0.boot.ports p]; constructor
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
        fun i sk hi hRi => b0.boot.acquiring i sk hi (hRows i ▸ hRi)⟩,
      agrees := b0.agrees, queueMap := b0.queueMap,
      headsOther := fun i sk hi hNe hRi => b0.headsOther i sk hi hNe (hRows i ▸ hRi),
      headAtSlot := fun sk hRi => by
        have orig : (uRowsRef (udpMemOf udp)).row us.udp.rows occ.slot = ok (some sk) :=
          (hRows occ.slot).symm.trans hRi
        cases phase <;> exact b0.headAtSlot sk orig,
      emptyRow := fun i hi hRi => b0.emptyRow i hi (hRows i ▸ hRi),
      fifoOther := fun i sk hi hNe hRi => b0.fifoOther i sk hi hNe (hRows i ▸ hRi),
      fifoAtSlot := by
        obtain ⟨sk, hR, hAt⟩ := b0.fifoAtSlot
        refine ⟨sk, (hRows occ.slot).trans hR, ?_⟩
        cases phase with
        | unchecked | syncedHeld | pendingUnsentRefusal => exact hAt
        | prepared =>
          obtain ⟨position, chosen, empty, fallback, resolved, queue⟩ := hAt
          exact ⟨position, (congrArg Udp.chosen hUdpEq).trans chosen,
            (congrArg Udp.send_error hUdpEq).trans empty, fallback, resolved, queue⟩,
      tailsReady := b0.tailsReady,
      tagPresent := fun e he => by
        obtain ⟨hi, sk, hSk⟩ := b0.tagPresent e he; exact ⟨hi, sk, (hRows e.1).trans hSk⟩,
      emptyReady := fun i sk hi hRi => b0.emptyReady i sk hi (hRows i ▸ hRi) }
  exact ⟨⟨q0, tagged0, ⟨st0.run, st0.kept, by rw [hUdpEq]; exact st0.notUnfit, b', st0.slotSound⟩⟩, hStage⟩

end ColdWildcardRefusal

#print axioms coldWildcardAdmission_send_slice_refused
#print axioms retainedUdpBundleRel_of_send_slice_refused
#print axioms coldWildcardAdmission_of_send_slice_refused

end StackGlue.Poll
