import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Timers.RowUnsent.ResolutionReport

/-! A failure notice without a matching TCP waiter keeps the same row
observations and records the notice in the joined history. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

private abbrev connRows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A callback raises the report flag only if it was already set or a row
matching the delivered token has reports enabled. Every such row has its
native waiter cleared and its report replaced in the same callback. -/
theorem failed_with_waiters
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    (now token : U64) (queue : HostQueueInv mem laws s log)
    {count : Usize} (countRead : (connRows (mem := mem)).count s.rows = ok count) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      next = { s with rows := next.rows, reports_owed := next.reports_owed } ∧
      (next.reports_owed = true ↔ s.reports_owed = true ∨
        ∃ i row, SlotSome mem s i row ∧ row.incarnation.wait_v6 = token ∧
          row.settings.reports = .On) ∧
      ∀ i row, SlotSome mem s i row →
        SlotSome mem next i (if row.incarnation.wait_v6 = token
          then TcpEffect.failedResolutionRow row else row) := by
  obtain ⟨next, run, frame, nextCount, owed, reads⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows s now token countRead
  refine ⟨next, run, frame, owed.trans ⟨?_, ?_⟩, ?_⟩
  · rintro (prior | ⟨i, inside, row, present, waiting, marked⟩)
    · exact Or.inl prior
    · have slot : SlotSome mem s i row := ⟨count, countRead, inside, present⟩
      cases flag : s.reports_owed with
      | true => exact Or.inl rfl
      | false =>
        cases setting : row.settings.reports with
        | Off =>
          have empty := queue.reports_owed_sound flag i row slot
          simp [TcpEffect.failedResolutionRow, setting, empty] at marked
        | On => exact Or.inr ⟨i, row, slot, waiting, setting⟩
  · rintro (prior | ⟨i, row, ⟨n, counted, inside, present⟩, waiting, setting⟩)
    · exact Or.inl prior
    · have size := Library.ok_inj (countRead.symm.trans counted)
      subst n
      exact Or.inr ⟨i, inside, row, present, waiting, by
        simp [TcpEffect.failedResolutionRow, setting]⟩
  · rintro i row ⟨n, counted, inside, present⟩
    have size := Library.ok_inj (countRead.symm.trans counted)
    subst n
    refine ⟨count, nextCount, inside, ?_⟩
    rw [reads, present, bind_ok, Option.map_some]

#print axioms failed_with_waiters

/-- The finite list of report recipients is exactly the set of present
records whose marker matches the delivered token and whose reports are on. -/
theorem failed_report_names {s : Tcp M Bf Rn Rw Ow} {count : Usize}
    (countRead : (connRows (mem := mem)).count s.rows = ok count) (token : U64) :
    ∃ names : List Nat, names.Nodup ∧ ∀ nm, nm ∈ names ↔
      ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧
        row.incarnation.wait_v6 = token ∧ row.settings.reports = .On := by
  classical
  let index (i : Fin count.val) : Usize := UScalar.ofNatCore i.val (i.isLt.trans count.hBounds)
  let eligible (i : Fin count.val) (row : conn.Conn Bf Rn) :=
    (connRows (mem := mem)).row s.rows (index i) = ok (some row) ∧
      row.incarnation.wait_v6 = token ∧ row.settings.reports = .On
  let recipient (i : Fin count.val) : Option Nat :=
    if found : ∃ row, eligible i row then some (slotRecordId (index i) (Classical.choose found))
    else none
  let names := ((List.finRange count.val).filterMap recipient).toFinset.toList
  refine ⟨names, Finset.nodup_toList _, ?_⟩
  intro nm
  simp only [names, Finset.mem_toList, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, found⟩
    unfold recipient at found
    split at found
    · rename_i existsRow
      obtain ⟨read, matched, reports⟩ := Classical.choose_spec existsRow
      have inside : (index i).val < count.val := by
        simpa only [index, UScalar.ofNatCore_val_eq] using i.isLt
      exact ⟨index i, Classical.choose existsRow, ⟨count, countRead, inside, read⟩,
        Option.some.inj found, matched, reports⟩
    · cases found
  · rintro ⟨i, row, ⟨n, counted, inside, read⟩, rfl, matched, reports⟩
    obtain rfl := Library.ok_inj (countRead.symm.trans counted)
    let bounded : Fin count.val := ⟨i.val, inside⟩
    have same : index bounded = i := UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _)
    have existsRow : ∃ r, eligible bounded r := ⟨row, by simpa only [eligible, same] using
      (show (connRows (mem := mem)).row s.rows i = ok (some row) ∧ _ ∧ _ from ⟨read, matched, reports⟩)⟩
    obtain ⟨otherRead, _, _⟩ := Classical.choose_spec existsRow
    rw [same] at otherRead
    have sameRow := Option.some.inj (Library.ok_inj (otherRead.symm.trans read))
    exact ⟨bounded, by simp only [recipient, dite_eq_left existsRow, same, sameRow]⟩

/-- The native callback preserves the set of occupied slots and writes
each matching waiter in place. -/
theorem failed_slots
    {s next : Tcp M Bf Rn Rw Ow} {token : U64}
    (rows : Machines.Storage.RowsLawful (connRows (mem := mem)))
    (sameCount : (connRows (mem := mem)).count next.rows =
      (connRows (mem := mem)).count s.rows)
    (reads : ∀ i, (connRows (mem := mem)).row next.rows i =
      (do
        let row ← (connRows (mem := mem)).row s.rows i
        ok (row.map (TcpEffect.failIfWaiting token)))) :
    ∀ i row, SlotSome mem next i row ↔
      ∃ before, SlotSome mem s i before ∧ row = TcpEffect.failIfWaiting token before := by
  intro i row
  constructor
  · rintro ⟨count, counted, inside, present⟩
    obtain ⟨slot, _, old, _⟩ := rows.1 s.rows i
    have after := reads i
    rw [present, old, bind_ok] at after
    cases slot with
    | none => cases Library.ok_inj after
    | some before =>
      exact ⟨before, ⟨count, sameCount.symm.trans counted, inside, old⟩,
        Option.some.inj (Library.ok_inj after)⟩
  · rintro ⟨before, ⟨count, counted, inside, old⟩, rfl⟩
    exact ⟨count, sameCount.trans counted, inside, by rw [reads, old, bind_ok, Option.map_some]⟩

/-- Each row's pending flag still describes its report slots after
a delivered failure, including rows left untouched by the callback. -/
theorem failed_report_slots
    {s next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {token : U64}
    (queue : HostQueueInv mem laws s log)
    (slots : ∀ i row, SlotSome mem next i row ↔
      ∃ before, SlotSome mem s i before ∧ row = TcpEffect.failIfWaiting token before) :
    ∀ i row, SlotSome mem next i row →
      (row.reports.pending = true ↔ rowPendingReports row ≠ []) := by
  obtain ⟨_, _, _, sound, _⟩ := queue.pending_reports_match
  intro i row present
  obtain ⟨before, old, rfl⟩ := (slots i row).mp present
  by_cases waiting : before.incarnation.wait_v6 = token
  · simpa [TcpEffect.failIfWaiting, waiting] using
      TcpLayerTopTimersRowUnsentCond.resolution_report_pending before (sound i before old)
  · simpa [TcpEffect.failIfWaiting, waiting] using sound i before old

private noncomputable def rowByName (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (nm : Nat) : Option (conn.Conn Bf Rn) := by
  classical
  exact if found : ∃ row i, SlotSome mem s i row ∧ slotRecordId i row = nm
    then some (Classical.choose found) else none

private theorem rowByName_some {s : Tcp M Bf Rn Rw Ow} {nm : Nat} {row : conn.Conn Bf Rn} :
    rowByName mem s nm = some row ↔ ∃ i, SlotSome mem s i row ∧ slotRecordId i row = nm := by
  unfold rowByName
  split
  · rename_i found
    constructor
    · intro same
      rw [← Option.some.inj same]
      exact Classical.choose_spec found
    · rintro ⟨i, old, id⟩
      obtain ⟨j, seen, oldId⟩ := Classical.choose_spec found
      have sameSlot := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (oldId.trans id.symm)
      subst j
      obtain ⟨_, _, _, lhs⟩ := seen
      obtain ⟨_, _, _, rhs⟩ := old
      exact congrArg some (Option.some.inj (Library.ok_inj (lhs.symm.trans rhs)))
  · rename_i absent
    constructor
    · intro eq
      cases eq
    · rintro ⟨i, seen, id⟩
      exact (absent ⟨row, i, seen, id⟩).elim

/-- A failure notice updates the pending report queue for exactly the
report-enabled connection records that held its token. -/
theorem failed_report_queue
    {s next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {token : U64} {count : Usize}
    (countRead : (connRows (mem := mem)).count s.rows = ok count)
    (queue : HostQueueInv mem laws s log)
    (slots : ∀ i row, SlotSome mem next i row ↔
      ∃ before, SlotSome mem s i before ∧ row = TcpEffect.failIfWaiting token before) :
    ∃ pending names, pendingReports log = some pending ∧ names.Nodup ∧
      (∀ nm, nm ∈ names ↔ ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧
        row.incarnation.wait_v6 = token ∧ row.settings.reports = .On) ∧
      (TcpLayerTopTimersRowUnsentCond.recordResolutionReports pending names).Nodup ∧
      ∀ nm report, (nm, report) ∈ TcpLayerTopTimersRowUnsentCond.recordResolutionReports pending names ↔
        ∃ i row, SlotSome mem next i row ∧ slotRecordId i row = nm ∧ report ∈ rowPendingReports row := by
  obtain ⟨pending, old, noDup, _, members⟩ := queue.pending_reports_match
  obtain ⟨names, distinct, reported⟩ := failed_report_names countRead token
  have before nm report : (nm, report) ∈ pending ↔
      report ∈ (rowByName mem s nm).toList.flatMap rowPendingReports := by
    rw [members, List.mem_flatMap]
    constructor
    · rintro ⟨i, row, found, id, member⟩
      exact ⟨row, by simpa using (rowByName_some.mpr ⟨i, found, id⟩), member⟩
    · rintro ⟨row, found, member⟩
      obtain ⟨i, seen, id⟩ := rowByName_some.mp (by simpa using found)
      exact ⟨i, row, seen, id, member⟩
  have enabled (nm : Nat) (memName : nm ∈ names) : ∃ row, rowByName mem s nm = some row ∧ row.settings.reports = .On := by
    obtain ⟨i, row, seen, id, _, on⟩ := (reported nm).mp memName
    exact ⟨row, rowByName_some.mpr ⟨i, seen, id⟩, on⟩
  obtain ⟨noDup', changed⟩ := TcpLayerTopTimersRowUnsentCond.resolution_report_batch
    names pending (rowByName mem s) distinct noDup before enabled
  have sameId (i : Usize) (row : conn.Conn Bf Rn) :
      slotRecordId i (TcpEffect.failIfWaiting token row) = slotRecordId i row := by
    unfold TcpEffect.failIfWaiting
    split <;> rfl
  have sameReports {nm : Nat} {row : conn.Conn Bf Rn} (seen : rowByName mem s nm = some row) :
      rowPendingReports (if nm ∈ names then TcpEffect.failedResolutionRow row else row) =
      rowPendingReports (TcpEffect.failIfWaiting token row) := by
    obtain ⟨i, slot, id⟩ := rowByName_some.mp seen
    have reports : nm ∈ names ↔ row.incarnation.wait_v6 = token ∧ row.settings.reports = .On := by
      constructor
      · intro listed
        obtain ⟨j, marked, seen', id', matched, enabled⟩ := (reported nm).mp listed
        obtain rfl := Option.some.inj (seen.symm.trans (rowByName_some.mpr ⟨j, seen', id'⟩))
        exact ⟨matched, enabled⟩
      · exact fun ⟨matched, enabled⟩ => (reported nm).mpr ⟨i, row, slot, id, matched, enabled⟩
    by_cases matched : row.incarnation.wait_v6 = token
    · cases setting : row.settings.reports with
      | On =>
        have listed := reports.mpr ⟨matched, setting⟩
        simp [TcpEffect.failIfWaiting, matched, listed]
      | Off =>
        have absent : nm ∉ names := by
          intro listed
          have on := (reports.mp listed).2
          rw [setting] at on
          cases on
        simp [TcpEffect.failIfWaiting, matched, absent,
          TcpLayerTopTimersRowUnsentCond.resolution_report_off row setting]
    · have absent : nm ∉ names := fun listed => matched (reports.mp listed).1
      simp [TcpEffect.failIfWaiting, matched, absent]
  refine ⟨pending, names, old, distinct, reported, noDup', fun nm report => (changed nm report).trans ?_⟩
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨row, seen, member⟩
    obtain ⟨i, slot, id⟩ := rowByName_some.mp (by simpa using seen)
    exact ⟨i, TcpEffect.failIfWaiting token row, (slots i _).mpr ⟨row, slot, rfl⟩,
      (sameId i row).trans id, sameReports (by simpa using seen) ▸ member⟩
  · rintro ⟨i, changed, held, id, member⟩
    obtain ⟨row, slot, rfl⟩ := (slots i changed).mp held
    have seen := rowByName_some.mpr ⟨i, slot, (sameId i row).symm.trans id⟩
    exact ⟨row, by simpa using seen, (sameReports seen).symm ▸ member⟩

/-- Installing the debts from a local failure preserves the other host
queues and the existing deferral records. -/
theorem failed_host_queue
    {s next : Tcp M Bf Rn Rw Ow} {log afterLog : List (CallsEv Msg)} {token : U64}
    (before : HostQueueInv mem laws s log)
    (frame : next = { s with rows := next.rows, reports_owed := next.reports_owed })
    (slots : ∀ i row, SlotSome mem next i row ↔
      ∃ old, SlotSome mem s i old ∧ row = TcpEffect.failIfWaiting token old)
    (owed : owedState afterLog = owedState log)
    (deferrals : ∀ t nm, CallsEv.deferred t nm ∈ log → CallsEv.deferred t nm ∈ afterLog)
    (reportFlag : next.reports_owed = true ↔ s.reports_owed = true ∨
      ∃ i row, SlotSome mem s i row ∧ row.incarnation.wait_v6 = token ∧
        (TcpEffect.failedResolutionRow row).reports.pending = true)
    (reports : ∃ pending, pendingReports afterLog = some pending ∧ pending.Nodup ∧
      ∀ nm report, (nm, report) ∈ pending ↔
        ∃ i row, SlotSome mem next i row ∧ slotRecordId i row = nm ∧ report ∈ rowPendingReports row) :
    HostQueueInv mem laws next afterLog := by
  have unchanged {i : Usize} (r : conn.Conn Bf Rn) :
      let out := TcpEffect.failIfWaiting token r
      out.reset = r.reset ∧ out.state = r.state ∧ out.cold_mask = r.cold_mask ∧
      out.retrans = r.retrans ∧ out.timers = r.timers ∧ slotRecordId i out = slotRecordId i r ∧
        out.tw_at_far = r.tw_at_far := by
    unfold TcpEffect.failIfWaiting
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨pending, pendingRead, distinct, members⟩ := reports
  refine {
    owed_match := ?_
    deferred_rows_sync := ?_
    deferred_row_logged := ?_
    deferred_tw_live := ?_
    deferred_owed_imp := ?_
    deferred_mask_bits := ?_
    deferred_at_far := ?_
    reports_owed_sound := ?_
    advice_owed_sound := ?_
    pending_reports_match := ⟨pending, pendingRead, distinct, failed_report_slots before slots, members⟩ }
  · obtain ⟨state, read, lengthRead, ring, noDup, aborts, resetBack⟩ := before.owed_match
    refine ⟨state, owed.trans read, ?_, ?_, noDup, ?_, ?_⟩
    · rw [frame]; exact lengthRead
    · intro k within
      rw [frame] at within ⊢
      exact ring k within
    · intro nm entry queued
      obtain ⟨i, row, ends, seqNo, tos, hop, tsP, tsV, tsE, slot, id, reset, entryMatch⟩ :=
        aborts nm entry queued
      let out := TcpEffect.failIfWaiting token row
      have shape := unchanged (i := i) row
      exact ⟨i, out, ends, seqNo, tos, hop, tsP, tsV, tsE, (slots i out).mpr ⟨row, slot, rfl⟩,
        shape.2.2.2.2.2.1.trans id, shape.1.trans reset, entryMatch⟩
    · intro i row ends seqNo tos hop tsP tsV tsE present reset
      obtain ⟨old, slot, rfl⟩ := (slots i row).mp present
      have shape := unchanged (i := i) old
      rw [shape.2.2.2.2.2.1]
      exact resetBack i old ends seqNo tos hop tsP tsV tsE slot (shape.1.symm.trans reset)
  · rintro ⟨i, row, present, live, deferred⟩
    obtain ⟨old, slot, rfl⟩ := (slots i row).mp present
    obtain ⟨_, state, cold, _, _, _, _⟩ := unchanged (i := i) old
    rw [frame]
    exact before.deferred_rows_sync ⟨i, old, slot, state ▸ live, cold ▸ deferred⟩
  · intro i row present live deferred
    obtain ⟨old, slot, rfl⟩ := (slots i row).mp present
    obtain ⟨_, state, cold, _, _, id, _⟩ := unchanged (i := i) old
    rw [id, frame]
    exact deferrals _ _ (before.deferred_row_logged i old slot (state ▸ live) (cold ▸ deferred))
  · intro i row present live deferred
    obtain ⟨old, slot, rfl⟩ := (slots i row).mp present
    obtain ⟨_, state, cold, _, timers, _, far⟩ := unchanged (i := i) old
    rw [frame]
    have fact := before.deferred_tw_live i old slot (state ▸ live) (cold ▸ deferred)
    simpa only [DeferredTwLive, state, timers, far] using fact
  · rw [frame]; exact before.deferred_owed_imp
  · rw [frame]; exact before.deferred_mask_bits
  · rw [frame]; exact before.deferred_at_far
  · intro off i row present
    obtain ⟨old, slot, rfl⟩ := (slots i row).mp present
    have priorOff : s.reports_owed = false := by
      cases prior : s.reports_owed
      · rfl
      · have on := reportFlag.mpr (Or.inl prior)
        rw [off] at on
        cases on
    by_cases matched : old.incarnation.wait_v6 = token
    · change (TcpEffect.failIfWaiting token old).reports.pending = false
      simp only [TcpEffect.failIfWaiting, matched, ↓reduceIte]
      cases pending : (TcpEffect.failedResolutionRow old).reports.pending
      · rfl
      · have on := reportFlag.mpr (Or.inr ⟨i, old, slot, matched, pending⟩)
        rw [off] at on
        cases on
    · simpa only [TcpEffect.failIfWaiting, ite_eq_right matched] using before.reports_owed_sound priorOff i old slot
  · intro off i row present
    obtain ⟨old, slot, rfl⟩ := (slots i row).mp present
    have retrans := (unchanged (i := i) old).2.2.2.1
    rw [retrans]
    rw [frame] at off
    exact before.advice_owed_sound off i old slot

/-- Read the report debts produced by the actual TCP failure callback.
The name list comes from the retained token on each affected native row. -/
theorem failed_v6_report_callback
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {count : Usize}
    (now token : U64) (countRead : (connRows (mem := mem)).count s.rows = ok count)
    (queue : HostQueueInv mem laws s log) :
    ∃ next pending names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      (∀ i row, SlotSome mem next i row ↔
        ∃ before, SlotSome mem s i before ∧ row = TcpEffect.failIfWaiting token before) ∧
      pendingReports log = some pending ∧ names.Nodup ∧
      (∀ nm, nm ∈ names ↔ ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧
        row.incarnation.wait_v6 = token ∧ row.settings.reports = .On) ∧
      let reports := TcpLayerTopTimersRowUnsentCond.recordResolutionReports pending names
      reports.Nodup ∧
      (∀ i row, SlotSome mem next i row →
        (row.reports.pending = true ↔ rowPendingReports row ≠ [])) ∧
      (∀ nm report, (nm, report) ∈ reports ↔
        ∃ i row, SlotSome mem next i row ∧ slotRecordId i row = nm ∧ report ∈ rowPendingReports row) ∧
      ∀ afterLog, owedState afterLog = owedState log →
        (∀ t nm, CallsEv.deferred t nm ∈ log → CallsEv.deferred t nm ∈ afterLog) →
        pendingReports afterLog = some reports → HostQueueInv mem laws next afterLog := by
  obtain ⟨next, run, frame, nextCount, owed, reads⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows s now token countRead
  have slots := failed_slots laws.rows (nextCount.trans countRead.symm) reads
  obtain ⟨pending, names, old, distinct, matched, noDup, after⟩ := failed_report_queue countRead queue slots
  refine ⟨next, pending, names, run, slots, old, distinct, matched, noDup, failed_report_slots queue slots,
    after, fun afterLog keptOwed keptDeferrals reports => ?_⟩
  refine failed_host_queue queue frame slots keptOwed keptDeferrals (owed.trans ⟨?_, ?_⟩)
    ⟨_, reports, noDup, after⟩
  · rintro (prior | ⟨i, inside, row, read, waiting, report⟩)
    · exact Or.inl prior
    · exact Or.inr ⟨i, row, ⟨count, countRead, inside, read⟩, waiting, report⟩
  · rintro (prior | ⟨i, row, ⟨n, counted, inside, read⟩, waiting, report⟩)
    · exact Or.inl prior
    · obtain rfl := Library.ok_inj (countRead.symm.trans counted)
      exact Or.inr ⟨i, inside, row, read, waiting, report⟩

#print axioms failed_v6_report_callback

theorem failed_without_waiter_plus
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (now token : U64)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (noWaiter : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i =
      ok (some row) → row.incarnation.wait_v6 ≠ token) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next log (h ++ [.failed token.val]) := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := related.witness
  obtain ⟨count, countRead, _⟩ := rows.1.count_ok
  obtain ⟨next, failed, frame, nextCount, read⟩ :=
    TcpEffect.failed_v6_no_waiter mem laws.rows s now token countRead noWaiter
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem next s :=
    ⟨by rw [frame], nextCount.trans countRead.symm, read⟩
  obtain ⟨rel, rows', notBefore', due'⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
      observed related.toRel reads rows notBefore due
  have prior := rel.kept
  exact ⟨next, failed,
    { related with
      kept := ⟨prior.allowed,
        by simpa [tookBelow_append, tookBelow, tcpReading] using prior.below,
        by simpa [tookAbove_append, tookAbove] using prior.above,
        by simpa using prior.up,
        by simpa using prior.down⟩
      clock_inv := rel.clock_inv
      host_queue := rel.host_queue
      witness := ⟨cs, reads, rows', notBefore', due'⟩ }⟩

#print axioms failed_without_waiter_plus

end TcpLayerTopJoin
