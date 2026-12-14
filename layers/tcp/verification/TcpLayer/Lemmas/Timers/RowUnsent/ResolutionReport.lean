import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert

/-! An IPv6 resolution failure writes the selected TCP row's asynchronous
report slot. The pending host queue uses the same replacement rule. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

private abbrev unreachableReport : Report := .icmp true 1 3

/-- The local report consumes the terminal SEND refusal and uses the
ordinary report queue. The endpoint sees the lost send with no ICMP input. -/
theorem resolution_report_terminal
    (pending : List (Nat × Report)) (nm : Nat)
    (pair : Lookup.Pair AddressesRoutes.Address) (tx : Tx) (more : SendMore) :
    let ev : CallsEv Msg := .unsentSeg nm pair tx more .addressUnreachableReport
    ev.below = [.sendError .addressUnreachable6] ∧
    toHostLog [ev] = [.conn nm ⟨some pair, none, .entry (.sent tx more)⟩] ∧
    reportsStep pending ev = some (upsertReport pending nm unreachableReport) :=
  ⟨rfl, rfl, rfl⟩

theorem resolution_report_off {B E : Type} (row : conn.Conn B E)
    (off : row.settings.reports = .Off) :
    rowPendingReports (TcpEffect.failedResolutionRow row) = rowPendingReports row := by
  simp only [TcpEffect.failedResolutionRow, off]
  rfl

/-- The terminal refusal changes the global report flag only when the
selected row enables reports. Any previously pending report is already
covered by the host queue invariant. -/
theorem resolution_reports_owed
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (queue : HostQueueInv mem laws s log) (slot : SlotSome mem s i row) :
    (s.reports_owed || (TcpEffect.failedResolutionRow row).reports.pending) =
      match row.settings.reports with
      | .Off => s.reports_owed
      | .On => true := by
  cases setting : row.settings.reports with
  | Off =>
    have same : (TcpEffect.failedResolutionRow row).reports.pending = row.reports.pending := by
      simp only [TcpEffect.failedResolutionRow, setting]
    rw [same]
    cases owed : s.reports_owed with
    | false => simp [queue.reports_owed_sound owed i row slot]
    | true => simp
  | On => simp [TcpEffect.failedResolutionRow, setting]

/-- The new ICMPv6 report replaces the older one for this row. Pending
reports of other kinds and reports on other rows remain in the queue. -/
theorem resolution_report_on {B E : Type} (row : conn.Conn B E)
    (enabled : row.settings.reports = .On) {pending : List (Nat × Report)} {id : Nat}
    (nodup : pending.Nodup)
    (pendingRow : ∀ report, (id, report) ∈ pending ↔ report ∈ rowPendingReports row) :
    (upsertReport pending id unreachableReport).Nodup ∧
    ∀ n report, (n, report) ∈ upsertReport pending id unreachableReport ↔
      if n = id then report ∈ rowPendingReports (TcpEffect.failedResolutionRow row)
      else (n, report) ∈ pending := by
  have unique : ∀ r1 r2, (id, r1) ∈ pending → (id, r2) ∈ pending →
      (∃ v k c, r1 = .icmp v k c) → (∃ v k c, r2 = .icmp v k c) → r1 = r2 := by
    rintro _ _ one two ⟨v1, k1, c1, rfl⟩ ⟨v2, k2, c2, rfl⟩
    exact ((rowPendingReports_icmp row v1 k1 c1).mp ((pendingRow _).mp one)).2.trans
      ((rowPendingReports_icmp row v2 k2 c2).mp ((pendingRow _).mp two)).2.symm
  obtain ⟨noDup, member⟩ := upsertReport_icmp_spec pending id true 1 3 nodup unique
  refine ⟨noDup, fun n report => ?_⟩
  rw [member n report]
  by_cases here : n = id
  · subst n
    rw [ite_eq_left rfl, pendingRow report]
    have slot : rowPendingReports (TcpEffect.failedResolutionRow row) =
        rowPendingReports { row with reports.icmp := ⟨true, true, 1#u8, 3#u8⟩ } := by
      simp only [TcpEffect.failedResolutionRow, enabled, fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6]
      rfl
    rw [slot, rowPendingReports_replace_icmp row ⟨true, true, 1#u8, 3#u8⟩ rfl report]
    simp
  · rw [ite_eq_right here]
    simp [here]

/-- Updating the waiter preserves the correspondence between the row's
pending flag and its populated report slots. -/
theorem resolution_report_pending {B E : Type} (row : conn.Conn B E)
    (before : row.reports.pending = true ↔ rowPendingReports row ≠ []) :
    (TcpEffect.failedResolutionRow row).reports.pending = true ↔
      rowPendingReports (TcpEffect.failedResolutionRow row) ≠ [] := by
  cases setting : row.settings.reports with
  | Off =>
    have same : (TcpEffect.failedResolutionRow row).reports.pending = row.reports.pending := by
      simp only [TcpEffect.failedResolutionRow, setting]
    rw [same, resolution_report_off row setting]
    exact before
  | On =>
    have enabled : (TcpEffect.failedResolutionRow row).reports.pending = true := by
      simp only [TcpEffect.failedResolutionRow, setting]
    have member : unreachableReport ∈ rowPendingReports (TcpEffect.failedResolutionRow row) :=
      (rowPendingReports_icmp _ true 1 3).mpr (by
        simp [TcpEffect.failedResolutionRow, setting,
          fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6])
    exact ⟨fun _ empty => by simp [empty] at member, fun _ => enabled⟩

/-- Coalesce one local unreachable report for each record named by the
failure callback. -/
def recordResolutionReports (pending : List (Nat × Report)) (names : List Nat) :
    List (Nat × Report) :=
  names.foldl (fun reports nm => upsertReport reports nm unreachableReport) pending

/-- Coalescing the reported names agrees with the row report slots after the
failure. Other reports, including previously pending ICMP reports at a
different record, keep their membership. -/
theorem resolution_report_batch {B E : Type}
    (names : List Nat) (pending : List (Nat × Report))
    (rowAt : Nat → Option (conn.Conn B E))
    (distinct : names.Nodup) (nodup : pending.Nodup)
    (before : ∀ n r, (n, r) ∈ pending ↔
      r ∈ (rowAt n).toList.flatMap rowPendingReports)
    (enabled : ∀ n ∈ names, ∃ row, rowAt n = some row ∧ row.settings.reports = .On) :
    (recordResolutionReports pending names).Nodup ∧
    ∀ n r, (n, r) ∈ recordResolutionReports pending names ↔
      r ∈ (rowAt n).toList.flatMap (fun row =>
        rowPendingReports (if n ∈ names then TcpEffect.failedResolutionRow row else row)) := by
  induction names generalizing pending rowAt with
  | nil =>
    exact ⟨nodup, by simpa [recordResolutionReports] using before⟩
  | cons first rest ih =>
    obtain ⟨row, here, on⟩ := enabled first (by simp)
    have atFirst (r : Report) : (first, r) ∈ pending ↔ r ∈ rowPendingReports row := by
      simpa [here] using before first r
    obtain ⟨noDup, updated⟩ := resolution_report_on row on nodup atFirst
    let rowAt' := fun n => if n = first then some (TcpEffect.failedResolutionRow row) else rowAt n
    have observed n r : (n, r) ∈ upsertReport pending first unreachableReport ↔
        r ∈ (rowAt' n).toList.flatMap rowPendingReports := by
      by_cases same : n = first
      · simpa [rowAt', same] using updated n r
      · simpa [rowAt', same, before n r] using updated n r
    have enabledRest : ∀ n ∈ rest, ∃ row, rowAt' n = some row ∧ row.settings.reports = .On := by
      intro n mem
      have other : n ≠ first := fun same => (List.nodup_cons.mp distinct).1 (same ▸ mem)
      obtain ⟨prior, read, setting⟩ := enabled n (List.mem_cons_of_mem _ mem)
      exact ⟨prior, by simpa only [rowAt', ite_eq_right other] using read, setting⟩
    obtain ⟨noDup', final⟩ := ih _ rowAt' (List.nodup_cons.mp distinct).2 noDup observed enabledRest
    refine ⟨noDup', fun n r => (final n r).trans ?_⟩
    by_cases same : n = first
    · subst n
      have absent := (List.nodup_cons.mp distinct).1
      simp [rowAt', here, absent]
    · simp [rowAt', same]

/-- The report queue after recording a refused SEND matches the native
row table that stores the soft error on the selected connection. -/
theorem resolution_reports_match
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s after : Tcp M Bf Rn Rw Ow} {oldLog log : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (queue : HostQueueInv mem laws s oldLog)
    (reportsBefore : pendingReports log = pendingReports oldLog)
    (slot : SlotSome mem s i row)
    (marked : SlotSome mem after i (TcpEffect.failedResolutionRow row))
    (other : ∀ j r, j ≠ i → (SlotSome mem after j r ↔ SlotSome mem s j r))
    (pair : Lookup.Pair AddressesRoutes.Address) (tx : Tx) (more : SendMore) :
    let id := slotRecordId i row
    let reason := match row.settings.reports with
      | .Off => IpRefusal.refused .addressUnreachable6
      | .On => IpRefusal.addressUnreachableReport
    ∃ pending, pendingReports (log ++ [.unsentSeg id pair tx more reason]) = some pending ∧
      pending.Nodup ∧
      (∀ j r, SlotSome mem after j r →
        (r.reports.pending = true ↔ rowPendingReports r ≠ [])) ∧
      (∀ n report, (n, report) ∈ pending ↔
        ∃ j r, SlotSome mem after j r ∧ slotRecordId j r = n ∧ report ∈ rowPendingReports r) := by
  intro id reason
  obtain ⟨pending, read, distinct, sound, membership⟩ := queue.pending_reports_match
  have onlyRow {state : Tcp M Bf Rn Rw Ow} {r c : conn.Conn Bf Rn}
      (atRow : SlotSome mem state i r) (atConn : SlotSome mem state i c) : r = c :=
    by
      obtain ⟨_, _, _, lhs⟩ := atRow
      obtain ⟨_, _, _, rhs⟩ := atConn
      exact Option.some.inj (Library.ok_inj (lhs.symm.trans rhs))
  have atId (report : Report) : (id, report) ∈ pending ↔ report ∈ rowPendingReports row := by
    rw [membership]
    constructor
    · rintro ⟨j, r, held, identifies, inRow⟩
      have here : j = i := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff identifies
      subst j
      rwa [onlyRow held slot] at inRow
    · exact fun inRow => ⟨i, row, slot, rfl, inRow⟩
  let markedRow := TcpEffect.failedResolutionRow row
  have readMarked {r : conn.Conn Bf Rn} (held : SlotSome mem after i r) : r = markedRow :=
    onlyRow held marked
  have markedId : slotRecordId i markedRow = id := rfl
  let updated := match row.settings.reports with
    | .Off => pending
    | .On => upsertReport pending id unreachableReport
  have updatedRead : pendingReports (log ++ [.unsentSeg id pair tx more reason]) = some updated := by
    have before := reportsBefore.trans read
    unfold pendingReports at before ⊢
    rw [pendingReportsFrom_append, before]
    cases setting : row.settings.reports <;> simp [reason, updated, setting, pendingReportsFrom, reportsStep]
  have pendingSound := resolution_report_pending row (sound i row slot)
  have updatedMembers : updated.Nodup ∧ ∀ n report, (n, report) ∈ updated ↔
      if n = id then report ∈ rowPendingReports markedRow else (n, report) ∈ pending := by
    cases setting : row.settings.reports with
    | Off =>
      refine ⟨by simpa only [updated, setting] using distinct, fun n report => ?_⟩
      by_cases here : n = id
      · subst n
        simpa [updated, markedRow, setting, resolution_report_off row setting] using atId report
      · simp only [updated, setting, ite_eq_right here]
    | On =>
      simpa only [updated, setting] using resolution_report_on row setting distinct atId
  refine ⟨updated, updatedRead, updatedMembers.1, ?_, ?_⟩
  · intro j r held
    by_cases here : j = i
    · subst j
      rw [readMarked held]
      exact pendingSound
    · exact sound j r ((other j r here).mp held)
  · intro n report
    rw [updatedMembers.2]
    by_cases here : n = id
    · subst n
      rw [ite_eq_left rfl]
      constructor
      · exact fun inRow => ⟨i, markedRow, marked, markedId, inRow⟩
      · rintro ⟨j, r, held, identifies, inRow⟩
        have atSlot : j = i := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff identifies
        subst j
        rwa [readMarked held] at inRow
    · rw [ite_eq_right here, membership]
      constructor
      · rintro ⟨j, r, held, identifies, inRow⟩
        have away : j ≠ i := by
          intro same
          subst j
          rw [onlyRow held slot] at identifies
          exact here identifies.symm
        exact ⟨j, r, (other j r away).mpr held, identifies, inRow⟩
      · rintro ⟨j, r, held, identifies, inRow⟩
        have away : j ≠ i := by
          intro same
          subst j
          rw [readMarked held, markedId] at identifies
          exact here identifies.symm
        exact ⟨j, r, (other j r away).mp held, identifies, inRow⟩

/-- Refine the ordinary unsent outcome by recording the local report on the
same row, with the same lower refusal in the boundary history. -/
theorem resolution_reports_queue
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s after : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (pair : Lookup.Pair AddressesRoutes.Address) (tx : Tx) (more : SendMore)
    (queue : HostQueueInv mem laws s
      (log ++ [.unsentSeg (slotRecordId i row) pair tx more (.refused .addressUnreachable6)]))
    (slot : SlotSome mem s i row)
    (marked : SlotSome mem after i (TcpEffect.failedResolutionRow row))
    (other : ∀ j r, j ≠ i → (SlotSome mem after j r ↔ SlotSome mem s j r))
    (afterFields : after = { s with
      rows := after.rows
      reports_owed := s.reports_owed || (TcpEffect.failedResolutionRow row).reports.pending }) :
    HostQueueInv mem laws after (log ++ [.unsentSeg (slotRecordId i row) pair tx more
      (match row.settings.reports with
       | .Off => .refused .addressUnreachable6
       | .On => .addressUnreachableReport)]) := by
  let id := slotRecordId i row
  let old : CallsEv Msg := .unsentSeg id pair tx more (.refused .addressUnreachable6)
  let new : CallsEv Msg := .unsentSeg id pair tx more (match row.settings.reports with
    | .Off => .refused .addressUnreachable6
    | .On => .addressUnreachableReport)
  change HostQueueInv mem laws after (log ++ [new])
  have owedEqual : owedState (log ++ [new]) = owedState (log ++ [old]) := by
    unfold owedState
    rw [owedFrom_append, owedFrom_append]
    cases owedFrom OwedState.empty log <;> rfl
  have reportsEqual : pendingReports log = pendingReports (log ++ [old]) := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] log <;> rfl
  have fromOld {j r} (held : SlotSome mem s j r) :
      (j = i ∧ r = row) ∨ (j ≠ i ∧ SlotSome mem after j r) := by
    by_cases here : j = i
    · subst j
      obtain ⟨_, _, _, read⟩ := held
      obtain ⟨_, _, _, atRow⟩ := slot
      exact .inl ⟨rfl, Option.some.inj (Library.ok_inj (read.symm.trans atRow))⟩
    · exact .inr ⟨here, (other j r here).mpr held⟩
  have fromNew {j r} (held : SlotSome mem after j r) :
      (j = i ∧ r = TcpEffect.failedResolutionRow row) ∨ (j ≠ i ∧ SlotSome mem s j r) := by
    by_cases here : j = i
    · subst j
      obtain ⟨_, _, _, read⟩ := held
      obtain ⟨_, _, _, atRow⟩ := marked
      exact .inl ⟨rfl, Option.some.inj (Library.ok_inj (read.symm.trans atRow))⟩
    · exact .inr ⟨here, (other j r here).mp held⟩
  have defer {time n} (member : CallsEv.deferred time n ∈ log ++ [old]) :
      CallsEv.deferred time n ∈ log ++ [new] := by
    rcases List.mem_append.mp member with inLog | inOld
    · exact List.mem_append_left _ inLog
    · have equal := List.mem_singleton.mp inOld
      change CallsEv.deferred time n = CallsEv.unsentSeg id pair tx more _ at equal
      cases equal
  have owedLen : after.owed_len = s.owed_len := by
    have read := congrArg Tcp.owed_len afterFields
    exact read
  have owedStart : after.owed_start = s.owed_start := by
    have read := congrArg Tcp.owed_start afterFields
    exact read
  have owed : after.owed = s.owed := by
    have read := congrArg Tcp.owed afterFields
    exact read
  have mask : after.deferred_mask = s.deferred_mask := by
    have read := congrArg Tcp.deferred_mask afterFields
    exact read
  have time : after.deferred_at = s.deferred_at := by
    have read := congrArg Tcp.deferred_at afterFields
    exact read
  have reports : after.reports_owed = (s.reports_owed || (TcpEffect.failedResolutionRow row).reports.pending) :=
    congrArg Tcp.reports_owed afterFields
  have advice : after.advice_owed = s.advice_owed := by
    have read := congrArg Tcp.advice_owed afterFields
    exact read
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
    pending_reports_match := resolution_reports_match queue reportsEqual slot marked other pair tx more }
  · obtain ⟨pending, read, lengthRead, ring, nd, aborts, resetBack⟩ := queue.owed_match
    refine ⟨pending, owedEqual.trans read, ?_, ?_, nd, ?_, ?_⟩
    · simpa only [owedLen] using lengthRead
    · simpa only [owed, owedLen, owedStart] using ring
    · intro n item present
      obtain ⟨j, r, ends, sq, tos, hop, tp, tv, te, held, identifies, reset, itemMatch⟩ :=
        aborts n item present
      rcases fromOld held with ⟨here, same⟩ | ⟨_, otherHeld⟩
      · subst j
        subst r
        exact ⟨i, TcpEffect.failedResolutionRow row, ends, sq, tos, hop, tp, tv, te, marked,
          identifies, reset, itemMatch⟩
      · exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, otherHeld, identifies, reset, itemMatch⟩
    · intro j r ends sq tos hop tp tv te held reset
      rcases fromNew held with ⟨here, same⟩ | ⟨_, otherHeld⟩
      · subst j
        subst r
        exact resetBack i row ends sq tos hop tp tv te slot reset
      · exact resetBack j r ends sq tos hop tp tv te otherHeld reset
  · rintro ⟨j, r, held, live, bit⟩
    rw [mask]
    rcases fromNew held with ⟨here, same⟩ | ⟨_, otherHeld⟩
    · subst j
      subst r
      exact queue.deferred_rows_sync ⟨i, row, slot, live, bit⟩
    · exact queue.deferred_rows_sync ⟨j, r, otherHeld, live, bit⟩
  · intro j r held live bit
    rw [time]
    rcases fromNew held with ⟨here, same⟩ | ⟨_, otherHeld⟩
    · subst j
      subst r
      exact defer (queue.deferred_row_logged i row slot live bit)
    · exact defer (queue.deferred_row_logged j r otherHeld live bit)
  · intro j r held live bit
    rw [time]
    rcases fromNew held with ⟨here, same⟩ | ⟨_, otherHeld⟩
    · subst j
      subst r
      exact queue.deferred_tw_live i row slot live bit
    · exact queue.deferred_tw_live j r otherHeld live bit
  · simpa only [mask, owedLen] using queue.deferred_owed_imp
  · simpa only [mask] using queue.deferred_mask_bits
  · simpa only [mask, time] using queue.deferred_at_far
  · intro off j r held
    rw [reports, Bool.or_eq_false_iff] at off
    rcases fromNew held with ⟨here, same⟩ | ⟨_, otherHeld⟩
    · subst j
      subst r
      exact off.2
    · exact queue.reports_owed_sound off.1 j r otherHeld
  · intro off j r held
    rw [advice] at off
    rcases fromNew held with ⟨here, same⟩ | ⟨_, otherHeld⟩
    · subst j
      subst r
      exact queue.advice_owed_sound off i row slot
    · exact queue.advice_owed_sound off j r otherHeld

#print axioms resolution_reports_queue
#print axioms resolution_reports_match
#print axioms resolution_report_terminal
#print axioms resolution_reports_owed
#print axioms resolution_report_on
#print axioms resolution_report_off

end TcpLayerTopTimersRowUnsentCond
