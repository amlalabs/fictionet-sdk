import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_failed_v6_loop
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_waiting_for_v6
import StorageLaws
import Library

/-! # TCP reads a local resolution failure

The callback scans the connection rows. A matching row clears its waiter,
stores the IPv6 soft error and records an ICMP report when enabled. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

private abbrev connRows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
private abbrev failureLoop :=
  Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop mem

/-- The row update from the local IPv6 failure callback, with the same
report switch as the ordinary ICMP report. -/
def failedResolutionRow (row : conn.Conn B E) : conn.Conn B E :=
  let message := fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
  { row with
    changed := true
    incarnation := { row.incarnation with wait_v6 := 0#u128, soft_error := some message }
    reports := match row.settings.reports with
      | .Off => row.reports
      | .On => { row.reports with
          pending := true
          icmp := { active := true, ipv6 := true, kind := message.kind, code := message.code } } }

theorem conn_resolution_failed_v6_eq (row : conn.Conn B E) :
    icmp.Conn.resolution_failed_v6 mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (failedResolutionRow row) := by
  cases report : row.settings.reports <;>
    simp [icmp.Conn.resolution_failed_v6, icmp.Conn.report_icmp, failedResolutionRow, report]

/-- Apply the local failure only to a row waiting for the delivered token. -/
def failIfWaiting (token : U128) (row : conn.Conn B E) : conn.Conn B E :=
  if row.incarnation.wait_v6 = token then failedResolutionRow row else row

def failureOwesReport (t : U128) (rows : R) (i : Usize) : Prop :=
  ∃ row, (connRows mem).row rows i = ok (some row) ∧
    row.incarnation.wait_v6 = t ∧ (failedResolutionRow row).reports.pending = true

private theorem failureLoop_rows (rows : Machines.Storage.RowsLawful (connRows mem))
    (token : U128) (count : Usize) :
    ∀ (remaining : Nat) (start : Usize) (before : R) (owed : Bool),
      count.val - start.val = remaining →
      ∃ after reports, failureLoop mem before owed token count start = ok (after, reports) ∧
        (connRows mem).count after = (connRows mem).count before ∧
        (reports = true ↔ owed = true ∨ ∃ i, start.val ≤ i.val ∧ i.val < count.val ∧
          failureOwesReport mem token before i) ∧
        ∀ i, (connRows mem).row after i =
          if start.val ≤ i.val ∧ i.val < count.val then
            (do
              let old ← (connRows mem).row before i
              ok (old.map (failIfWaiting token)))
          else (connRows mem).row before i := by
  intro remaining
  induction remaining with
  | zero =>
    intro start before owed done
    have outside : ¬ start < count := by scalar_tac
    refine ⟨before, owed, ?_, rfl, ?_, fun i => ?_⟩
    · unfold failureLoop
      rw [Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop.eq_1,
        ite_eq_right outside]
    · have noRows : ¬ ∃ i : Usize, start.val ≤ i.val ∧ i.val < count.val ∧
          failureOwesReport mem token before i := by
        rintro ⟨i, afterStart, beforeEnd, _⟩
        omega
      simp [noRows]
    · rw [ite_eq_right (by omega)]
  | succ remaining ih =>
    intro start before owed left
    have inside : start < count := by scalar_tac
    obtain ⟨next, increment, nextValue⟩ := Library.ok_of_spec
      (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    obtain ⟨slot, back, read, edit⟩ := rows.1 before start
    let changed := slot.map (failIfWaiting token)
    let owedHere := owed || slot.any (fun row =>
      (row.incarnation.wait_v6 == token) && (failedResolutionRow row).reports.pending)
    have writeCount : (connRows mem).count (back changed) = (connRows mem).count before := by
      cases slot with
      | none => rw [show changed = none from rfl, rows.2.2.2 before start back edit]
      | some row => exact (rows.2.1 before start row back edit _).1
    have writeRows : ∀ i, (connRows mem).row (back changed) i =
        if i = start then ok changed else (connRows mem).row before i := by
      intro i
      cases slot with
      | none =>
        rw [show changed = none from rfl, rows.2.2.2 before start back edit]
        split
        · subst i; exact read
        · rfl
      | some row => exact (rows.2.1 before start row back edit _).2 i
    obtain ⟨after, reports, tail, tailCount, tailOwed, tailRows⟩ :=
      ih next (back changed) owedHere (by scalar_tac)
    refine ⟨after, reports, ?_, tailCount.trans writeCount, ?_, ?_⟩
    · unfold failureLoop at *
      rw [Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop.eq_1,
        ite_eq_left inside, edit, Std.bind_ok, Std.uncurry_apply_pair]
      cases slot with
      | none => simpa [changed, owedHere, increment, Std.bind_ok, Std.uncurry_apply_pair] using tail
      | some row =>
        by_cases matched : row.incarnation.wait_v6 = token
        · simpa [changed, owedHere, failIfWaiting, matched, conn_resolution_failed_v6_eq mem,
            increment, Std.bind_ok, Std.uncurry_apply_pair] using tail
        · have different : (row.incarnation.wait_v6 == token) = false := beq_eq_false_iff_ne.mpr matched
          simpa [changed, owedHere, failIfWaiting, matched, different,
            increment, Std.bind_ok, Std.uncurry_apply_pair] using tail
    · have current : owedHere = true ↔ owed = true ∨ failureOwesReport mem token before start := by
        rw [show owedHere = _ from rfl, Bool.or_eq_true]
        unfold failureOwesReport
        rw [read]
        cases slot <;> simp [Bool.and_eq_true]
      have tailRead : ∀ i, next.val ≤ i.val →
          (failureOwesReport mem token (back changed) i ↔ failureOwesReport mem token before i) := by
        intro i later
        have different : i ≠ start := by
          intro same
          subst i
          scalar_tac
        unfold failureOwesReport
        rw [writeRows, ite_eq_right different]
      rw [tailOwed, current]
      constructor
      · rintro ((already | hit) | ⟨i, later, beforeEnd, hit⟩)
        · exact Or.inl already
        · exact Or.inr ⟨start, le_rfl, inside, hit⟩
        · exact Or.inr ⟨i, by scalar_tac, beforeEnd, (tailRead i later).mp hit⟩
      · rintro (already | ⟨i, afterStart, beforeEnd, hit⟩)
        · exact Or.inl (Or.inl already)
        · by_cases here : i = start
          · subst i
            exact Or.inl (Or.inr hit)
          · have different : i.val ≠ start.val := fun equal => here (UScalar.eq_of_val_eq equal)
            have later : next.val ≤ i.val := by scalar_tac
            exact Or.inr ⟨i, later, beforeEnd, (tailRead i later).mpr hit⟩
    · intro i
      rw [tailRows, writeRows]
      by_cases here : i = start
      · subst i
        have notLater : ¬ (next.val ≤ start.val ∧ start.val < count.val) := by scalar_tac
        have current : start.val ≤ start.val ∧ start.val < count.val := ⟨le_rfl, inside⟩
        rw [ite_eq_right notLater, ite_eq_left rfl, ite_eq_left current, read, Std.bind_ok]
      · have different : i.val ≠ start.val := fun equal => here (UScalar.eq_of_val_eq equal)
        have within : (next.val ≤ i.val ∧ i.val < count.val) ↔
            (start.val ≤ i.val ∧ i.val < count.val) := by scalar_tac
        rw [ite_eq_right here]
        by_cases present : next.val ≤ i.val ∧ i.val < count.val
        · rw [ite_eq_left present, ite_eq_left (within.mp present)]
        · rw [ite_eq_right present, ite_eq_right (fun bound => present (within.mpr bound))]

/-- Token 0 names no resolution: a row that waits for none holds it, and the
callback leaves the host as it was. -/
theorem failed_v6_zero (s : Tcp M B E R O) (now : U64) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now 0#u128 = ok s := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
  rw [ite_eq_left rfl]

/-- A callback with a token that names a resolution reads the row count. -/
theorem failed_v6_count {s next : Tcp M B E R O} {now : U64} {token : U128} (names : token ≠ 0#u128)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token = ok next) :
    ∃ count, (connRows mem).count s.rows = ok count := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 at run
  rw [ite_eq_right names] at run
  obtain ⟨count, read, _⟩ := Library.bind_ok_inv run
  exact ⟨count, read⟩

/-- The callback reads and writes the rows and the report flag of the host, and
nothing else of it: a host that shares those two gets the same ones back. -/
theorem failed_v6_reads {s host next : Tcp M B E R O} {now : U64} {token : U128}
    (rows : host.rows = s.rows) (owed : host.reports_owed = s.reports_owed)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token = ok next) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem host now token =
      ok { host with rows := next.rows, reports_owed := next.reports_owed } := by
  by_cases zero : token = 0#u128
  · subst zero
    cases Library.ok_inj ((failed_v6_zero mem s now).symm.trans run)
    rw [failed_v6_zero, ← rows, ← owed]
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 at run ⊢
    rw [ite_eq_right zero] at run ⊢
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨after, reports⟩, loop, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rw [rows, owed, counted, Std.bind_ok, loop, Std.bind_ok]
    rfl

/-- The callback returns on a lawful TCP table and, for a token that names a
resolution (`failed_v6_zero` is the other one), changes exactly the connection
rows whose native waiter equals it. -/
theorem failed_v6_effect (rows : Machines.Storage.RowsLawful (connRows mem))
    (s : Tcp M B E R O) (now : U64) {token : U128} (names : token ≠ 0#u128) {count : Usize}
    (countRead : (connRows mem).count s.rows = ok count) :
    ∃ s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token = ok s' ∧
      s' = { s with rows := s'.rows, reports_owed := s'.reports_owed } ∧
      (connRows mem).count s'.rows = ok count ∧
      (s'.reports_owed = true ↔ s.reports_owed = true ∨
        ∃ i, i.val < count.val ∧ failureOwesReport mem token s.rows i) ∧
      ∀ i, (connRows mem).row s'.rows i =
        (do
          let row ← (connRows mem).row s.rows i
          ok (row.map (fun conn =>
            if conn.incarnation.wait_v6 = token then failedResolutionRow conn else conn))) := by
  obtain ⟨after, reports, result, sameCount, owed, read⟩ :=
    failureLoop_rows mem rows token count count.val 0#usize s.rows s.reports_owed (by simp)
  refine ⟨{ s with rows := after, reports_owed := reports }, ?_, rfl, sameCount.trans countRead, ?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
    unfold failureLoop at result
    rw [ite_eq_right names, countRead, Std.bind_ok, result, Std.bind_ok, Std.uncurry_apply_pair]
  · simpa using owed
  · intro i
    by_cases inside : i.val < count.val
    · have value := read i
      rw [ite_eq_left ⟨Nat.zero_le _, inside⟩] at value
      exact value
    · have outside := Nat.le_of_not_gt inside
      rw [rows.2.2.1 after count i (sameCount.trans countRead) outside,
        rows.2.2.1 s.rows count i countRead outside]
      simp only [Std.bind_ok, Option.map_none]

/-- With no row waiting for the notice, the scan preserves the complete
host except for an observationally identical row table. -/
theorem failed_v6_no_waiter (rows : Machines.Storage.RowsLawful (connRows mem))
    (s : Tcp M B E R O) (now : U64) (token : U128) {count : Usize}
    (countRead : (connRows mem).count s.rows = ok count)
    (noWaiter : ∀ i row, (connRows mem).row s.rows i = ok (some row) →
      row.incarnation.wait_v6 ≠ token) :
    ∃ next, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token = ok next ∧
      next = { s with rows := next.rows } ∧
      (connRows mem).count next.rows = ok count ∧
      ∀ i, (connRows mem).row next.rows i = (connRows mem).row s.rows i := by
  by_cases zero : token = 0#u128
  · subst zero
    exact ⟨s, failed_v6_zero mem s now, rfl, countRead, fun _ => rfl⟩
  obtain ⟨next, failed, frame, nextCount, owes, read⟩ :=
    failed_v6_effect mem rows s now zero countRead
  have owesIff : next.reports_owed = true ↔ s.reports_owed = true := owes.trans ⟨by
    rintro (prior | ⟨i, _, row, present, waited, _⟩)
    · exact prior
    · exact (noWaiter i row present waited).elim,
    Or.inl⟩
  have sameOwes : next.reports_owed = s.reports_owed := by
    cases nextOwes : next.reports_owed <;> cases priorOwes : s.reports_owed <;>
      simp [nextOwes, priorOwes] at owesIff ⊢
  refine ⟨next, failed, ?_, nextCount, fun i => ?_⟩
  · rw [frame, sameOwes]
  · obtain ⟨row, _, rowRead, _⟩ := rows.1 s.rows i
    rw [read, rowRead, bind_ok]
    cases row with
    | none => rfl
    | some row => simp only [Option.map_some, ite_eq_right (noWaiter i row rowRead)]

/-- Mark the selected connection and read back the same table with its
waiter set to the token that the lower layer returned. -/
theorem waiting_v6_row (rows : Machines.Storage.RowsLawful (connRows mem))
    (s : Tcp M B E R O) (token : U128) {slot : Usize} {row : conn.Conn B E}
    (selected : s.prepared = .Row slot)
    (present : (connRows mem).row s.rows slot = ok (some row)) :
    ∃ next,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token =
        ok next ∧
      next = { s with rows := next.rows } ∧
      (connRows mem).count next.rows = (connRows mem).count s.rows ∧
      ∀ i, (connRows mem).row next.rows i =
        if i = slot then ok (some { row with incarnation.wait_v6 := token })
        else (connRows mem).row s.rows i := by
  obtain ⟨old, back, read, edit⟩ := rows.1 s.rows slot
  obtain rfl := Library.ok_inj (present.symm.trans read)
  have wrote := rows.2.1 s.rows slot row back edit { row with incarnation.wait_v6 := token }
  refine ⟨{ s with rows := back (some { row with incarnation.wait_v6 := token }) },
    ?_, rfl, wrote.1, wrote.2⟩
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
  rw [selected]
  simp only [edit, Std.bind_ok, Std.uncurry_apply_pair]

/-- An owed reset carries no mark. -/
theorem waiting_v6_reset {s : Tcp M B E R O} (selected : s.prepared = .Reset) (token : U128) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok s := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
  rw [selected]

/-- The mark is written into the row chosen, if there is one, and nowhere else. -/
theorem waiting_v6_effect {s next : Tcp M B E R O} {token : U128}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok next) :
    next = s ∨ ∃ slot row back, (connRows mem).row_mut s.rows slot = ok (row, back) ∧
      next = { s with rows := back (row.map fun conn => { conn with incarnation.wait_v6 := token }) } := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 at run
  split at run
  · exact .inl (Library.ok_inj run).symm
  · exact .inl (Library.ok_inj run).symm
  · obtain ⟨⟨row, back⟩, select, run⟩ := Library.bind_ok_inv run
    refine .inr ⟨_, row, back, select, ?_⟩
    cases row <;> exact (Library.ok_inj run).symm

end TcpEffect
