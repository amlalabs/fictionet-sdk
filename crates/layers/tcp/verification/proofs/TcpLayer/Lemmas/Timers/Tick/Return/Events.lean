import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen

/-! # Phase 4 (`TcpLayerTopTimersTickReturnEvents`): the call events of an R2 return

The entries an R2 return logs (`TcpLayerTopTimersTickReturnEnded.retAll`) become call events
through `TcpLayerTopTimersTickCloseLog.closeEv`: the R1 report is queued for the application,
the negative advice goes to IP, the expiry and the deletion are the record's own host events.

* `pendingReportsFrom_retAll`: the queued reports after them: the excessive-retransmission
  report added when the R1 marks raised it (`r1Fresh`).
* `rowPendingReports_r1`, `pending_r1`: the row's pending reports after the R1 marks.
* `retEvs_prs`: what Frame D asks of the queued reports.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickReturnEnded (retAll)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnEvents

theorem pendingReportsFrom_retAll (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address)
    (t : Nat) (fresh : Bool) (prs : List (Nat × Report)) :
    pendingReportsFrom prs ((retAll t fresh).map (closeEv nm p)) =
      some (if fresh then upsertReport prs nm .excessiveRetransmission else prs) := by
  cases fresh <;> rfl

/-- The queued reports after a timeout that backs off. -/
theorem pendingReportsFrom_rtoBackoffEntries (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) (t : Nat)
    (cong : Option CongestionVars) (reduced advised report : Bool) (prs : List (Nat × Report)) :
    pendingReportsFrom prs
        ((TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong reduced advised report : List (Entry Msg)).map (closeEv nm p)) =
      some (if report then upsertReport prs nm .excessiveRetransmission else prs) := by
  cases cong <;> cases reduced <;> cases advised <;> cases report <;> rfl

section

variable {Bf Rn : Type}

/-- The pending reports of a row whose reports are those the R1 marks leave on `A`: `A`'s,
and the excessive-retransmission report when the marks raised it. -/
theorem rowPendingReports_r1 {A B : conn.Conn Bf Rn} (hB : B.reports = r1Reports A) :
    ∀ x, x ∈ rowPendingReports B ↔
      x ∈ rowPendingReports A ∨ (r1Fresh A = true ∧ x = .excessiveRetransmission) := by
  have abandoned : (r1Reports A).abandoned = A.reports.abandoned := by
    unfold r1Reports
    split <;> rfl
  intro x
  unfold rowPendingReports
  rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_close,
    TcpLayerTopTimersTickReturnRows.r1Reports_urgent,
    TcpLayerTopTimersTickReturnRows.r1Reports_urgent_remaining,
    TcpLayerTopTimersTickReturnRows.r1Reports_icmp, TcpLayerTopTimersTickReturnRows.r1Reports_r1,
    abandoned]
  cases A.reports.close <;> cases A.reports.r1 <;> cases r1Fresh A <;> simp <;> tauto

/-- The pending flag still says whether reports are pending after the R1 marks. -/
theorem pending_r1 {A B : conn.Conn Bf Rn} (hB : B.reports = r1Reports A)
    (hA : A.reports.pending = true ↔ rowPendingReports A ≠ []) :
    B.reports.pending = true ↔ rowPendingReports B ≠ [] := by
  have hmem := rowPendingReports_r1 hB
  rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending]
  cases hf : r1Fresh A with
  | true =>
    simp only [Bool.or_true, true_iff]
    exact List.ne_nil_of_mem ((hmem _).2 (Or.inr ⟨hf, rfl⟩))
  | false =>
    simp only [Bool.or_false]
    rw [hA]
    constructor
    · intro h h0
      apply h
      cases hl : rowPendingReports A with
      | nil => rfl
      | cons y ys =>
        have : y ∈ rowPendingReports B := (hmem y).2 (Or.inl (by rw [hl]; exact List.mem_cons_self))
        rw [h0] at this; cases this
    · intro h h0
      apply h
      cases hl : rowPendingReports B with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ rowPendingReports B := by rw [hl]; exact List.mem_cons_self
        rcases (hmem y).1 hy with hy' | ⟨hf', _⟩
        · rw [h0] at hy'; cases hy'
        · rw [hf] at hf'; cases hf'

/-- **The queued reports after the events `es`** that add at most the excessive-retransmission report, as Frame D asks
them. -/
theorem retEvs_prs {row0 row1 : conn.Conn Bf Rn} {nm : Nat}
    {l es : List (CallsEv Msg)} {fresh : Bool}
    (told : ∀ prs, pendingReportsFrom prs es =
      some (if fresh then upsertReport prs nm .excessiveRetransmission else prs))
    (hrpr : ∀ r, r ∈ rowPendingReports row1 ↔
      r ∈ rowPendingReports row0 ∨ (fresh = true ∧ r = .excessiveRetransmission)) :
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row0) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1)) := by
  intro prs hprs hnd hmem
  have hpr : pendingReports (l ++ es) =
      some (if fresh then upsertReport prs nm .excessiveRetransmission else prs) := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs, Option.bind_some, told]
  cases fresh with
  | false =>
    refine ⟨prs, hpr, hnd, fun n r => ?_⟩
    rw [hrpr r]
    simp only [Bool.false_eq_true, false_and, or_false]
    constructor
    · intro h
      by_cases hn : n = nm
      · subst hn; exact Or.inr ⟨rfl, (hmem r).1 h⟩
      · exact Or.inl ⟨h, hn⟩
    · rintro (⟨h, _⟩ | ⟨rfl, h⟩)
      · exact h
      · exact (hmem r).2 h
  | true =>
    obtain ⟨hnd', hmem'⟩ := TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd
    refine ⟨_, hpr, by simpa using hnd', fun n r => ?_⟩
    simp only [↓reduceIte]
    rw [hmem', hrpr r]
    simp only [true_and]
    constructor
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨rfl, Or.inr rfl⟩
      · by_cases hn : n = nm
        · subst hn; exact Or.inr ⟨rfl, Or.inl ((hmem r).1 h)⟩
        · exact Or.inl ⟨h, hn⟩
    · rintro (⟨h, _⟩ | ⟨rfl, h | rfl⟩)
      · exact Or.inr h
      · exact Or.inr ((hmem r).2 h)
      · exact Or.inl rfl

/-- The pending flag still says whether reports are pending after the R1 marks
and any abandoned-SEND notice. -/
theorem pending_r1_abandoned {A B : conn.Conn Bf Rn}
    (hB : B.reports = TcpLayerPassiveBackToListen.abandonedReports (r1Reports A)
      (UScalar.cast .U64 A.send_buffer.len))
    (hA : A.reports.pending = true ↔ rowPendingReports A ≠ []) :
    B.reports.pending = true ↔ rowPendingReports B ≠ [] := by
  have guardIff : (UScalar.cast .U64 A.send_buffer.len > 0#u64) ↔ 0 < A.send_buffer.len.val := by
    change 0 < (UScalar.cast .U64 A.send_buffer.len).val ↔ _
    rw [TcpLayerScoreboard.cast_usize_u64]
  let mid : conn.Conn Bf Rn := { A with reports := r1Reports A }
  have r1Ab : (r1Reports A).abandoned = A.reports.abandoned := by
    unfold r1Reports; split <;> rfl
  by_cases pos : 0 < A.send_buffer.len.val
  · let amt := core.num.U64.saturating_add A.reports.abandoned (UScalar.cast .U64 A.send_buffer.len)
    have amtPos : 0 < amt.val := Nat.lt_of_lt_of_le pos
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue A)
    have repEq : B.reports = { mid.reports with abandoned := amt, pending := true } := by
      rw [hB]; unfold TcpLayerPassiveBackToListen.abandonedReports
      simp only [guardIff.mpr pos, ↓reduceIte, mid, r1Ab, amt]
    have nonempty : rowPendingReports B ≠ [] := by
      intro empty
      have member := (TcpLayerTopHandshakeSynRecvEndNextListenSlot.rowPendingReports_replace_abandoned
        mid amt amtPos _).mpr (Or.inl rfl)
      unfold rowPendingReports at member empty
      rw [repEq] at empty
      rw [empty] at member
      exact List.not_mem_nil member
    rw [show B.reports.pending = true from congrArg conn.Reports.pending repEq]
    exact ⟨fun _ => nonempty, fun _ => rfl⟩
  · have repEq : B.reports = r1Reports A := by
      rw [hB]; unfold TcpLayerPassiveBackToListen.abandonedReports
      simp only [show ¬ (UScalar.cast .U64 A.send_buffer.len > 0#u64) from
        fun h => pos (guardIff.mp h), ↓reduceIte]
    exact pending_r1 repEq hA

/-- **The queued reports after a passive R2 return to LISTEN**, including any
abandoned-SEND notice. -/
theorem retListenEvs_prs {row0 row1 : conn.Conn Bf Rn} {nm : Nat}
    {p : Lookup.Pair AddressesRoutes.Address} {l : List (CallsEv Msg)} {t : Nat}
    (hrep : row1.reports = TcpLayerPassiveBackToListen.abandonedReports (r1Reports row0)
      (UScalar.cast .U64 row0.send_buffer.len)) :
    let abandoned : Option Nat := if 0 < row0.send_buffer.len.val then
      some (core.num.U64.saturating_add row0.reports.abandoned
        (UScalar.cast .U64 row0.send_buffer.len)).val
      else none
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      TcpLayerTopCloseReports.NoDupSlot prs →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row0) →
      ∃ prs', pendingReports (l ++ (TcpLayerTopTimersTickReturnEnded.retListenAll t
          (r1Fresh row0) abandoned).map (closeEv nm p)) = some prs' ∧
        prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1)) := by
  intro abandoned prs hprs hnd huniq hmem
  let midRow : conn.Conn Bf Rn := { row0 with reports := r1Reports row0 }
  have r1Ab : (r1Reports row0).abandoned = row0.reports.abandoned := by
    unfold r1Reports; split <;> rfl
  have guardIff : (UScalar.cast .U64 row0.send_buffer.len > 0#u64) ↔
      0 < row0.send_buffer.len.val := by
    change 0 < (UScalar.cast .U64 row0.send_buffer.len).val ↔ _
    rw [TcpLayerScoreboard.cast_usize_u64]
  by_cases pos : 0 < row0.send_buffer.len.val
  · obtain ⟨mid, midRun, midNodup, midMem⟩ :=
      retEvs_prs (row1 := midRow) (pendingReportsFrom_retAll nm p t _)
        (rowPendingReports_r1 rfl) prs hprs hnd hmem
    have midUnique : TcpLayerTopCloseReports.NoDupSlot mid := by
      have hpr : pendingReports (l ++ (retAll t (r1Fresh row0)).map (closeEv nm p)) =
          some (if r1Fresh row0 then upsertReport prs nm .excessiveRetransmission else prs) := by
        unfold pendingReports at hprs ⊢
        rw [pendingReportsFrom_append, hprs, Option.bind_some, pendingReportsFrom_retAll]
      obtain rfl := Option.some.inj (midRun.symm.trans hpr)
      cases r1Fresh row0
      · exact huniq
      · exact TcpLayerTopCloseReports.noDupSlot_upsert huniq nm _
    let amt := core.num.U64.saturating_add row0.reports.abandoned
      (UScalar.cast .U64 row0.send_buffer.len)
    have amtPos : 0 < amt.val := Nat.lt_of_lt_of_le pos
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row0)
    have repEq : row1.reports = { midRow.reports with abandoned := amt, pending := true } := by
      rw [hrep]; unfold TcpLayerPassiveBackToListen.abandonedReports
      simp only [guardIff.mpr pos, ↓reduceIte, midRow, r1Ab, amt]
    have logsEq : (TcpLayerTopTimersTickReturnEnded.retListenAll t (r1Fresh row0) abandoned).map
          (closeEv nm p) =
        (retAll t (r1Fresh row0)).map (closeEv nm p) ++ [.queueReport nm t (.abandoned amt.val)] := by
      simp [TcpLayerTopTimersTickReturnEnded.retListenAll, abandoned, pos, amt, closeEv]
    rw [logsEq]
    exact TcpLayerTopHandshakeSynRecvEndNextListenSlot.pendingReports_append_abandoned
      nm t midRow row1 amt amtPos repEq prs mid midRun midNodup midUnique midMem
  · have hab : abandoned = none := by simp [abandoned, pos]
    have repEq : row1.reports = r1Reports row0 := by
      rw [hrep]; unfold TcpLayerPassiveBackToListen.abandonedReports
      simp only [show ¬ (UScalar.cast .U64 row0.send_buffer.len > 0#u64) from
        fun h => pos (guardIff.mp h), ↓reduceIte]
    have logsEq : (TcpLayerTopTimersTickReturnEnded.retListenAll t (r1Fresh row0) abandoned).map
          (closeEv nm p) = (retAll t (r1Fresh row0)).map (closeEv nm p) := by
      simp [TcpLayerTopTimersTickReturnEnded.retListenAll, hab]
    rw [logsEq]
    exact retEvs_prs (pendingReportsFrom_retAll nm p t _) (rowPendingReports_r1 repEq) prs hprs hnd hmem

end

end TcpLayerTopTimersTickReturnEvents
