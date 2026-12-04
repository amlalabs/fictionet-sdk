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
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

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

/-- **The queued reports after an R2 return**, as Frame D asks them. -/
theorem retEvs_prs {row0 row1 : conn.Conn Bf Rn} {nm : Nat}
    {p : Lookup.Pair AddressesRoutes.Address} {l : List (CallsEv Msg)} {t : Nat} {fresh : Bool}
    (hrpr : ∀ r, r ∈ rowPendingReports row1 ↔
      r ∈ rowPendingReports row0 ∨ (fresh = true ∧ r = .excessiveRetransmission)) :
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row0) →
      ∃ prs', pendingReports (l ++ (retAll t fresh).map (closeEv nm p)) = some prs' ∧
        prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1)) := by
  intro prs hprs hnd hmem
  have hpr : pendingReports (l ++ (retAll t fresh).map (closeEv nm p)) =
      some (if fresh then upsertReport prs nm .excessiveRetransmission else prs) := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs, Option.bind_some, pendingReportsFrom_retAll]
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

end

end TcpLayerTopTimersTickReturnEvents
