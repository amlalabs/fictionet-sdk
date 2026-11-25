import TcpLayerTopTimersTickFrameLog
import TcpLayerTopTimersTickReadsEntries

/-! # Phase 4 (`TcpLayerTopTimersTickCloseLog`): what a closing tick logs

A tick that closes a row logs, for the row's record `nm`, a short list `E` of
endpoint log entries, all at the tick's time `t`: the R1 negative advice and
report, the expiry, the deletion, and the close report (`CloseEntry`). This module
turns `E` into call-layer events (`closeEv`): a report is queued for the
application (`CallsEv.queueReport`), negative advice goes to IP
(`CallsEv.negativeAdvice`), every other entry is the record's own host event. The
host reads each as the record's event `tickTag p e`
(`TcpLayerTopTimersTickReads.tickTag`). It proves what
`TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log` (Frame B) asks of those
events (`closeEvs_frame`) and of the queued reports after them (`closeEvs_prs`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (tickTag QuietEntry)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseLog

/-- An entry a closing tick logs at time `t`: the expiry, the deletion, a report, or
negative advice. -/
def CloseEntry (t : Nat) (e : Entry Msg) : Prop :=
  e = .timerExpired t ∨ (∃ c, e = .wire (.closed t c)) ∨ (∃ r, e = .report t r) ∨
    e = .negativeAdvice t

/-- The call-layer event for the entry `e` of record `nm` (pair `p`). -/
def closeEv (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) : Entry Msg → CallsEv Msg
  | .report t r => .queueReport nm t r
  | .negativeAdvice t => .negativeAdvice nm p t
  | e => .host (.conn nm (tickTag p e))

theorem toHostLog_closeEvs (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) :
    ∀ E : List (Entry Msg),
      toHostLog (E.map (closeEv nm p)) = (E.map (tickTag p)).map (HostEv.conn nm)
  | [] => rfl
  | e :: rest => by
    have ih := toHostLog_closeEvs nm p rest
    cases e <;> simp only [List.map_cons, closeEv, toHostLog, ih] <;> rfl

theorem closeEntry_quiet {t : Nat} {e : Entry Msg} (h : CloseEntry t e) : QuietEntry e := by
  rcases h with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;> trivial

theorem closeEntry_time {t : Nat} {e : Entry Msg} (h : CloseEntry t e) : e.time = t := by
  rcases h with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;> rfl

/-- What Frame B asks of the events a closing tick logs. -/
theorem closeEvs_frame {nm t : Nat} {p : Lookup.Pair AddressesRoutes.Address}
    {E : List (Entry Msg)} (hE : ∀ e ∈ E, CloseEntry t e) :
    toHostLog (E.map (closeEv nm p)) = (E.map (tickTag p)).map (HostEv.conn nm) ∧
    (∀ x ∈ E.map (tickTag p), x.ev.isOpen = false) ∧
    (∀ x ∈ E.map (tickTag p), x.ev.time = some t) ∧
    (∀ e ∈ E.map (closeEv nm p), e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = []) ∧
    (∀ e ∈ E.map (closeEv nm p), e.time = some t) ∧
    (∀ st, ∀ e ∈ E.map (closeEv nm p), owedStep st e = some st) := by
  refine ⟨toHostLog_closeEvs nm p E, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;> rfl
  · intro st x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl <;> rfl

/-- The queued reports after a closing tick: a fresh `.excessiveRetransmission` (when
`fresh`), then the close report `cr`, which coalesces with nothing. -/
theorem closeEvs_prs {Bf Rn : Type} {row0 row1 : conn.Conn Bf Rn} {nm : Nat}
    {l es : List (CallsEv Msg)} {fresh : Bool} {cr : Report}
    (hes : ∀ prs, pendingReportsFrom prs es =
      some (upsertReport (if fresh then upsertReport prs nm .excessiveRetransmission else prs) nm cr))
    (hcr : ∀ r', sameReportSlot r' cr = false)
    (hcr_old : cr ∉ rowPendingReports row0)
    (hcr_r1 : cr ≠ .excessiveRetransmission)
    (hrpr : ∀ r, r ∈ rowPendingReports row1 ↔
      r = cr ∨ r ∈ rowPendingReports row0 ∨ (fresh = true ∧ r = .excessiveRetransmission)) :
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row0) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1)) := by
  intro prs hprs hnd hmem
  -- the reports after the optional `.excessiveRetransmission`
  obtain ⟨prs1, hprs1, hnd1, hmem1⟩ : ∃ prs1,
      prs1 = (if fresh then upsertReport prs nm .excessiveRetransmission else prs) ∧ prs1.Nodup ∧
      ∀ q, q ∈ prs1 ↔ (q ∈ prs ∨ (fresh = true ∧ q = (nm, .excessiveRetransmission))) := by
    cases fresh with
    | false => exact ⟨prs, rfl, hnd, fun q => by simp⟩
    | true =>
      obtain ⟨h1, h2⟩ := TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd
      exact ⟨_, rfl, by simp only [↓reduceIte]; exact h1,
        fun q => by simp only [↓reduceIte]; rw [h2 q]; simp [or_comm]⟩
  have hnot : (nm, cr) ∉ prs1 := by
    intro h
    rcases (hmem1 _).1 h with h | ⟨_, h⟩
    · exact hcr_old ((hmem cr).1 h)
    · exact hcr_r1 (Prod.mk.inj h).2
  refine ⟨prs1 ++ [(nm, cr)], ?_, ?_, ?_⟩
  · unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs, Option.bind_some, hes, ← hprs1,
      TcpLayerTopTimersTickShared.upsertReport_close_eq nm cr prs1 hcr]
  · rw [List.nodup_append]
    exact ⟨hnd1, List.nodup_singleton _, fun a ha b hb heq => by
      rw [List.mem_singleton] at hb; subst hb; subst heq; exact hnot ha⟩
  · intro n r
    rw [List.mem_append, List.mem_singleton, hmem1]
    constructor
    · rintro ((h | ⟨hf, h⟩) | h)
      · by_cases hn : n = nm
        · subst hn
          exact Or.inr ⟨rfl, (hrpr r).2 (Or.inr (Or.inl ((hmem r).1 h)))⟩
        · exact Or.inl ⟨h, hn⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨rfl, (hrpr _).2 (Or.inr (Or.inr ⟨hf, rfl⟩))⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨rfl, (hrpr _).2 (Or.inl rfl)⟩
    · rintro (⟨h, _⟩ | ⟨rfl, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases (hrpr r).1 h with rfl | h | ⟨hf, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl (Or.inl ((hmem r).2 h))
        · exact Or.inl (Or.inr ⟨hf, rfl⟩)

end TcpLayerTopTimersTickCloseLog
