import TcpLayerCongestion
import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeIcmpTrace
import TcpLayerTopRecoverable
import TcpLayerTopTimersRtoSpecs
import CodecMeaning
import TcpProtoSpec.Progress

/-! # TcpLayerTopHandshakeIcmpSpecs: the upsertReport coalescing spec for .icmp -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-! ## `upsertReport` coalescing spec for `.icmp` -/

/-- The native report queue has at most one ICMP report. -/
theorem rowPendingReports_icmp {B E : Type} (row : conn.Conn B E) (v6 : Bool) (k c : Nat) :
    Report.icmp v6 k c ∈ rowPendingReports row ↔
      row.reports.icmp.active = true ∧
        Report.icmp v6 k c =
          .icmp row.reports.icmp.ipv6 row.reports.icmp.kind.val row.reports.icmp.code.val := by
  cases close : row.reports.close <;> cases active : row.reports.icmp.active <;>
    cases urgent : row.reports.urgent <;> cases r1 : row.reports.r1 <;>
    simp [rowPendingReports, close, active, urgent, r1]

/-- Replacing the native ICMP report preserves pending reports of other kinds. -/
theorem rowPendingReports_replace_icmp {B E : Type} (row : conn.Conn B E)
    (icmpReport : conn.IcmpReport) (active : icmpReport.active = true) (r : Report) :
    r ∈ rowPendingReports { row with reports.icmp := icmpReport } ↔
      r = .icmp icmpReport.ipv6 icmpReport.kind.val icmpReport.code.val ∨
        (r ∈ rowPendingReports row ∧ ¬ ∃ v6 k c, r = .icmp v6 k c) := by
  cases r with
  | icmp v6 k c =>
    simp [rowPendingReports_icmp, active]
  | _ =>
    cases close : row.reports.close <;> cases old : row.reports.icmp.active <;>
      simp [rowPendingReports, close, old, active, List.mem_append]

theorem upsertReport_icmp_spec (prs : List (Nat × Report)) (nm : Nat) (v6 : Bool) (k c : Nat)
    (hnd : prs.Nodup)
    (huniq : ∀ r1 r2, (nm, r1) ∈ prs → (nm, r2) ∈ prs →
      (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2) :
    let rNew : Report := .icmp v6 k c
    (upsertReport prs nm rNew).Nodup ∧
    ∀ n r, (n, r) ∈ upsertReport prs nm rNew ↔
      (n = nm ∧ r = rNew) ∨
      ((n, r) ∈ prs ∧ ¬ (n = nm ∧ ∃ v6' k' c', r = .icmp v6' k' c')) := by
  intro rNew
  have his_icmp : ∀ r : Report, sameReportSlot r rNew = true ↔ ∃ v6' k' c', r = .icmp v6' k' c' := by
    intro r; cases r <;> simp [sameReportSlot, rNew]
  have hgo : ∀ xs : List (Nat × Report), xs.Nodup →
      (∀ r1 r2, (nm, r1) ∈ xs → (nm, r2) ∈ xs →
        (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2) →
      let res := upsertReport.go nm rNew xs
      (res.1 = true →
        res.2.Nodup ∧
        (∀ n r, (n, r) ∈ res.2 ↔
          (n = nm ∧ r = rNew) ∨ ((n, r) ∈ xs ∧ ¬ (n = nm ∧ ∃ v6' k' c', r = .icmp v6' k' c')))) ∧
      (res.1 = false →
        res.2 = xs ∧ ∀ n r, (n, r) ∈ xs → ¬ (n = nm ∧ ∃ v6' k' c', r = .icmp v6' k' c')) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _; simp [upsertReport.go]
    | cons hd tl ih =>
      intro hnd_c hu_c
      rcases hd with ⟨n0, r0⟩
      rw [List.nodup_cons] at hnd_c
      obtain ⟨hnot_in, hnd_tl⟩ := hnd_c
      have hu_tl : ∀ r1 r2, (nm, r1) ∈ tl → (nm, r2) ∈ tl →
          (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2 :=
        fun r1 r2 h1 h2 => hu_c r1 r2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
      obtain ⟨ih_t, ih_f⟩ := ih hnd_tl hu_tl
      unfold upsertReport.go
      by_cases hm : (n0 == nm && sameReportSlot r0 rNew) = true
      · simp only [hm, ↓reduceIte]
        have hn0 : n0 = nm := by simp at hm; exact hm.1
        have hr0 : ∃ v6' k' c', r0 = .icmp v6' k' c' := (his_icmp r0).mp (by simp at hm; exact hm.2)
        subst hn0
        have hno_tl_icmp : ∀ r, (n0, r) ∈ tl → ¬ ∃ v6' k' c', r = .icmp v6' k' c' := by
          intro r hrt hri
          have heq := hu_c r0 r List.mem_cons_self (List.mem_cons_of_mem _ hrt) hr0 hri
          subst heq; exact hnot_in hrt
        refine ⟨fun _ => ⟨?_, fun n r => ?_⟩, fun hf => by cases hf⟩
        · rw [List.nodup_cons]
          exact ⟨fun hm' => hno_tl_icmp rNew hm' ⟨v6, k, c, rfl⟩, hnd_tl⟩
        · simp only [List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | hin)
            · exact Or.inl ⟨rfl, rfl⟩
            · refine Or.inr ⟨Or.inr hin, ?_⟩
              rintro ⟨rfl, hri⟩
              exact hno_tl_icmp r hin hri
          · rintro (⟨rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | hin), hni⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact False.elim (hni ⟨rfl, hr0⟩)
            · exact Or.inr hin
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        have hnot_m : ¬ (n0 = nm ∧ ∃ v6' k' c', r0 = .icmp v6' k' c') := by
          rintro ⟨rfl, h⟩; have := (his_icmp r0).mpr h; simp [this] at hm
        cases hg : (upsertReport.go nm rNew tl).1 with
        | true =>
          obtain ⟨hnd_r, hmem_r⟩ := ih_t hg
          refine ⟨fun _ => ⟨?_, fun n r => ?_⟩, fun hf => by cases hf⟩
          · rw [List.nodup_cons]
            refine ⟨fun hm' => ?_, hnd_r⟩
            rcases (hmem_r n0 r0).mp hm' with ⟨rfl, rfl⟩ | ⟨hin, _⟩
            · exact hnot_m ⟨rfl, v6, k, c, rfl⟩
            · exact hnot_in hin
          · simp only [List.mem_cons, Prod.mk.injEq, hmem_r]
            constructor
            · rintro (⟨rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨hin, hni⟩))
              · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hnot_m⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨Or.inr hin, hni⟩
            · rintro (⟨rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | hin), hni⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨hin, hni⟩)
        | false =>
          obtain ⟨heq_r, hnone_r⟩ := ih_f hg
          refine ⟨(fun ht => by cases ht), fun _ => ⟨by simp [heq_r], fun n r hin => ?_⟩⟩
          rcases List.mem_cons.mp hin with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hnot_m
          · exact hnone_r n r htl
  obtain ⟨ht, hf⟩ := hgo prs hnd huniq
  unfold upsertReport
  dsimp only
  cases hg : (upsertReport.go nm rNew prs).1 with
  | true =>
    simp only [↓reduceIte]
    exact ht hg
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨heq, hnone⟩ := hf hg
    rw [heq]
    refine ⟨?_, fun n r => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq' => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst heq'
      exact hnone nm rNew ha ⟨rfl, v6, k, c, rfl⟩
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (hin | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨hin, hnone n r hin⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hin, _⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hin

end TcpLayerTopHandshakeIcmpSpecs
