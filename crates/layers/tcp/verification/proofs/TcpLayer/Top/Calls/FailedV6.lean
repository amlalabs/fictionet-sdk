import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.ResolutionFailure

/-! # What TCP does when an IPv6 lookup has failed

`Layer::failed_v6` for any token. Token 0 names no lookup, and a row that waits
for none holds it, so that call changes no row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpLayerTop

variable {M B E R O : Type} {mem : memory.Memory M B E R O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "failedV6" => Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem

/-- The call changes only the rows and the report flag of the host, and nothing else
of the host decides them: a host that shares those two gets the same ones back. -/
theorem failed_v6_frame {s next : Tcp M B E R O} {now : U64} {token : U128} (run : failedV6 s now token = ok next) :
    next = { s with rows := next.rows, reports_owed := next.reports_owed } ∧
      ∀ host : Tcp M B E R O, host.rows = s.rows → host.reports_owed = s.reports_owed →
        failedV6 host now token = ok { host with rows := next.rows, reports_owed := next.reports_owed } :=
  ⟨Library.ok_inj (run.symm.trans (TcpEffect.failed_v6_reads mem rfl rfl run)),
    fun _ rows owed => TcpEffect.failed_v6_reads mem rows owed run⟩

/-- The rows that waited for the named lookup record its failure. Every other row
stays, and so does the number of rows. -/
theorem failed_v6_rows (law : RowsLawful rowOps) {s next : Tcp M B E R O} {now : U64} {token : U128}
    (run : failedV6 s now token = ok next) :
    (rowOps).count next.rows = (rowOps).count s.rows ∧
      ∀ i, (rowOps).row next.rows i = (do
        let row ← (rowOps).row s.rows i
        ok (row.map fun conn => if token ≠ 0#u128 ∧ conn.incarnation.wait_v6 = token then
          TcpEffect.failedResolutionRow conn else conn)) := by
  by_cases zero : token = 0#u128
  · subst zero
    cases Library.ok_inj ((TcpEffect.failed_v6_zero mem s now).symm.trans run)
    refine ⟨rfl, fun i => ?_⟩
    obtain ⟨row, _, read, _⟩ := law.1 s.rows i
    simp [read]
  · obtain ⟨count, counted⟩ := TcpEffect.failed_v6_count mem zero run
    obtain ⟨after, ran, _, countAfter, _, read⟩ := TcpEffect.failed_v6_effect mem law s now zero counted
    cases Library.ok_inj (ran.symm.trans run)
    exact ⟨countAfter.trans counted.symm, fun i => by simp only [read i, zero, ne_eq, not_false_eq_true, true_and]⟩

/-- Two row tables that read the same get the same report flag from the call, and
still read the same after it. -/
theorem failed_v6_rows_agree (law : RowsLawful rowOps) {host next : Tcp M B E R O} {other : R}
    (same : RowsAgree rowOps host.rows other) {now : U64} {token : U128} (run : failedV6 host now token = ok next) :
    ∃ written, failedV6 { host with rows := other } now token = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  by_cases zero : token = 0#u128
  · subst zero
    cases Library.ok_inj ((TcpEffect.failed_v6_zero mem host now).symm.trans run)
    exact ⟨other, TcpEffect.failed_v6_zero mem _ now, same⟩
  obtain ⟨count, counted⟩ := TcpEffect.failed_v6_count mem zero run
  have countedOther : (rowOps).count other = ok count := same.count.symm.trans counted
  obtain ⟨actual, wrote, frame, actualCount, actualReports, actualRows⟩ :=
    TcpEffect.failed_v6_effect mem law host now zero counted
  obtain ⟨alt, wroteOther, frameOther, altCount, altReports, altRows⟩ :=
    TcpEffect.failed_v6_effect mem law { host with rows := other } now zero countedOther
  have result := Library.ok_inj (wrote.symm.trans run)
  subst next
  have reportEquiv : actual.reports_owed = true ↔ alt.reports_owed = true := by
    rw [actualReports, altReports]
    simp only [TcpEffect.failureOwesReport, ← same.row]
  have reportEq : actual.reports_owed = alt.reports_owed := Bool.eq_iff_iff.mpr reportEquiv
  have writeEq : alt = { actual with rows := alt.rows } := by
    conv_lhs => rw [frameOther]
    conv_rhs => rw [frame]
    rw [reportEq]
  refine ⟨alt.rows, wroteOther.trans (congrArg ok writeEq), ⟨actualCount.trans altCount.symm, ?_⟩⟩
  intro i
  rw [actualRows i, altRows i, same.row i]

#print axioms failed_v6_frame
#print axioms failed_v6_rows
#print axioms failed_v6_rows_agree

end TcpLayerTop
