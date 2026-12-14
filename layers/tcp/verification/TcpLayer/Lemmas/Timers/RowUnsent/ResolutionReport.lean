import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert

/-! An IPv6 resolution failure writes the selected TCP row's asynchronous
report slot. The pending host queue uses the same replacement rule. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

private abbrev unreachableReport : Report := .icmp true 1 3

theorem resolution_report_off {B E : Type} (row : conn.Conn B E)
    (off : row.settings.reports = .Off) :
    rowPendingReports (TcpEffect.failedResolutionRow row) = rowPendingReports row := by
  simp only [TcpEffect.failedResolutionRow, off]
  rfl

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

#print axioms resolution_report_on
#print axioms resolution_report_off

end TcpLayerTopTimersRowUnsentCond
