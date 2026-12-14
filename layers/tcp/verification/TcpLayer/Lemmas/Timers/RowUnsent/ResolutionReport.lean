import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Inv.TopInv.TcpTopRel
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

#print axioms resolution_report_terminal
#print axioms resolution_reports_owed
#print axioms resolution_report_on
#print axioms resolution_report_off

end TcpLayerTopTimersRowUnsentCond
