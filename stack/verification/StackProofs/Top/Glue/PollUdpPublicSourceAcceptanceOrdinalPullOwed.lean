import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPullLeft
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalExclusive
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryUnsent

/-! # The report owed when a run of pulls begins belongs to no datagram that leaves in it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}

theorem PublicUdpPullLeftOrdinal.live {rows : Rows} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {ledger : List PublicUdpOrdinalEntry} {slot : Usize} {k id : Nat} {d : PublicSourcePullLeft}
    (left : PublicUdpPullLeftOrdinal mem rows c₀ q tagged history ledger slot k d id) :
    ∃ entry, ledger[id]? = some entry ∧ entry.queued ≠ none := by
  obtain ⟨entry, _, _, _, _, _, read, _, _, _, _, kind⟩ := left.accepted
  refine ⟨entry, read, fun retired => ?_⟩
  rcases kind with ⟨_, source, _⟩ | ⟨_, _, ordinary, _⟩
  · simp [PublicUdpOrdinalEntry.sourceEntry, retired] at source
  · simp [PublicUdpOrdinalEntry.ordinaryAt, PublicUdpOrdinalEntry.ordinaryEntry, retired] at ordinary

theorem PublicUdpPullLeftOrdinal.ne_retired {rows : Rows} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry} {slot : Usize}
    {k leftId owedId : Nat} {d : PublicSourcePullLeft}
    (left : PublicUdpPullLeftOrdinal mem rows c₀ q tagged history ledger slot k d leftId)
    {entry : PublicUdpOrdinalEntry} (read : ledger[owedId]? = some entry) (retired : entry.queued = none) :
    owedId ≠ leftId := by
  rintro rfl
  obtain ⟨other, atLeft, live⟩ := left.live
  obtain rfl := Option.some.inj (atLeft.symm.trans read)
  exact live retired

/-- The source report owed is handed up first, and its number is none of those that leave. -/
theorem PublicSourcePullTotals.first_source_report_ne_all_left
    (totals : PublicSourcePullTotals mem history u answers lefts final out) (initial : history.OnState mem c₀ facts₀ n u)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged) (exclusive : PublicUdpOrdinalExclusive ledger)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why)) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      udpPullReports answers ++ udpSlotReports out =
        .IpResult (some occ.slot) (.Refused why) :: lefts.map (·.report) ∧
      ∀ (run : RunWithConfig) (slot : Usize) (k leftId : Nat) (d : PublicSourcePullLeft),
        PublicUdpPullLeftOrdinal mem u.rows c₀ run tagged history ledger slot k d leftId → id ≠ leftId := by
  obtain ⟨id, entry, read, report, _, reports⟩ := totals.first_source_ordinal_report initial aligned owed
  have retired := exclusive entry (List.mem_iff_getElem?.mpr ⟨id, read⟩) (by rw [report]; simp)
  exact ⟨id, entry, read, report, reports, fun _ _ _ _ _ left => left.ne_retired read retired⟩

/-- The same for an ordinary report owed. -/
theorem PublicSourcePullTotals.first_ordinary_report_ne_all_left
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {packet : Udp.Host.PendingSend} {why : fictionet_interface_datagrams.SendRefusal}
    {id : Nat} {entry : PublicUdpOrdinalEntry} (owed : PublicUdpOrdinaryOwedOrdinal u q ledger slot packet why id entry) :
    udpPullReports answers ++ udpSlotReports out = .IpResult (some slot) (.Refused why) :: lefts.map (·.report) ∧
      ∀ (newSlot : Usize) (k leftId : Nat) (d : PublicSourcePullLeft),
        PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger newSlot k d leftId → id ≠ leftId := by
  refine ⟨totals.reports.trans ?_, fun _ _ _ _ left => left.ne_retired owed.atId rfl⟩
  simp [udpSlotReports, owed.pending, owed.reportRow]

#print axioms PublicSourcePullTotals.first_source_report_ne_all_left
#print axioms PublicSourcePullTotals.first_ordinary_report_ne_all_left

end StackGlue.Poll
