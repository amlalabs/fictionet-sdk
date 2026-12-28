import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRecord

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.mapSource (f : PublicSourceEntry → PublicSourceEntry)
    (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map fun
      | .source source => .source (f source)
      | ordinary => ordinary }

@[simp] theorem PublicUdpOrdinalEntry.mapSource_source (f : PublicSourceEntry → PublicSourceEntry)
    (entry : PublicUdpOrdinalEntry) :
    (entry.mapSource f).sourceEntry = entry.sourceEntry.map f := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    rcases queued with _ | ⟨source | slot, pos, packet | slot, pos⟩ <;> rfl

@[simp] theorem PublicUdpOrdinalEntry.mapSource_ordinary (f : PublicSourceEntry → PublicSourceEntry)
    (entry : PublicUdpOrdinalEntry) :
    (entry.mapSource f).ordinaryEntry = entry.ordinaryEntry := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    rcases queued with _ | ⟨source | slot, pos, packet | slot, pos⟩ <;> rfl

theorem PublicUdpOrdinalAlignment.of_source_map {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (f : PublicSourceEntry → PublicSourceEntry)
    (sources : after.entries = history.entries.map f)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    PublicUdpOrdinalAlignment (ledger.map (PublicUdpOrdinalEntry.mapSource f)) after ordinary := by
  have filterSources : ∀ entries : List PublicUdpOrdinalEntry,
      (entries.map (PublicUdpOrdinalEntry.mapSource f)).filterMap PublicUdpOrdinalEntry.sourceEntry =
        (entries.filterMap PublicUdpOrdinalEntry.sourceEntry).map f := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons, List.filterMap_cons, PublicUdpOrdinalEntry.mapSource_source]
      cases entry.sourceEntry <;> simp [ih]
  refine ⟨by rw [filterSources, aligned.sources, sources], ?_, ?_, ?_⟩
  · simpa only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource_ordinary] using aligned.ordinary
  · simpa only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource, owed] using aligned.owed
  · simpa only [List.map_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource, sends] using aligned.sends

#print axioms PublicUdpOrdinalAlignment.of_source_map

end StackGlue.Poll
