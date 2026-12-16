import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalEntryEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOwed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The actual tracked named or wildcard SEND whose native retry answer was
terminal leaves its original acceptance ID owing the matching refusal. -/
theorem publicSource_prepare_unsent_entry_owes_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now refusedAt : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (prepare : udpPrepare mem before now = ok (some unit, ready))
    (source : publicSourceAt history.entries ready.chosen 0 = true)
    (unsent : udpUnsent mem ready refusedAt why = ok after) :
    ∃ e : PublicSourceEntry,
      e ∈ history.entries ∧ e.pos = 0 ∧ e.slot = ready.chosen ∧
      e.Asked (cfgWithLive c₀ q.live) ready unit ∧ UdpHeadUnsent mem ready after why ∧
      after.send_error = some why ∧ after.send_error_at = e.slot ∧
      let nextHistory := history.entryRetried now e (e.sendSource before) (.never why)
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model q tagged
        nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧ entry.sourceEntry = some e ∧
        (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source' : PublicSourceEntry),
          ledger[j]? = some other → other.sourceEntry = some source' →
          source'.slot = e.slot → source'.pos = 0 → id = j) ∧
        PublicUdpOrdinalAlignment next nextHistory tagged ∧
        next[id]? = some { entry with queued := none, reportOwed := some (e.occ, why) } ∧
        next.length = ledger.length ∧
        (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot)) := by
  obtain ⟨noReport, ⟨_, prepared⟩, _, _, _, _, state⟩ := initial.prepare_front (udpRowsOkOfLawful storage.rows) prepare
  obtain ⟨e, queued, slot, head⟩ := publicSourceAt_iff.mp source
  have asked := state.body.entry_asked queued head prepared.ready slot.symm
  obtain ⟨write, nextState⟩ := state.unsent_entry storage queued head slot.symm prepared.ready unsent
  obtain ⟨id, entry, atId, selected, unique⟩ := aligned.queued_source_id initial.body.ordered queued
  let intermediate := history.next [] [] (publicSourceLeft (history.entries.map (·.settled)) e.slot)
    history.refusal (history.lookups.set e.slot .none)
  have ⟨leftAlignment, length, get⟩ := aligned.source_head_left (after := intermediate) e.slot rfl rfl
    (by simp [intermediate, PublicSourceHistory.next])
  have retired : (ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot))[id]? =
      some { entry with queued := none } := by
    simp only [get, atId, Option.map_some, PublicUdpOrdinalEntry.source_head_cleared selected head]
  have ⟨nextAlignment, owedId, nextLength, other⟩ := leftAlignment.set_owed
    (after := history.entryRetried now e (e.sendSource before) (.never why)) retired noReport e.occ why rfl rfl
      (by simp [intermediate, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl)
  refine ⟨e, queued, head, slot, asked, write, nextState.body.report.1, nextState.body.report.2.1, ?_,
    id, entry, _, atId, selected, ?_, nextAlignment, owedId, nextLength.trans length, ?_⟩
  · cases e <;> simpa [PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.model,
      publicSourceRetried, ColdWildcardLookups.retried, List.filterMap_append] using nextState
  · exact fun j otherEntry tracked read source' i pos => unique j otherEntry tracked read source' i (pos.trans head.symm)
  · exact fun j differs => (other j differs).trans (get j)

/-- An owed named or wildcard source ID and the actual native pull that returns
its refusal, followed by the real failed-lookup scan. -/
theorem publicSource_pull_reports_entry_ordinal
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    {now : U64} {report : layer.Pulled Ab}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (owed : history.refusal = some (occ, why))
    (pull : (udpLayerTakes mem).pull before now = ok (report, after)) :
    report = .Up (.IpResult (some occ.slot) (.Refused why)) ∧
    Udp.queue_failed_v6 mem { before with send_error := none } = ok after ∧
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (owed' : PublicSourceOccurrence ×
        fictionet_interface_datagrams.SendRefusal), ledger[j]? = some other → other.reportOwed = some owed' → id = j := by
  have slot := initial.body.report
  rw [owed] at slot
  have notUnfit := initial.notUnfit.resolve_left (by rw [slot.1]; simp)
  rw [pull_ip_refusal_effect mem before now slot.1 notUnfit] at pull
  obtain ⟨_, scan, ran⟩ := Library.bind_ok_inv pull
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨by rw [slot.2.1], scan, aligned.owed_id owed⟩

#print axioms publicSource_prepare_unsent_entry_owes_ordinal
#print axioms publicSource_pull_reports_entry_ordinal

end StackGlue.Poll
