import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPhase
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressRetried

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Both native Later answers keep the original tracked acceptance queued,
including the answer that records a native IPv6 next-hop lookup. -/
theorem publicSource_prepare_later_entry_keeps_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {token : Option U64}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (calls : UdpRetryCalls mem now before ready after unit (.later token))
    (source : publicSourceAt history.entries ready.chosen 0 = true)
    (v6 : ∀ hop, token = some hop → ∃ address, unit.requested.destination = .V6 address) :
    ∃ e : PublicSourceEntry,
      e ∈ history.entries ∧ e.pos = 0 ∧ e.slot = ready.chosen ∧
      e.Asked (cfgWithLive c₀ q.live) ready unit ∧ UdpHeadDeferred mem ready after token ∧ after.send_error = none ∧
      let nextHistory := history.entryRetried now e (e.sendSource before) (.later token)
      let next := ledger.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model q tagged
        nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      PublicUdpOrdinalAlignment next nextHistory tagged ∧
      PublicUdpOrdinalSourceAlignment next (history.entries.map fun item => (item.occ, item.pos))
        (history.refusal.map Prod.fst) ∧
      next.length = ledger.length ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧ entry.sourceEntry = some e ∧
        next[id]? = some (entry.mapSource PublicSourceEntry.settled) ∧
        (entry.mapSource PublicSourceEntry.settled).sourceEntry = some e.settled := by
  obtain ⟨noReport, ⟨_, prepared⟩, selectedInside, free, _, _, state⟩ :=
    initial.prepare_front (udpRowsOkOfLawful storage.rows) calls.prepared
  obtain ⟨e, queued, slot, head⟩ := publicSourceAt_iff.mp source
  have asked := state.body.entry_asked queued head prepared.ready slot.symm
  obtain ⟨id, entry, atId, selected, _⟩ := aligned.queued_source_id initial.body.ordered queued
  let nextHistory := history.entryRetried now e (e.sendSource before) (.later token)
  have unchangedSends : nextHistory.log.sends = history.log.sends := by
    cases token <;> simp [nextHistory, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.sends,
      List.filterMap_append]
  have ⟨nextAlignment, sameRanks, length, get⟩ := aligned.source_frame
    (after := nextHistory) PublicSourceEntry.settled (fun item => ⟨item.settled_occ, item.settled_pos⟩)
    rfl noReport.symm unchangedSends
  have observation : UdpHeadDeferred mem ready after token ∧ after.send_error = none ∧
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model q tagged
        nextHistory.entries nextHistory.lookups nextHistory.refusal := by
    obtain ⟨_, _, sock, _, _, headMeta, rest, _, _, rfl, _, read, view, _⟩ := prepared.ready.ready
    have live : sock.tx.len ≠ 0#usize := fun empty => by
      have len := view.len
      rw [empty] at len
      simp at len
    cases calls with
    | @later marked _ _ recorded deferred =>
      cases token with
      | none =>
        obtain rfl := Library.ok_inj recorded
        obtain ⟨put, error, next⟩ := state.deferred storage selectedInside read deferred
        exact ⟨put, error.trans free, by
          simpa [nextHistory, PublicSourceHistory.entryRetried, PublicSourceHistory.next, publicSourceRetried,
            ColdWildcardLookups.retried, PublicUdpLog.model, List.filterMap_append] using next⟩
      | some hop =>
        obtain ⟨address, family⟩ := v6 hop rfl
        have isV6 := e.isV6_remote.mpr ⟨address, asked.destination.symm.trans family⟩
        obtain ⟨written, waits⟩ := state.waits_entry storage queued head slot.symm isV6 read live recorded
        have sameChosen : marked.chosen = ready.chosen := by rw [written.fields]
        have readMarked := written.written
        rw [← sameChosen] at readMarked
        obtain ⟨put, error, next⟩ := waits.deferred storage (by rw [sameChosen]; exact selectedInside) readMarked deferred
        exact ⟨.after_waiting written put, (error.trans (by rw [written.fields])).trans free, by
          simpa [nextHistory, PublicSourceHistory.entryRetried, PublicSourceHistory.next, publicSourceRetried,
            ColdWildcardLookups.retried, PublicUdpLog.model, List.filterMap_append] using next⟩
  exact ⟨e, queued, head, slot, asked, observation.1, observation.2.1, observation.2.2, nextAlignment, sameRanks, length,
    id, entry, atId, selected, by simp only [get, atId, Option.map_some], by simp [selected]⟩

#print axioms publicSource_prepare_later_entry_keeps_ordinal

end StackGlue.Poll
