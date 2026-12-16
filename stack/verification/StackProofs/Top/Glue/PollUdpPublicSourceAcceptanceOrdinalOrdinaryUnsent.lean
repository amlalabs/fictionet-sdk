import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- An ordinary datagram that left the queue with a native report still due. -/
structure PublicUdpOrdinaryOwedOrdinal (native : UdpState) (q : RunWithConfig)
    (ledger : List PublicUdpOrdinalEntry) (slot : Usize) (packet : Udp.Host.PendingSend)
    (why : fictionet_interface_datagrams.SendRefusal) (id : Nat) (entry : PublicUdpOrdinalEntry) : Prop where
  atId : ledger[id]? = some { entry with queued := none }
  wasOrdinary : entry.ordinaryAt slot = some packet
  pending : native.send_error = some why
  reportRow : native.send_error_at = slot
  noUnfit : native.send_error_at ≠ UNFIT
  errors : q.res.udp.errors = [ipSendRefusalOf why]

/-- A literal prepare and native unsent settle the head queue entry while
keeping its original ordinal attached to the actual ordinary report. -/
theorem publicSource_prepare_unsent_ordinary_owes_ordinal
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {before ready after : UdpState} {history : PublicSourceHistory} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {ledger : List PublicUdpOrdinalEntry}
    {now refusedAt : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState mem c₀ facts₀ n before history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (prepare : udpPrepare mem before now = ok (some unit, ready))
    (ordinary : publicSourceAt history.entries ready.chosen 0 = false)
    (unsent : udpUnsent mem ready refusedAt why = ok after) :
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ ready q tagged earlier later packet src addrs sent unit ∧
      UdpHeadUnsent mem ready after why ∧
      let nextHistory := history.ordinaryRetried c₀ q now ready.chosen packet src sent unit (.never why)
      let nextRun := udpRunRefused q (earlier ++ later) why
      PublicSourceState mem c₀ facts₀ n after nextHistory.ordinary nextHistory.log.model nextRun
        (earlier ++ later) nextHistory.entries nextHistory.lookups nextHistory.refusal ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧
        (∀ (j : Nat) (prior : PublicUdpOrdinalEntry), j < id → ledger[j]? = some prior → prior.ordinaryAt ready.chosen = none) ∧
        PublicUdpOrdinaryOwedOrdinal after nextRun next ready.chosen packet why id entry ∧
        PublicUdpOrdinalAlignment next nextHistory (earlier ++ later) ∧ next.length = ledger.length ∧
        (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft ready.chosen)) := by
  obtain ⟨noReport, ⟨_, prepared⟩, _, _, _, _, state⟩ := initial.prepare_front (udpRowsOkOfLawful storage.rows) prepare
  have front : publicSourceAt (history.entries.map (·.settled)) ready.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨earlier, packet, later, src, addrs, sent, chosen, _, _⟩ := state.ordinary_selected prepared.ready front
  obtain ⟨write, nextState⟩ := state.unsent_ordinary storage sendFacts ordinary prepared.ready chosen unsent
  let nextHistory := history.ordinaryRetried c₀ q now ready.chosen packet src sent unit (.never why)
  obtain ⟨id, entry, next, beforeId, tag, first, nextAlignment, afterId, length, others⟩ :=
    aligned.ordinary_head_left (after := nextHistory) chosen.split chosen.first rfl noReport.symm
      (by simp [nextHistory, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog, udpRetriedItems]; rfl)
  have pending : after.send_error = some why := by rw [write.frame]
  have slot : after.send_error_at = ready.chosen := by rw [write.frame]
  have errors := nextState.body.report
  unfold PublicSourceReport at errors
  rw [pending] at errors
  refine ⟨earlier, packet, later, src, addrs, sent, chosen, write, ?_,
    id, entry, next, beforeId, first, ⟨afterId, tag, pending, slot, nextState.notUnfit.resolve_left (by rw [pending]; simp), errors⟩,
    nextAlignment, length, others⟩
  · simpa only [PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, udpRetriedEvents, udpRetriedItems,
      publicSourceRetried, PublicUdpLog.model_append, (publicLayerLog_model _).1] using nextState

/-- The literal pull of this ordinary native report returns the actual slot
and reason and then runs the native failed-lookup scan. -/
theorem PublicUdpOrdinaryOwedOrdinal.pull {mem : memory.Memory UM U P Rows Addr}
    {before after : UdpState} {q : RunWithConfig} {ledger : List PublicUdpOrdinalEntry}
    {slot : Usize} {packet : Udp.Host.PendingSend} {why : fictionet_interface_datagrams.SendRefusal}
    {id : Nat} {entry : PublicUdpOrdinalEntry} {now : U64} {report : layer.Pulled Ab}
    (owed : PublicUdpOrdinaryOwedOrdinal before q ledger slot packet why id entry)
    (run : (udpLayerTakes mem).pull before now = ok (report, after)) :
    report = .Up (.IpResult (some slot) (.Refused why)) ∧
    Udp.queue_failed_v6 mem { before with send_error := none } = ok after ∧
    ledger[id]? = some { entry with queued := none } := by
  rw [pull_ip_refusal_effect mem before now owed.pending owed.noUnfit] at run
  obtain ⟨_, scan, ran⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨by rw [owed.reportRow], scan, owed.atId⟩

#print axioms publicSource_prepare_unsent_ordinary_owes_ordinal
#print axioms PublicUdpOrdinaryOwedOrdinal.pull

end StackGlue.Poll
