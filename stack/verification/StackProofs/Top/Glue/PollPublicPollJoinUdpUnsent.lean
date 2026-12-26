import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollPublicPollJoinUdpShown
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalEntryEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOwed

/-! # `unsent` after a `prepare` that answered, in the form the composition takes

The call returns. IP took the request of the SEND prepared and refused it. The number of
that datagram is owed the report: by its entry, or by the one native slot when the
datagram is an ordinary one. Nothing has been reported. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Step

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
variable {owing : Option Nat} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

theorem UdpCarried.unsent {u : UdpState} (storage : UdpStorageLaws mem) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    ∃ u', udpUnsent mem u now why = ok u' ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [.down (.request unit.requested), .unsent why] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  obtain ⟨u', run⟩ := udp_unsent_returns (udpRowsOkOfLawful storage.rows) ready now why
  refine ⟨u', run, ?_⟩
  obtain ⟨e, queued, head, chosen, asked⟩ | ⟨ordinary, idle, earlier, packet, later, src, addrs, sent, selected, _⟩ :=
    at_.head
  · obtain ⟨write, state⟩ := at_.state.unsent_entry storage queued head chosen ready run
    obtain ⟨id, entry, read, source, unique⟩ := at_.aligned.queued_source_id at_.ordered queued
    let middle := next.next [] [] (publicSourceLeft (next.entries.map (·.settled)) e.slot) next.refusal
      (next.lookups.set e.slot .none)
    let after := next.entryRetried now e (e.sendSource u) (.never why)
    have ⟨left, size', get⟩ := at_.aligned.source_head_left (after := middle) e.slot rfl rfl
      (by simp [middle, PublicSourceHistory.next])
    have gone : (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot))[id]? = some { entry with queued := none } := by
      rw [get, read, Option.map_some, PublicUdpOrdinalEntry.source_head_cleared source head]
    have ⟨aligned, owedAt, size'', others⟩ := left.set_owed (after := after) gone at_.noRefusal e.occ why rfl rfl
      (by simp [middle, after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl)
    obtain ⟨some_, _⟩ := source_holds carried.ledger.holds read source
    have ledger := carried.ledger.left read some_ owedAt (.owed (e.occ, why) (source_sends carried.ledger.holds read source)) (size''.trans size')
      (keeps_behind (fun j other e' readJ sourceJ slot pos =>
        (unique j other e' readJ sourceJ slot (pos.trans head.symm)).symm) fun j ne => (others j ne).trans (get j))
    have error : u'.send_error = some why := by rw [write.frame]
    refine ⟨after, [], _, (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot)).set id
      { entry with queued := none, reportOwed := some (e.occ, why) }, [], none, by simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next],
      rfl, rfl, rfl, fun {old l crossed} same_ crossing => crossing.refused (e.select_selects u) (e.unsent_refused why)
        (asked.asks ready) ⟨entry.accepted, by
          rw [same_, ← carried.sends]; exact List.mem_map_of_mem (List.mem_of_getElem? read),
          e.asked_send (source_sends carried.ledger.holds read source) asked ready⟩,
      .nil, ?_, (UdpLedgerKept.of_head_left size' gone (fun j _ => get j) read fun _ =>
        head ▸ PublicUdpOrdinalEntry.place_source source).trans (.set_cleared _ gone rfl rfl),
      fun _ h => by cases e <;> cases h⟩
    refine ⟨ledger, ⟨by rw [error]; rfl, fun _ no => nomatch no⟩, ?_, q, tagged, ?_, aligned⟩
    · have logged := carried.logged.settled.left e.slot
      have same_ : after.log.lookups = next.log.lookups := by
        simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
      rw [same_]; exact logged
    · cases e <;> simpa [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.model,
        publicSourceRetried, ColdWildcardLookups.retried, List.filterMap_append] using state
  · obtain ⟨write, state⟩ := at_.state.unsent_ordinary storage sendFacts ordinary ready selected run
    let after := next.ordinaryRetried c₀ q now u.chosen packet src sent unit (.never why)
    obtain ⟨id, entry, next', read, place, prior, aligned, gone, size', others⟩ :=
      at_.aligned.ordinary_head_left (after := after) selected.split selected.first rfl at_.noRefusal.symm
        (by simp [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog,
          udpRetriedItems]; rfl)
    obtain ⟨some_, row, _⟩ := ordinary_holds carried.ledger.holds read place
    have ledger := carried.ledger.left read some_ gone (.slot rfl) size'
      (keeps_behind (no_source_head at_.aligned ordinary) others)
    have error : u'.send_error = some why := by rw [write.frame]
    have owedRow : u'.send_error_at = u.chosen := by rw [write.frame]
    refine ⟨after, _, _, next', [], some id, rfl, rfl, rfl, publicLayerLog_sends _, fun {old l crossed} _ crossing => ?_,
      .nil, ?_, .of_head_left size' gone others read fun order => order.first_ordinary at_.aligned ordinary read place prior,
      by simp [(publicLayerLog_model _).1, udpRetriedItems, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    · have whole := crossing.items ([.down (.request unit.requested), .unsent why] : List PublicUdpHistoryItem) (by simp)
      exact whole
    · refine ⟨ledger, ⟨by rw [error]; rfl, fun j some_ => ?_⟩, ?_,
        udpRunRefused q (earlier ++ later) why, earlier ++ later, ?_, aligned⟩
      · obtain rfl := Option.some.inj some_
        exact ⟨_, gone, owedRow.trans row⟩
      · have logged := carried.logged.settled.left u.chosen
        rw [ColdWildcardLookups.set_idle idle] at logged
        change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ _))
        rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]; exact logged
      · simpa only [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, udpRetriedEvents,
          udpRetriedItems, publicSourceRetried, PublicUdpLog.model_append, (publicLayerLog_model _).1] using state

end Step

#print axioms UdpCarried.unsent

end StackGlue.Poll
