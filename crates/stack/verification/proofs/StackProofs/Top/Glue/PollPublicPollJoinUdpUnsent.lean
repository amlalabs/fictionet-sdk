import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollPublicPollJoinUdpShown
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome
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
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [] [.down (.request unit.requested), .unsent why] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  obtain ⟨u', run⟩ := udp_unsent_returns storage.metas storage.payload storage.rows at_.state.body.reads
    ready.queued now why
  refine ⟨u', run, ?_⟩
  obtain ⟨e, queued, sends, chosen, asked⟩ | ⟨k, earlier, packet, later, src, addrs, sent, selected, _⟩ := at_.head
  · obtain ⟨write, state⟩ := at_.state.unsent_entry (now := now) storage at_.free queued sends chosen run
    let middle := next.next [] [] (publicSourceLeft next.entries e.slot e.pos) next.refusal
    let after := next.entryRetried now e (e.sendSource u) (.never why)
    obtain ⟨id, entry, next', place, left, aligned⟩ := at_.aligned.source_leaves (after := middle) at_.ordered queued rfl
      rfl (by simp [middle, PublicSourceHistory.next])
    have ⟨owes, _, _, _⟩ := aligned.set_owed (after := after) left.left at_.noRefusal e.occ why rfl rfl
      (by simp [middle, after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl)
    have sent : e.occ.Sends entry.accepted := carried.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    have error : u'.send_error = some why := by rw [write.frame]
    refine ⟨after, [], _, _, none, by simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next],
      rfl, rfl, rfl, fun {old l crossed} same_ crossing => crossing.refused (e.select_selects u) (e.unsent_refused why)
        (asked.asks ready) ⟨entry.accepted, by
          rw [same_, ← carried.sends]; exact List.mem_map_of_mem (List.mem_of_getElem? left.at_),
          e.asked_send sent asked ready⟩,
      .nil, ⟨left.move carried.ledger (.owes e.occ why sent), ⟨by rw [error]; rfl, fun _ no => nomatch no⟩, ?_, q,
        tagged, ?_, owes⟩, left.ledgerKept.trans (.set _ left.left (fun _ => rfl) fun _ => nofun),
      fun _ h => by cases e <;> cases h⟩
    · have same_ : after.log.lookups = next.log.lookups := by
        simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
      rw [same_]; exact carried.logged.left e.slot e.pos
    · cases e <;> simpa [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.model,
        publicSourceRetried, List.filterMap_append] using state
  · obtain ⟨write, state⟩ := at_.state.unsent_ordinary (now := now) storage sendFacts ready selected run
    let after := next.ordinaryRetried c₀ q now u.chosen k packet src sent unit (.never why)
    obtain ⟨id, entry, next', _, place, left, aligned⟩ := at_.aligned.packet_leaves (after := after) selected.split
      selected.ordinary selected.before rfl at_.noRefusal.symm
      (by simp [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog_sends])
    have row := (carried.ledger.holds entry (List.mem_of_getElem? left.at_) _ place).1
    have error : u'.send_error = some why := by rw [write.frame]
    have owedRow : u'.send_error_at = u.chosen := by rw [write.frame]
    refine ⟨after, _, _, next', some id, rfl, rfl, rfl, publicLayerLog_sends _,
      fun {old l crossed} _ crossing => crossing.layer [.down (.request unit.requested), .unsent why]
          (by simp [PublicUdpHistoryItem.layerEvent]),
      .nil, ⟨by rw [List.append_nil]; exact left.slot carried.ledger, ⟨by rw [error]; rfl, fun j some_ => ?_⟩, ?_,
        udpRunRefused q (earlier ++ later) why, earlier ++ later, ?_, aligned⟩, left.ledgerKept,
      by simp [(publicLayerLog_model _).1, udpRetriedItems, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    · obtain rfl := Option.some.inj some_
      exact ⟨_, left.left, owedRow.trans row⟩
    · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ _))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]
      exact carried.logged.left u.chosen k
    · simpa only [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, udpRetriedEvents,
        udpRetriedItems, publicSourceRetried, PublicUdpLog.model_append, (publicLayerLog_model _).1] using state

end Step

#print axioms UdpCarried.unsent

end StackGlue.Poll
