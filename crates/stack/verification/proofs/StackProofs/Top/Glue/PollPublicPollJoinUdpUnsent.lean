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
variable {owing : Option Nat} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}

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
    have ⟨owes, _, _, _⟩ := aligned.set_owed (after := after) left.left at_.noRefusal e.occ (e.owes why) rfl rfl
      (by simp [middle, after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl)
    have sent : e.occ.Sends entry.accepted := carried.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    have error := congrArg Udp.send_error write.frame
    have asks : entry.accepted.Asked unit.requested := e.asked_send sent asked ready
    have sends : after.log.sends = next.log.sends := by
      simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
    have crosses {old l crossed} (same_ : old ++ l.sends = next.log.sends) (crossing : PublicUdpCrossing old l crossed) :=
      crossing.refused (e.select_selects u) (e.unsent_refused why) (asked.asks ready) ⟨entry.accepted, by
        rw [same_, ← carried.sends]; exact List.mem_map_of_mem (List.mem_of_getElem? left.at_), asks⟩
    refine ⟨after, [], _, _, none, by simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next],
      rfl, rfl, crosses,
      .nil, ⟨left.move carried.ledger (.owes e.occ (e.owes why) sent), ⟨by rw [error]; rfl, fun _ no => nomatch no⟩, ?_, ?_, q,
        tagged, ?_, owes⟩, left.ledgerKept.trans (.set _ left.left (fun _ => rfl) fun _ => nofun),
      fun _ h => by cases e <;> cases h⟩
    · rw [List.append_nil]
      have here {new : PublicUdpOrdinalEntry} : (next'.set id new)[id]? = some new :=
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp left.left).1
      exact carried.told.refused at_.free (crosses rfl) (at_.aligned.numbers owes sends) (by rw [error, (asked.asks ready).options]; rfl) here asks (.inr ⟨_, here, rfl⟩)
    · have same_ : after.log.lookups = next.log.lookups := by
        simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
      rw [same_]; exact carried.logged.left e.slot e.pos
    · cases e <;> simpa [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.model,
        publicSourceRetried, List.filterMap_append] using state
  · let after := next.ordinaryRetried c₀ q now u.chosen k packet src sent unit (.never why)
    obtain ⟨id, entry, next', _, place, left, aligned⟩ := at_.aligned.packet_leaves (after := after) selected.split
      selected.ordinary selected.before rfl at_.noRefusal.symm
      (by simp [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog_sends])
    have held := carried.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    have asks := ordinary_asked ready selected held
    obtain ⟨write, state⟩ := at_.state.unsent_ordinary (now := now) storage sendFacts ready selected
      (count := UScalar.cast .Usize unit.requested.options.len) (by
        have ⟨same_, length⟩ := entry.accepted.fit.optionOctets (request := entry.accepted.request) rfl
        rw [held.2.1, same_, length, asks.options]; exact U8.cast_Usize_val_eq _) run
    have error := congrArg Udp.send_error write.frame
    have owedRow : u'.send_error_at = u.chosen := by rw [write.frame]
    have crosses {old l crossed} (crossing : PublicUdpCrossing old l crossed) :=
      crossing.layer [.down (.request unit.requested), .unsent why] (by simp [PublicUdpHistoryItem.layerEvent])
    refine ⟨after, _, _, next', some id, rfl, rfl, publicLayerLog_sends _,
      fun _ => crosses,
      .nil, ⟨by rw [List.append_nil]; exact left.slot carried.ledger, ⟨by rw [error]; rfl, fun j some_ => ?_⟩, ?_, ?_,
        udpRunRefused q (earlier ++ later) why, earlier ++ later, ?_, aligned⟩, left.ledgerKept,
      by simp [(publicLayerLog_model _).1, udpRetriedItems, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    · obtain rfl := Option.some.inj some_
      exact ⟨_, left.left, owedRow.trans held.1⟩
    · rw [List.append_nil]
      exact carried.told.refused at_.free crosses (at_.aligned.numbers aligned (by
          simp [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, publicLayerLog_sends])) error left.left
        asks (.inl rfl)
    · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ _))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]
      exact carried.logged.left u.chosen k
    · simpa only [after, PublicSourceHistory.ordinaryRetried, PublicSourceHistory.next, udpRetriedEvents,
        udpRetriedItems, publicSourceRetried, PublicUdpLog.model_append, (publicLayerLog_model _).1] using state

end Step

#print axioms UdpCarried.unsent

end StackGlue.Poll
