import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollPublicPollJoinUdpShown
import StackProofs.Top.Glue.PollNetTraceBootstrapPermission
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

/-! # `emit` after a `prepare` that answered, in the form the composition takes

The call returns. The unit it passed to IP is the SEND prepared, with the octets of one
accepted datagram, whose number ends as sent. One that goes from 0.0.0.0 had its permission. -/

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

theorem UdpCarried.emit {u : UdpState} (storage : UdpStorageLaws mem) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (now : U64) {out : Slice U8} (size : out.length = unit.len.val) :
    ∃ u' wire id, udpEmit mem u now out = ok (u', wire) ∧ wire.length = unit.len.val ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [(id, .sent wire.val)] [.down (.unit unit.requested wire.val)] ∧
      (unit.requested.initializing = true → UdpMayGo mem u accepted id) := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  have payload := ready.request.2.1
  obtain ⟨e, queued, sends, chosen, asked⟩ | ⟨k, earlier, packet, later, src, addrs, sent, selected, _⟩ := at_.head
  · obtain ⟨u', wire, run, ⟨addrs, sameIp, emitted⟩, state⟩ :=
      at_.state.emit_entry (now := now) storage queued sends chosen ready asked size
    have length : wire.length = unit.len.val := by
      rw [emitted.length, asked.len]; exact congrArg (8 + ·) (octs_length _)
    let after := next.entrySent e (e.sendSource u) wire.val
    obtain ⟨id, entry, next', place, left, aligned⟩ := at_.aligned.source_leaves (after := after) at_.ordered queued rfl
      at_.noRefusal.symm (by simp [after, PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl)
    have sent : e.occ.Sends entry.accepted := carried.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    have encodes := emitted.encodes
    rw [sent.datagram_eq] at encodes
    have clear : u'.send_error = none := by rw [emitted.frame]; exact at_.free
    have crosses {old l crossed} (crossing : PublicUdpCrossing old l crossed) := by
      have whole := (crossing.inside (event := .source (e.selectEvent (e.sendSource u)))
        (by rcases e with _ | _ | _ <;> exact ⟨rfl, rfl, rfl⟩)).wrote
        (e.emit_wrote u wire.val) (asked.asks ready) (length.trans payload.symm)
      rwa [List.append_assoc] at whole
    refine ⟨u', wire, id, run, length, ⟨after, [], _, next', none,
      by simp [after, PublicSourceHistory.entrySent, PublicSourceHistory.next], rfl, rfl,
      fun _ => crosses,
      .cons ⟨_, left.left, .sent (e.asked_send sent asked ready) sameIp encodes⟩ .nil,
      ⟨left.ended carried.ledger ⟨addrs, encodes⟩, ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩,
        carried.told.free at_.free crosses (by simp) (at_.aligned.numbers aligned (by
          simp [after, PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl)) rfl (by rw [clear]; rfl), ?_, q, tagged, ?_,
        aligned⟩, left.ledgerKept, fun _ h => by rcases e with _ | _ | _ <;> cases h⟩, fun acquires => ?_⟩
    · have same_ : after.log.lookups = next.log.lookups := by
        simp [after, PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl
      rw [same_]; exact carried.logged.left e.slot e.pos
    · rcases e with _ | _ | _ <;> simpa [after, PublicSourceHistory.entrySent, PublicSourceHistory.next, PublicUdpLog.model,
        List.filterMap_append] using state
    · rw [asked.initializing] at acquires
      cases e with
      | wildcard | named => cases acquires
      | bootstrap t =>
        exact ⟨entry, t, left.at_, by rw [PublicUdpOrdinalEntry.sourceEntry, place]; rfl,
          at_.state.body.bootstrap_goes queued sends ready chosen⟩
  · obtain ⟨u', wire, run, emitted, _, state⟩ :=
      at_.state.emit_ordinary (now := now) storage sendFacts ready selected size
    let items : List UdpPullHistoryItem := [.down (.unit unit.requested wire.val)]
    let after := next.next [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent] (publicLayerLog items)
      (publicSourceLeft next.entries u.chosen k) none
    obtain ⟨id, entry, next', _, place, left, aligned⟩ := at_.aligned.packet_leaves (after := after) selected.split
      selected.ordinary selected.before rfl at_.noRefusal.symm
      (by simp [after, PublicSourceHistory.next, publicLayerLog_sends])
    have held := carried.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    have request := held.2.1
    have encodes := emitted.encodes
    unfold udpDatagramOf at encodes
    rw [request] at encodes
    have clear : u'.send_error = none := by rw [emitted.frame]; exact at_.free
    have shown := ordinary_shown ready selected held emitted.encodes
    have crosses {old l crossed} (crossing : PublicUdpCrossing old l crossed) :=
      crossing.layer items (by simp [items, PublicUdpHistoryItem.layerEvent])
    refine ⟨u', wire, id, run, emitted.length.trans selected.len.symm,
      ⟨after, _, publicLayerLog items, next', none, rfl, rfl, publicLayerLog_sends _,
      fun _ => crosses,
      .cons ⟨_, left.left, shown⟩ .nil,
      ⟨left.ended carried.ledger ⟨addrs, encodes⟩, ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩,
        carried.told.free at_.free crosses (by simp [items, PublicUdpHistoryItem.layerEvent])
          (at_.aligned.numbers aligned (by simp [after, PublicSourceHistory.next, publicLayerLog_sends])) rfl
          (by rw [clear]; rfl), ?_,
        udpRunSent q (earlier ++ later), earlier ++ later, ?_, aligned⟩, left.ledgerKept, by simp [items, (publicLayerLog_model _).1, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩,
      fun acquires => ?_⟩
    · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ publicLayerLog items))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]
      exact carried.logged.left u.chosen k
    · simpa only [after, items, PublicSourceHistory.next, PublicUdpLog.model_append, (publicLayerLog_model _).1,
        List.map_cons, List.map_nil] using state
    · cases shown with | sent asked => cases held.2.2.2.1.symm.trans (asked.permitted.mp acquires)

end Step

#print axioms UdpCarried.emit

end StackGlue.Poll
