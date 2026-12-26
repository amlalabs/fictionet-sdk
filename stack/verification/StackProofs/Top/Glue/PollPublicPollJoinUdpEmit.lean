import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollPublicPollJoinUdpShown
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalEntryEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryEmit

/-! # `emit` after a `prepare` that answered, in the form the composition takes

The call returns. The unit it passed to IP is the SEND prepared, with the octets of one
accepted datagram, whose number ends as sent. -/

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

theorem UdpHeadAt.emit_returns {u : UdpState} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws mem) (at_ : UdpHeadAt mem c₀ facts₀ n u next accepted unit q tagged)
    (ready : RetainedReady mem u n unit) (now : U64) {out : Slice U8} (size : out.length = unit.len.val) :
    ∃ u' wire, udpEmit mem u now out = ok (u', wire) ∧ wire.length = unit.len.val := by
  have b := at_.state.body
  have whole := ready.request.1
  obtain ⟨e, queued, head, chosen, asked⟩ | ⟨_, _, _, packet, _, _, addrs, _, selected, _⟩ := at_.head
  · obtain ⟨_, _, sock, met, pay, m, rest, _, _, rfl, _, read, view, _⟩ := ready.ready
    have slot : e.settled.slot = u.chosen := e.settled_slot.trans chosen.symm
    obtain ⟨_, _, ⟨check, w⟩, wait⟩ := b.front (List.mem_map_of_mem queued) (by simpa using head)
      (by rw [slot]; exact read) view
    obtain ⟨addrs, sameIp⟩ := e.sameIp u
    rw [← asked.source, ← asked.destination] at sameIp
    obtain ⟨u', wire, ran, emitted⟩ := udp_emit_head (now := now) storage.rows b.count b.boot.mode b.bootstrapMode
      ready.ready read view w.entryEq wait sameIp size
    refine ⟨u', wire, ran, emitted.length.trans ?_⟩
    rw [w.octetsEq, octs_length, asked.len]; rcases e with _ | _ | _ <;> rfl
  · obtain ⟨sock, m, rest, met, pay, read, view, status, entry⟩ := selected.entry
    obtain ⟨o, native, _⟩ := entry.outbound
    have pending : packet ∈ q.res.pending := by
      rw [← b.queueMap, selected.split, List.map_append, List.map_cons]
      exact List.mem_append_right _ List.mem_cons_self
    have wait : ∀ a, m.remote = .V4 a → sock.wait_v6 = .None := by
      intro a remote
      have isV4 : packet.request.destination.isV4 = true := by rw [← entry.destination, remote]; rfl
      rw [ipv4SendsReady_of_retained_run at_.state.run packet pending isV4] at status
      generalize sock.wait_v6 = w at status ⊢
      cases status; rfl
    obtain ⟨u', wire, ran, emitted⟩ := udp_emit_head (now := now) storage.rows b.count b.boot.mode b.bootstrapMode
      ready.ready read view native wait selected.sameIp size
    refine ⟨u', wire, ran, emitted.length.trans ?_⟩
    rw [entry.data, selected.len]

theorem UdpCarried.emit {u : UdpState} (storage : UdpStorageLaws mem) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (now : U64) {out : Slice U8} (size : out.length = unit.len.val) :
    ∃ u' wire, udpEmit mem u now out = ok (u', wire) ∧ wire.length = unit.len.val ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [.down (.unit unit.requested wire.val)] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  obtain ⟨u', wire, run, length⟩ := at_.emit_returns storage ready now size
  refine ⟨u', wire, run, length, ?_⟩
  have payload := ready.request.2.1
  obtain ⟨e, queued, head, chosen, asked⟩ | ⟨ordinary, idle, earlier, packet, later, src, addrs, sent, selected, _⟩ :=
    at_.head
  · obtain ⟨⟨addrs, sameIp, emitted⟩, state⟩ :=
      at_.state.emit_entry storage queued head chosen ready asked size run
    obtain ⟨id, entry, read, source, unique⟩ := at_.aligned.queued_source_id at_.ordered queued
    let after := next.entrySent e (e.sendSource u) wire.val
    have sends : after.log.sends = next.log.sends := by
      simp [after, PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl
    have ⟨aligned, size', get⟩ := at_.aligned.source_head_left (after := after) e.slot rfl at_.noRefusal.symm sends
    have gone : (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot))[id]? = some { entry with queued := none } := by
      rw [get, read, Option.map_some, PublicUdpOrdinalEntry.source_head_cleared source head]
    obtain ⟨some_, datagram⟩ := source_holds carried.ledger.holds read source
    have ledger := carried.ledger.left (ends := [(id, .sent wire.val)]) read some_ gone
      (.ended ⟨addrs, datagram ▸ emitted.encodes⟩) size'
      (keeps_behind (fun j other e' readJ sourceJ slot pos =>
        (unique j other e' readJ sourceJ slot (pos.trans head.symm)).symm) fun j _ => get j)
    have clear : u'.send_error = none := by rw [emitted.frame]; exact at_.free
    refine ⟨after, [], _, accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft e.slot), [(id, .sent wire.val)], none, by simp [after, PublicSourceHistory.entrySent,
      PublicSourceHistory.next], rfl, rfl, rfl, fun {old l crossed} _ crossing => ?_,
      .cons ⟨_, gone, .sent (e.asked_send (source_sends carried.ledger.holds read source) asked ready) sameIp
        (datagram ▸ emitted.encodes)⟩ .nil, ?_,
      .of_head_left size' gone (fun j _ => get j) read fun _ => head ▸ PublicUdpOrdinalEntry.place_source source, fun _ h => by rcases e with _ | _ | _ <;> cases h⟩
    · have whole := (crossing.inside (event := .source (e.selectEvent (e.sendSource u))) (by rcases e with _ | _ | _ <;> exact ⟨rfl, rfl, rfl⟩)).wrote
        (e.emit_wrote u wire.val) (asked.asks ready) (length.trans payload.symm)
      rwa [List.append_assoc] at whole
    · refine ⟨ledger, ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩, ?_, q, tagged, ?_, aligned⟩
      · have logged := carried.logged.settled.left e.slot
        have same_ : after.log.lookups = next.log.lookups := by
          simp [after, PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl
        rw [same_]; exact logged
      · rcases e with _ | _ | _ <;> simpa [after, PublicSourceHistory.entrySent, PublicSourceHistory.next, PublicUdpLog.model,
          List.filterMap_append] using state
  · obtain ⟨emitted, _, state, id, entry, next', read, place, prior, aligned, gone, size', others⟩ :=
      publicSource_emit_ordinary_retires_ordinal storage sendFacts at_.aligned at_.noRefusal at_.state ordinary ready
        selected size run
    obtain ⟨some_, _, request⟩ := ordinary_holds carried.ledger.holds read place
    obtain ⟨pos, queuedAt⟩ := PublicUdpOrdinalEntry.queued_packet place
    have held := carried.ledger.holds entry (List.mem_of_getElem? read) _ queuedAt
    have ends : UdpOutcome.Ends entry.accepted (.sent wire.val) := by
      refine ⟨addrs, ?_⟩
      have encodes := emitted.encodes
      unfold udpDatagramOf at encodes
      rw [request] at encodes
      exact encodes
    have ledger := carried.ledger.left read some_ gone (.ended ends) size'
      (keeps_behind (no_source_head at_.aligned ordinary) others)
    have clear : u'.send_error = none := by rw [emitted.frame]; exact at_.free
    refine ⟨next.next [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent]
      (publicLayerLog [.down (.unit unit.requested wire.val)])
      (publicSourceLeft (next.entries.map (·.settled)) u.chosen) none next.lookups, _,
      publicLayerLog [.down (.unit unit.requested wire.val)], next', [(id, .sent wire.val)], none, rfl, rfl, rfl,
      publicLayerLog_sends _,
      fun {old l crossed} _ crossing =>
      crossing.model (PublicUdpHistoryItem.layerEvent (.down (.unit unit.requested wire.val))) nofun,
      .cons ⟨_, gone, ordinary_shown ready selected held emitted.encodes⟩ .nil, ?_,
      .of_head_left size' gone others read fun order => order.first_ordinary at_.aligned ordinary read place prior,
      by simp [(publicLayerLog_model _).1, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    refine ⟨ledger, ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩, ?_, _, _, state, aligned⟩
    have logged := carried.logged.settled.left u.chosen
    rw [ColdWildcardLookups.set_idle idle] at logged
    have same_ : (PublicUdpLog.lookups (next.log ++ publicLayerLog [.down (.unit unit.requested wire.val)])) =
        next.log.lookups := by
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]
    change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ _))
    rw [same_]; exact logged

end Step

#print axioms UdpCarried.emit

end StackGlue.Poll
