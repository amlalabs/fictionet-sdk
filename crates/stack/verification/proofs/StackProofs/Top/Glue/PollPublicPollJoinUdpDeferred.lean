import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLater
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # `deferred`, alone or after `waiting_for_v6`, in the form the composition takes

Both calls return. The same datagram stays in its place with its number, and the
lookup is the one Link named. -/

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

/-- "Later" for the chosen entry `e`, with the lookup it waits for if there is one. -/
private theorem entry_later {u u' : UdpState} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended none)
    (at_ : UdpHeadAt mem c₀ facts₀ n u next accepted unit q tagged) {e : PublicSourceEntry} (queued : e ∈ next.entries)
    (token : Option U128) (now : U64) (clear : u'.send_error = none)
    (state : PublicSourceState mem c₀ facts₀ n u' next.ordinary next.log.model q tagged
      (publicSourceRetried next.entries e.slot e.pos (.later token)) none) :
    UdpGoesOn mem c₀ facts₀ n next accepted ended u' []
      (token.toList.map (fun hop => .waiting hop.val) ++ [.deferred (callTime now)]) := by
  let after := next.entryRetried now e (e.sendSource u) (.later token)
  have sends : after.log.sends = next.log.sends := by
    cases token <;> simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.sends,
      List.filterMap_append]
  obtain ⟨f, keeps, occ, entries⟩ : ∃ f, KeepsBootstraps f ∧ (∀ e, (f e).occ = e.occ) ∧
      publicSourceRetried next.entries e.slot e.pos (.later token) = next.entries.map f := by
    cases token with
    | none => exact ⟨_, .same, fun _ => rfl, (List.map_id' _).symm⟩
    | some hop => exact ⟨_, .waits e.slot e.pos (.resolving hop), fun e => by split <;> simp, rfl⟩
  let log : PublicUdpLog := .source (e.selectEvent (e.sendSource u)) ::
    (token.toList.map (fun hop => .lookup (.waits e.occ (e.sendSource u) hop)) ++
      [.source (.deferred e.occ (e.sendSource u) (callTime now))])
  have crosses {old l crossed} (crossing : PublicUdpCrossing old l crossed) : PublicUdpCrossing old (l ++ log)
      (crossed ++ (token.toList.map (fun hop => .waiting hop.val) ++ [.deferred (callTime now)])) := by
    have asked := crossing.inside (event := .source (e.selectEvent (e.sendSource u)))
      (by rcases e with _ | _ | _ <;> exact ⟨rfl, rfl, rfl⟩)
    cases token with
    | none =>
      have whole := asked.later (occ := e.occ) (source := e.sendSource u) (clock := callTime now)
      rwa [List.append_assoc] at whole
    | some hop =>
      have whole := (asked.waits (occ := e.occ) (source := e.sendSource u) (hop := hop)).later
        (occ := e.occ) (source := e.sendSource u) (clock := callTime now)
      rwa [List.append_assoc, List.append_assoc, List.append_assoc] at whole
  refine ⟨after, [], log, accepted.map (PublicUdpOrdinalEntry.mapSource f), none,
    by simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next], rfl, by cases token <;> rfl,
    fun _ => crosses, by cases token <;> exact .nil,
    ⟨by rw [List.append_nil]; exact carried.ledger.map _ (PublicUdpOrdinalEntry.mapSource_stays occ),
      ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩,
      ((carried.told.passes crosses (by cases token <;> simp) (clear.trans at_.free.symm)).source f).ended_nil, ?_, q, tagged, ?_,
      at_.aligned.of_source_map (after := after) f entries at_.noRefusal.symm sends⟩,
    .mapSource accepted keeps, fun _ h => by cases token <;> cases h⟩
  · cases token with
    | none =>
      have same_ : after.log.lookups = next.log.lookups := by
        simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
      rw [same_]; exact carried.logged
    | some hop =>
      have same_ : after.log.lookups = next.log.lookups ++ [.waits e.occ (e.sendSource u) hop] := by
        simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
      rw [same_]; exact carried.logged.waits at_.ordered queued (e.sendSource u) hop
  · cases token <;> simpa [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.model,
      List.filterMap_append] using state

theorem UdpCarried.deferred {u : UdpState} (storage : UdpStorageLaws mem)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (now : U64) : ∃ u', udpDeferred mem u now = ok u' ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [] [.deferred (callTime now)] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  obtain ⟨u', run⟩ := udp_deferred_returns storage.rows at_.state.body.count now
  refine ⟨u', run, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, sending⟩ := ready.sends
  obtain ⟨error, state⟩ := at_.state.deferred storage sending.read run
  have clear := error.trans at_.free
  obtain ⟨e, queued, _⟩ | _ := at_.head
  · exact entry_later carried at_ queued none now clear state
  · let after := next.next [] (publicLayerLog [.deferred (callTime now)]) next.entries none
    have crosses {old l crossed} (crossing : PublicUdpCrossing old l crossed) :=
      crossing.model (PublicUdpHistoryItem.layerEvent (.deferred (callTime now))) trivial
    refine ⟨after, [], publicLayerLog [.deferred (callTime now)], accepted, none, rfl, rfl,
      publicLayerLog_sends _,
        fun _ => crosses, .nil,
      ⟨by rw [List.append_nil]; exact carried.ledger, ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩,
        (carried.told.passes crosses (by simp [PublicUdpHistoryItem.layerEvent]) (clear.trans at_.free.symm)).ended_nil, ?_, q,
            tagged, ?_,
        at_.aligned.of_same rfl at_.noRefusal.symm (by simp [after, PublicSourceHistory.next, publicLayerLog_sends])⟩,
      .refl _, by simp [(publicLayerLog_model _).1, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ _))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]; exact carried.logged
    · change PublicSourceState _ c₀ facts₀ n u' (next.ordinary ++ []) (PublicUdpLog.model (next.log ++ _)) q tagged _ _
      rw [PublicUdpLog.model_append, (publicLayerLog_model _).1, List.append_nil]; exact state.told_deferred now

theorem UdpCarried.waiting {u : UdpState} (storage : UdpStorageLaws mem)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (v6 : ∃ address, unit.requested.destination = .V6 address) (now : U64) (hop : U128) :
    ∃ marked u', udpWaitingV6 mem u hop = ok marked ∧ udpDeferred mem marked now = ok u' ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [] [.waiting hop.val, .deferred (callTime now)] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨address, family⟩ := v6
  obtain ⟨_, _, _, _, _, _, _, sending⟩ := ready.sends
  obtain ⟨marked, mark⟩ := udp_waits_v6_returns storage.metas storage.rows at_.state.body.reads ready.queued hop
  obtain ⟨_, row, _⟩ := udp_waiting_next laws sending.read mark
  have read := row.written
  rw [show u.chosen = marked.chosen by rw [row.fields]] at read
  have same_ : marked.send_error = u.send_error := by rw [row.fields]
  obtain ⟨u', run⟩ := udp_deferred_returns storage.rows (row.count.trans at_.state.body.count) now
  refine ⟨marked, u', mark, run, ?_⟩
  obtain ⟨e, queued, sends, slot, asked⟩ | ⟨k, earlier, packet, later, src, addrs, sent, selected, destination⟩ := at_.head
  · obtain ⟨error, state⟩ := (at_.state.waits_entry storage queued sends slot
      (e.isV6_remote.mpr ⟨address, asked.destination.symm.trans family⟩) mark).deferred storage read run
    exact entry_later carried at_ queued (some hop) now ((error.trans same_).trans at_.free) state
  · obtain ⟨error, state⟩ := (at_.state.waits_ordinary storage ready selected
      (by rw [destination, family]; rfl) mark).deferred storage read run
    have clear := (error.trans same_).trans at_.free
    have told := state.told_deferred now
    rw [List.append_assoc] at told
    let items : List UdpPullHistoryItem := [.waiting hop.val, .deferred (callTime now)]
    let after := next.next [udpWaitingEvent hop] (publicLayerLog items) next.entries none
    obtain ⟨id, entry, at_id, plain, aligned⟩ := at_.aligned.packet_waits (after := after) hop selected.split rfl
      at_.noRefusal.symm (by simp [after, PublicSourceHistory.next, publicLayerLog_sends])
    have stays := entry.mapPacket_stays (f := (udpPacketWaiting · hop)) fun _ => ⟨rfl, rfl⟩
    have crosses {old l crossed} (crossing : PublicUdpCrossing old l crossed) :=
      crossing.layer items (by simp [items, PublicUdpHistoryItem.layerEvent])
    refine ⟨after, _, publicLayerLog items, _, none, rfl, rfl, publicLayerLog_sends _,
      fun _ => crosses, .nil,
      ⟨by rw [List.append_nil]; exact carried.ledger.set at_id stays, ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩,
        carried.told.free at_.free crosses (by simp [items, PublicUdpHistoryItem.layerEvent])
          (at_.aligned.numbers aligned (by simp [after, PublicSourceHistory.next, publicLayerLog_sends])) rfl
          (by rw [clear]; rfl), ?_,
        udpRunWaiting q (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later), _, ?_, aligned⟩,
      .set _ at_id (entry.mapPacket_place _) (by rw [entry.mapPacket_source, plain]; exact fun _ => nofun),
      by simp [items, (publicLayerLog_model _).1, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ _))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]; exact carried.logged
    · change PublicSourceState _ c₀ facts₀ n u' (next.ordinary ++ _) (PublicUdpLog.model (next.log ++ _)) _ _ _ _
      rw [PublicUdpLog.model_append, (publicLayerLog_model _).1]; exact told

end Step

#print axioms UdpCarried.deferred
#print axioms UdpCarried.waiting

end StackGlue.Poll
