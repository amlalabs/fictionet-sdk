import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLater
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryLater

/-! # `deferred`, alone or after `waiting_for_v6`, in the form the composition takes

Both calls return. The same datagram stays first on its row with its number, and the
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
variable {owing : Option Nat} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

/-- The ledger when every entry only forgot a source chosen before. -/
theorem UdpLedger.settled (old : UdpLedger accepted ended owing) :
    UdpLedger (accepted.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)) ended owing := by
  refine old.moved (List.length_map _) fun id a b readA readB => ?_
  rw [List.getElem?_map, readA] at readB
  obtain rfl := Option.some.inj readB
  exact .mapSource a fun e => e.settled_occ

/-- "Later" for the chosen entry `e`, with the lookup it waits for if there is one. -/
private theorem entry_later {u u' : UdpState} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended none)
    (at_ : UdpHeadAt mem c₀ facts₀ n u next accepted unit q tagged) {e : PublicSourceEntry} (queued : e ∈ next.entries)
    (head : e.pos = 0) (token : Option U128) (now : U64) (clear : u'.send_error = none)
    (state : PublicSourceState mem c₀ facts₀ n u' next.ordinary next.log.model q tagged (next.entries.map (·.settled))
      (next.lookups.retried e.slot (.later token)) none) :
    UdpGoesOn mem c₀ facts₀ n next accepted ended u'
      (token.toList.map (fun hop => .waiting hop.val) ++ [.deferred (callTime now)]) := by
  let after := next.entryRetried now e (e.sendSource u) (.later token)
  have sends : after.log.sends = next.log.sends := by
    cases token <;> simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, PublicUdpLog.sends,
      List.filterMap_append]
  have ⟨aligned, _, _, _⟩ := at_.aligned.source_frame (after := after) PublicSourceEntry.settled
    (fun item => ⟨item.settled_occ, item.settled_pos⟩) rfl at_.noRefusal.symm sends
  refine ⟨after, [], _, accepted.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled), [], none,
    by simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next], rfl, rfl, by cases token <;> rfl,
    fun {old l crossed} _ crossing => ?_, ?_, ?_, .mapSource accepted .settled,
    fun _ h => by cases token <;> cases h⟩
  · have asked := crossing.inside (event := .source (e.selectEvent (e.sendSource u)))
      (by rcases e with _ | _ | _ <;> exact ⟨rfl, rfl, rfl⟩)
    cases token with
    | none =>
      have whole := asked.later (occ := e.occ) (source := e.sendSource u) (clock := callTime now)
      rwa [List.append_assoc] at whole
    | some hop =>
      have whole := (asked.waits (occ := e.occ) (source := e.sendSource u) (hop := hop)).later
        (occ := e.occ) (source := e.sendSource u) (clock := callTime now)
      rwa [List.append_assoc, List.append_assoc, List.append_assoc] at whole
  · cases token <;> exact .nil
  · refine ⟨by rw [List.append_nil]; exact carried.ledger.settled,
      ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩, ?_, q, tagged, ?_, aligned⟩
    · have settled := carried.logged.settled
      cases token with
      | none =>
        have same_ : after.log.lookups = next.log.lookups := by
          simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
        rw [same_]; exact settled
      | some hop =>
        have same_ : after.log.lookups = next.log.lookups ++ [.waits e.occ (e.sendSource u) hop] := by
          simp [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next]; rfl
        have started := settled.waits (List.mem_map_of_mem queued) (by simpa using head) (e.sendSource u) hop
        rw [e.settled_slot, e.settled_occ] at started
        rw [same_]; exact started
    · cases token <;> simpa [after, PublicSourceHistory.entryRetried, PublicSourceHistory.next, publicSourceRetried,
        ColdWildcardLookups.retried, PublicUdpLog.model, List.filterMap_append] using state

theorem UdpCarried.deferred {u : UdpState} (storage : UdpStorageLaws mem)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (now : U64) : ∃ u', udpDeferred mem u now = ok u' ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [.deferred (callTime now)] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  obtain ⟨u', run⟩ := udp_deferred_returns (udpRowsOkOfLawful storage.rows) (now := now) at_.state.body.count at_.inside
  refine ⟨u', run, ?_⟩
  obtain ⟨_, _, sock, _, _, _, _, _, _, rfl, _, read, _⟩ := ready.ready
  obtain ⟨_, error, state⟩ := at_.state.deferred storage at_.inside read run
  have clear := error.trans at_.free
  obtain ⟨e, queued, head, _⟩ | _ := at_.head
  · exact entry_later carried at_ queued head none now clear state
  · let after := next.next [] (publicLayerLog [.deferred (callTime now)]) (next.entries.map (·.settled)) none next.lookups
    have ⟨aligned, _, _, _⟩ := at_.aligned.source_frame (after := after) PublicSourceEntry.settled
      (fun item => ⟨item.settled_occ, item.settled_pos⟩) rfl at_.noRefusal.symm
      (by simp [after, PublicSourceHistory.next, publicLayerLog]; rfl)
    refine ⟨after, [], publicLayerLog [.deferred (callTime now)],
      accepted.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled), [], none, rfl, rfl, rfl,
      publicLayerLog_sends _,
        fun {old l crossed} _ crossing => crossing.model
          (PublicUdpHistoryItem.layerEvent (.deferred (callTime now))) nofun, .nil, ?_,
      .mapSource accepted .settled,
      by simp [(publicLayerLog_model _).1, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    refine ⟨by rw [List.append_nil]; exact carried.ledger.settled,
      ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩, ?_, q, tagged, ?_, aligned⟩
    · change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ _))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]; exact carried.logged.settled
    · change PublicSourceState _ c₀ facts₀ n u' (next.ordinary ++ []) (PublicUdpLog.model (next.log ++ _)) q tagged _ _ _
      rw [PublicUdpLog.model_append, (publicLayerLog_model _).1, List.append_nil]; exact state.told_deferred now

theorem UdpCarried.waiting {u : UdpState} (storage : UdpStorageLaws mem)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (ready : RetainedReady mem u n unit)
    (v6 : ∃ address, unit.requested.destination = .V6 address) (now : U64) (hop : U128) :
    ∃ marked u', udpWaitingV6 mem u hop = ok marked ∧ udpDeferred mem marked now = ok u' ∧
      UdpGoesOn mem c₀ facts₀ n next accepted ended u' [.waiting hop.val, .deferred (callTime now)] := by
  obtain ⟨rfl, q, tagged, at_⟩ := carried.head ready
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨marked, mark, _⟩ := waiting_for_v6_effect mem laws u hop
  obtain ⟨address, family⟩ := v6
  obtain ⟨_, _, sock, _, _, m, rest, _, _, rfl, _, read, view, _⟩ := ready.ready
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    have := view.len; rw [empty] at this; simp at this
  have written := udp_waiting_written laws read live mark
  have chosen : marked.chosen = u.chosen := by rw [written.fields]
  have inside : marked.chosen.val < n.val := by rw [chosen]; exact at_.inside
  have readM := written.written
  rw [← chosen] at readM
  have sameError : marked.send_error = u.send_error := by rw [written.fields]
  obtain ⟨u', run⟩ := udp_deferred_returns laws (now := now) (written.count.trans at_.state.body.count) inside
  refine ⟨marked, u', mark, run, ?_⟩
  obtain ⟨e, queued, head, slot, asked⟩ | ⟨ordinary, idle, earlier, packet, later, src, addrs, sent, selected, destination⟩ :=
    at_.head
  · obtain ⟨_, waits⟩ := at_.state.waits_entry storage queued head slot
      (e.isV6_remote.mpr ⟨address, asked.destination.symm.trans family⟩) read live mark
    obtain ⟨_, error, state⟩ := waits.deferred storage inside readM run
    exact entry_later carried at_ queued head (some hop) now ((error.trans sameError).trans at_.free) state
  · obtain ⟨_, waits⟩ := at_.state.waits_ordinary storage at_.free at_.inside ordinary selected
      (by rw [destination, family]; rfl) mark
    obtain ⟨_, error, state⟩ := waits.deferred storage inside readM run
    have clear := (error.trans sameError).trans at_.free
    have told := state.told_deferred now
    rw [List.append_assoc] at told
    let items : List UdpPullHistoryItem := [.waiting hop.val, .deferred (callTime now)]
    let after := next.next [udpWaitingEvent hop] (publicLayerLog items) (next.entries.map (·.settled)) none next.lookups
    obtain ⟨id, entry, next', readId, place, _, aligned, gone, size, others⟩ := at_.aligned.ordinary_head_waits
      (after := after) hop selected.split selected.first rfl at_.noRefusal.symm
      (by simp [after, items, PublicSourceHistory.next, publicLayerLog]; rfl)
    have ledger : UdpLedger next' ended none := by
      refine carried.ledger.moved size fun j a b readA readB => ?_
      by_cases here : j = id
      · subst here
        obtain rfl := Option.some.inj (readA.symm.trans readId)
        obtain rfl := Option.some.inj (gone.symm.trans readB)
        exact .waitOrdinary a hop
      · rw [others j here, readA] at readB
        obtain rfl := Option.some.inj readB
        exact .mapSource a fun e => e.settled_occ
    have boot : UdpLedgerKept accepted next' := by
      refine .of_one size gone (fun t is_ => ?_) others KeepsBootstraps.settled.mapSource fun order =>
        order.of_same size fun j a b readA readB slot => ?_
      swap
      · by_cases here : j = id
        · subst here
          obtain rfl := Option.some.inj (readA.symm.trans readId)
          obtain rfl := Option.some.inj (gone.symm.trans readB)
          obtain ⟨_, _, _ | _ | _, _⟩ := a <;> rfl
        · rw [others j here, readA] at readB
          exact Option.some.inj readB ▸ KeepsBootstraps.settled.mapSource_place a slot
      obtain ⟨_, queued⟩ := PublicUdpOrdinalEntry.queued_packet place
      unfold PublicUdpOrdinalEntry.waitOrdinary PublicUdpOrdinalEntry.sourceEntry at is_
      rw [queued] at is_
      cases is_
    refine ⟨after, _, publicLayerLog items, next', [], none, rfl, rfl, rfl,
      publicLayerLog_sends _,
        fun {old l crossed} _ crossing => crossing.items
          [.waiting hop.val, .deferred (callTime now)] (by simp), .nil, ?_,
      boot,
      by simp [items, (publicLayerLog_model _).1, PublicUdpHistoryItem.layerEvent, UdpUserEvent]⟩
    refine ⟨by rw [List.append_nil]; exact ledger,
      ⟨by rw [clear]; rfl, fun _ no => nomatch no⟩, ?_,
      udpRunWaiting q (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later), _, ?_, aligned⟩
    · change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ _))
      rw [PublicUdpLog.lookups_append, (publicLayerLog_model _).2, List.append_nil]; exact carried.logged.settled
    · change PublicSourceState _ c₀ facts₀ n u' (next.ordinary ++ _) (PublicUdpLog.model (next.log ++ _)) _ _ _ _ _
      rw [PublicUdpLog.model_append, (publicLayerLog_model _).1]; exact told

end Step

#print axioms UdpCarried.deferred
#print axioms UdpCarried.waiting

end StackGlue.Poll
