import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryTable
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingStep

/-! # Native `udp_step` that refused or kept an ordinary packet while wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The native step answered `.Retry` for the ordinary packet first on the row
`prepare` chose. -/
theorem coldWildcardResolving_udp_step_ordinary_retry_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {history : ColdWildcardResolvingHistory}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set)
    (ordinary : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = false) :
    ColdWildcardResolvingOrdinaryRetry udp c₀ facts₀ n isIp s.stack.last_now history set set' ∧
    UdpRetryOps driver tcp udp isIp s s' now dev dev' set set' := by
  obtain ⟨done, lower⟩ := coldWildcardResolving_udp_step_no_send_of_run storage (by simp) step initial
  refine ⟨?_, lower⟩
  have rows := udpRowsOkOfLawful storage.rows
  have tracked_ : ∀ {ready before after occ phase header},
      ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready s.stack.last_now
        history.base before after occ phase header → False := fun head => by
    have := ordinary _ _ head.prepare
    rw [head.tracked, head.selected,
      coldWildcardAt_iff.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩] at this
    cases this
  have count : set'.udp.count = n := by
    rw [(udp_step_no_send_of_run (by simp) step).2.1]; exact initial.1
  have oldHead := (show ∀ i, history.lookups i ≠ .none → ∃ t ∈ history.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧
    t.occ.family = .v6 from let ⟨_, _, _, _, st⟩ := initial; st.body.lookupHead)
  have settledHeads := ColdWildcardHeadsKept.settled history.base.tracked history.lookups
  cases done with
  | wildcardDeferred head _ _ _ | wildcardWaits _ _ head _ _ _ _ _ | wildcardRefused head _ _ _ =>
    exact (tracked_ head).elim
  | ordinaryDeferred head deferred row at_ => exact .deferred head deferred row at_
  | ordinaryRefused head _ unsent =>
    obtain rfl := head.chosen
    obtain ⟨_, sound, idle, _, q, tagged, p, readyP, _, cleared, _, _, before, ready, untracked⟩ :=
      coldWildcardResolving_prepare_ordinary storage initial head.prepare head.ordinary
    obtain ⟨p', unsentP, cleared'⟩ := udp_unsent_cleared rows cleared unsent
    rw [show history.lookups.set _ .none = history.lookups from
      idle ▸ Function.update_eq_self ..] at cleared'
    obtain ⟨_, behind, _, _, noneFailed, earlier, packet, later, src, addrs, sent, selected, after⟩ :=
      coldWildcardMany_unsent_ordinary_state storage before sendFacts ready untracked unsentP
    have chosen := cleared.choice.1
    rw [List.map_map, Function.comp_def, chosen] at after
    rw [chosen] at behind
    have keptHeads := ColdWildcardHeadsKept.behind_idle idle history.base.tracked
    have begun := before.toOwing.of_ready rows cleared (settledHeads.lookupHead oldHead) fun _ => sound
    have finish := after.toOwing.of_ready rows cleared' (keptHeads.lookupHead oldHead) fun _ => sound
    have selected := selected.put_back rows cleared idle
    obtain ⟨_, _, _, _, _, read, view, _⟩ := selected.entry
    have left := udp_unsent_head_of_run rows read view unsent
    obtain ⟨_, _, _, _, _, _, at0, at1, view0, view1⟩ := left.row
    exact .refused head idle unsent begun selected left (fun t ht => behind t.settled (List.mem_map_of_mem ht))
      (fun t ht => begun.body.kept_behind_head at0 at1 view0 view1 left.other (List.mem_map_of_mem ht)
        (behind t.settled (List.mem_map_of_mem ht)))
      finish ⟨count, keptHeads.logged initial.2.1 [], _, _, finish⟩ (noneFailed.put_back rows cleared' sound)
  | ordinaryWaits ethernet ipv6 head waiting deferred alone onlyWait _ =>
    obtain rfl := head.chosen
    obtain ⟨_, sound, idle, _, q, tagged, p, readyP, _, cleared, _, _, before, ready, untracked⟩ :=
      coldWildcardResolving_prepare_ordinary storage initial head.prepare head.ordinary
    have begun := before.toOwing.of_ready rows cleared (settledHeads.lookupHead oldHead) fun _ => sound
    obtain ⟨⟨markedP, waitingP, clearedM⟩, sameChosen, sameCount, live⟩ := udp_waiting_cleared rows idle cleared waiting
    obtain ⟨sock0, read0, _⟩ := head.row
    obtain ⟨p', deferredP, cleared'⟩ := udp_deferred_cleared rows (sameCount.trans begun.body.count)
      (by rw [sameChosen]; exact head.inside) (by rw [sameChosen]; exact live ⟨sock0, read0⟩) clearedM deferred
    obtain ⟨_, kept, ⟨sock, d, row, row'⟩, earlier, packet, later, src, addrs, sent, selected, after⟩ :=
      coldWildcardMany_waits_ordinary_state storage before ready untracked ipv6 waitingP deferredP
    have chosen := cleared.choice.1
    rw [chosen, cleared.same_row rows idle] at row
    rw [chosen, cleared'.same_row rows idle] at row'
    have twice : (history.base.tracked.map (·.settled)).map (·.settled) = history.base.tracked.map (·.settled) := by
      rw [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨_, _, phase⟩ := t
      cases phase <;> rfl
    rw [twice, chosen] at after
    have finish := after.toOwing.of_ready rows cleared' (settledHeads.lookupHead oldHead) fun _ => sound
    have put := udp_deferred_row_of_run rows begun.body.count head.inside alone
    exact .waits ethernet ipv6 head idle waiting deferred alone onlyWait begun (selected.put_back rows cleared idle)
      ⟨sock, d, row, row'⟩ (fun j hj => (onlyWait.other j hj).trans (put.other j hj))
      (fun t ht => (kept _ (List.mem_map_of_mem ht)).put_back cleared cleared')
      finish ⟨count, settledHeads.logged initial.2.1 [], _, _, finish⟩

#print axioms coldWildcardResolving_udp_step_ordinary_retry_of_run

end StackGlue.Poll
