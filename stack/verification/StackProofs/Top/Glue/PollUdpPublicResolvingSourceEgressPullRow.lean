import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPullOther
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPulled
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPull

/-! # Every native `pull` with no SEND error owed, on the history of every public SEND -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSource_pull_idle_on_rows (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {now : U64} {p : layer.Pulled Ab}
    (initial : history.OnRows udp c₀ facts₀ n set) (free : set.udp.udp.send_error = none)
    (run : udpPull (udpMemOf udp) set.udp.udp now = ok (p, u')) :
    ∃ c after, SimConfig (udpMemOf udp) c set.udp.udp.source4 set.udp.udp.source6 set.udp.udp.size4_max
        set.udp.udp.size6_max set.udp.udp.addresses set.udp.udp.send_error set.udp.udp.send_error_at ∧
      PublicSourcePulled c₀ facts₀ c history set.udp.udp p after ∧
      after.OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp := u' } } := by
  have laws := udpRowsOkOfLawful storage.rows
  have whole := initial
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨clear, _⟩ := st.body.free free
  rw [clear] at st
  let c := cfgWithLive c₀ q.live
  have stays : ∀ {tagged}, PublicSourceState (udpMemOf udp) c₀ facts₀ n u' history.ordinary history.log.model q tagged
      (history.entries.map (·.settled)) history.lookups none →
      (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups).OnRows udp c₀ facts₀ n
        { set with udp := { set.udp with udp := u' } } := fun next => by
    rw [clear]; exact PublicSourceHistory.extended_quiet rfl rfl (logged.settled.more []) next
  have keeps : ∀ e : PublicSourceEntry, (e.rechecked c.s4 c.s6 c.addrs).occ = e.occ ∧
      (e.rechecked c.s4 c.s6 c.addrs).pos = e.pos := fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩
  have dropped : ∀ i, PublicSourceLookupsLogged (publicSourceDropped c history.entries i)
      (history.lookups.set i .none) history.log.lookups := fun i =>
    (logged.settled.left i).map _ (PublicSourceEntry.onRow_keeps keeps)
  obtain ⟨s1, r, select⟩ := udp_select_run laws st.body.count now
  cases r with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((udp_pull_of_no_sender free select).symm.trans run)
    exact ⟨c, _, st.body.config, .stays, stays (st.with_selection laws select.frame select.count select.rows)⟩
  | some i =>
  cases front : publicSourceAt history.entries i 0 with
  | false =>
    have idle := st.body.ordinary_idle front
    obtain ⟨rfl, next⟩ | ⟨earlier, packet, later, why, q', split, first, answer, next⟩ :=
      st.pull_ordinary storage sendFacts free front select run
    · exact ⟨c, _, st.body.config, .stays, stays next⟩
    · have left := dropped i
      rw [ColdWildcardLookups.set_idle idle] at left
      obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries i)
      refine ⟨c, _, st.body.config, .ordinary front st.run (by rw [← st.body.queueMap, split]) first idle answer, ?_⟩
      rw [clear]
      refine PublicSourceHistory.extended (items := pulled p) ?_ ?_ (left.more []) next
      · rw [PublicUdpLog.model_append, model, List.append_nil]; exact (publicLayerLog_model _).1
      · rw [PublicUdpLog.lookups_append, looks, List.append_nil]; exact (publicLayerLog_model _).2
  | true =>
    obtain ⟨e, queued, rfl, head⟩ := publicSourceAt_iff.mp front
    cases e with
    | bootstrap t =>
      obtain ⟨rfl, next⟩ | ⟨fits, rfl, size, next⟩ := st.pull_bootstrap storage free queued head select run
      · exact ⟨c, _, st.body.config, .stays, stays next⟩
      · obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
        refine ⟨c, _, st.body.config, .bootstrap queued head size, ?_⟩
        rw [clear]
        exact PublicSourceHistory.extended_quiet model looks ((dropped t.occ.slot).more []) next
    | late occ pos =>
      obtain rfl : pos = 0 := head
      obtain ⟨rfl, next⟩ | ⟨rfl, unfit, next⟩ := st.pull_late storage free queued select run
      · exact ⟨c, _, st.body.config, .stays, stays next⟩
      · obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries occ.slot)
        refine ⟨c, _, st.body.config, .late queued unfit, ?_⟩
        rw [clear]
        refine PublicSourceHistory.extended_quiet ?_ ?_ ((dropped occ.slot).more []) next
        · cases occ <;> exact model
        · cases occ <;> exact looks
    | named t =>
      obtain ⟨c', after, config, pull, next⟩ := publicSource_pull_named_on_rows storage whole free queued head select run
      exact ⟨c', after, config, .named queued head pull, next⟩
    | wildcard t =>
      obtain ⟨rfl, next⟩ | ⟨rfl, unchecked, noSource, next⟩ | ⟨rfl, unfit, next⟩ :=
        st.pull_wildcard storage free queued head select run
      · exact ⟨c, _, st.body.config, .stays, stays next⟩
      · exact ⟨c, _, st.body.config, .waits queued head unchecked noSource, stays next⟩
      · obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
        refine ⟨c, _, st.body.config, .wildcard queued head unfit, ?_⟩
        rw [clear]
        exact PublicSourceHistory.extended_quiet model looks ((dropped t.occ.slot).more []) next

#print axioms publicSource_pull_idle_on_rows

end StackGlue.Poll
