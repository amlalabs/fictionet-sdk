import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllOwed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPullRow

/-! # The pull with no report owed, with its totals -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicSourceRechecks_events (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c back entries).sources.filter (·.pullLeaves) = [] ∧
      (publicSourceRechecks c back entries).sources.filterMap (·.handedUp) = [] := by
  constructor <;>
  · induction entries with
    | nil => rfl
    | cons e rest ih => rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> exact ih

theorem publicSource_places_settled (entries : List PublicSourceEntry) :
    (entries.map (·.settled)).map (·.place) = entries.map (·.place) := by
  rw [List.map_map]
  exact List.map_congr_left fun e _ => Prod.ext e.settled_occ e.settled_pos

theorem publicSource_places_rechecked (c : Cfg) (i : Usize) (entries : List PublicSourceEntry) :
    (entries.map (PublicSourceEntry.onRow i (·.rechecked c.s4 c.s6 c.addrs))).map (·.place) = entries.map (·.place)
        := by
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  have keeps := PublicSourceEntry.onRow_keeps (i := i) (g := (·.rechecked c.s4 c.s6 c.addrs))
    (fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩) e
  exact Prod.ext keeps.1 keeps.2

theorem publicSource_places_dropped (c : Cfg) (i : Usize) (entries : List PublicSourceEntry) :
    (publicSourceDropped c entries i).map (·.place) =
      (publicSourceAfterDrops (coldWildcardOneGone i) entries).map (·.place) := by
  unfold publicSourceDropped
  rw [publicSource_places_rechecked, publicSourceLeft_eq, publicSourceAfterDrops_places, publicSource_places_settled,
    ← publicSourceAfterDrops_places]

section Totals

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- A pull that reported nothing. -/
theorem PublicSourcePullTotals.silent {mem : memory.Memory UM U P Rows Addr} {history : PublicSourceHistory}
    {u u' : UdpState} {log : PublicUdpLog} {entries : List PublicSourceEntry}
    (free : u.send_error = none) (clear : history.refusal = none)
    (events : log.sources.filter (·.pullLeaves) = [] ∧ log.sources.filterMap (·.handedUp) = [])
    (places : entries.map (·.place) = history.entries.map (·.place))
    (rows : UdpQueuesLeft mem u.rows u'.rows fun _ => 0)
    (fields : u' = { u with
      rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }) :
    PublicSourcePullTotals mem history u [.Nothing] []
      (history.next [] log entries history.refusal history.lookups) u' := by
  have free' : u'.send_error = none := by rw [fields]; exact free
  refine ⟨⟨_, _, rfl, rfl, events.1, ?_⟩, ?_, (fun _ _ _ no => nomatch no), ?_, rfl, (fun _ no => nomatch no), rows, ?_⟩
  · rw [events.2]
    change [] ++ history.refusal.toList = _
    rw [clear]; rfl
  · unfold udpSlotReports; rw [free, free']; rfl
  · rw [publicSourceLeftCount_nil, publicSourceAfterDrops_zero]; exact places
  · rw [fields]

/-- A pull that refused the first entry of row `d.slot` in its answer. -/
theorem PublicSourcePullTotals.answered {mem : memory.Memory UM U P Rows Addr} {history : PublicSourceHistory}
    {u u' : UdpState} {ordinary : List RetainedUdpEvent} {log : PublicUdpLog} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {why : fictionet_interface_datagrams_with_ports.SendRefusal} {i : Usize}
    {occ : Option PublicSourceOccurrence} (free : u.send_error = none) (clear : history.refusal = none)
    (first : occ = publicSourceOccAt history.entries i 0)
    (left : log.sources.filter (·.pullLeaves) = (PublicSourcePullLeft.terminal ⟨i, occ, .answered why⟩).toList)
    (handed : log.sources.filterMap (·.handedUp) = [])
    (places : entries.map (·.place) = (publicSourceAfterDrops (coldWildcardOneGone i) history.entries).map (·.place))
    (looks : lookups = history.lookups.set i .none)
    (rows : UdpQueuesLeft mem u.rows u'.rows (coldWildcardOneGone i))
    (fields : u' = { u with
      rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }) :
    PublicSourcePullTotals mem history u [.Up (.Sent (.Refused why))] [⟨i, occ, .answered why⟩]
      (history.next ordinary log entries history.refusal lookups) u' := by
  have free' : u'.send_error = none := by rw [fields]; exact free
  have count := publicSourceLeftCount_one ⟨i, occ, .answered why⟩
  refine ⟨⟨_, _, rfl, rfl, ?_, ?_⟩, ?_, fun j k d at_ => ?_, ?_, ?_, fun d hd token eq => ?_, ?_, ?_⟩
  · rw [left]; rfl
  · rw [handed]
    change [] ++ history.refusal.toList = _
    rw [clear]; cases occ <;> rfl
  · unfold udpSlotReports; rw [free, free']; rfl
  · unfold publicSourceLeftAt at at_
    rw [List.filter_cons] at at_
    split at at_
    · rename_i here
      obtain rfl : i = j := by simpa using here
      cases k with
      | zero => obtain rfl := Option.some.inj at_; exact first
      | succ k => cases at_
    · cases at_
  · rw [count]; exact places
  · rw [count]
    change lookups = _
    rw [looks, publicSourceLookups_left_one]
  · rw [List.mem_singleton.mp hd] at eq; cases eq
  · rw [count]; exact rows
  · rw [fields]

end Totals

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSource_idle_pull_did (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {history : PublicSourceHistory} {set : Socks} {u' : UdpState}
    {now : U64} {p : layer.Pulled Ab} (initial : history.OnRows udp c₀ facts₀ n set)
    (free : set.udp.udp.send_error = none) (run : udpPull (udpMemOf udp) set.udp.udp now = ok (p, u')) :
    ∃ left after, PublicSourcePullDid (udpMemOf udp) c₀ facts₀ n now history set.udp.udp p left after u' := by
  have laws := udpRowsOkOfLawful storage.rows
  have whole := initial
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨clear, _⟩ := st.body.free free
  obtain ⟨s1, r, select⟩ := udp_select_run laws st.body.count now
  obtain ⟨fields, native⟩ := udp_idle_pull_queues storage st.body.config
    (fun i sock inside read => let ⟨es, met, pay, tx⟩ := (st.body.fifo i sock inside read).tx; ⟨es, met, pay, tx.view⟩)
    st.body.count free select run
  have free' : u'.send_error = none := by rw [fields]; exact free
  rw [clear] at st
  let c := cfgWithLive c₀ q.live
  have keeps : ∀ e : PublicSourceEntry, (e.rechecked c.s4 c.s6 c.addrs).occ = e.occ ∧
      (e.rechecked c.s4 c.s6 c.addrs).pos = e.pos := fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩
  have dropped : ∀ i, PublicSourceLookupsLogged (publicSourceDropped c history.entries i)
      (history.lookups.set i .none) history.log.lookups := fun i =>
    (logged.settled.left i).map _ (PublicSourceEntry.onRow_keeps keeps)
  have settled := publicSource_places_settled history.entries
  -- A pull that reported nothing and leaves the checks as they were.
  have stays : PublicSourceState (udpMemOf udp) c₀ facts₀ n u' history.ordinary history.log.model q tagged
      (history.entries.map (·.settled)) history.lookups none → p = .Nothing →
      (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } ∧
        PublicSourcePullTotals (udpMemOf udp) history set.udp.udp [p] []
          (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups) u' := by
    rintro next rfl
    refine ⟨by rw [clear]; exact PublicSourceHistory.extended_quiet rfl rfl (logged.settled.more []) next, ?_⟩
    rcases native with ⟨_, rows⟩ | ⟨_, _, _, no, _⟩
    · exact .silent free clear ⟨rfl, rfl⟩ settled rows fields
    · cases no
  cases r with
  | none =>
    rcases native with ⟨rfl, _⟩ | ⟨_, _, no, _⟩
    · obtain ⟨_, same_⟩ := Library.ok_pair_inj ((udp_pull_of_no_sender free select).symm.trans run)
      obtain ⟨at_, total⟩ := stays (same_ ▸ st.with_selection laws select.frame select.count select.rows) rfl
      exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
    · cases no
  | some i =>
  cases front : publicSourceAt history.entries i 0 with
  | false =>
    have idle := st.body.ordinary_idle front
    obtain ⟨rfl, next⟩ | ⟨earlier, packet, later, why, q', split, first, answer, next⟩ :=
      st.pull_ordinary storage sendFacts free front select run
    · obtain ⟨at_, total⟩ := stays next rfl
      exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
    · obtain ⟨no, _⟩ | ⟨_, reason, same_, rfl, rows⟩ := native
      · rcases answer with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at no <;> cases no
      obtain rfl := Option.some.inj same_
      have left := dropped i
      rw [ColdWildcardLookups.set_idle idle] at left
      obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries i)
      obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries i)
      have none_ : publicSourceOccAt history.entries i 0 = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [publicSourceOccAt_isSome, front]; simp)
      refine ⟨[⟨i, none, .answered reason⟩], _, .idle free select st.body.config
        (.ordinary front st.run (by rw [← st.body.queueMap, split]) first idle answer)
        (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
      · refine .answered free clear none_.symm ?_ ?_ (publicSource_places_dropped c i history.entries)
          (ColdWildcardLookups.set_idle idle).symm rows fields
        · rw [PublicUdpLog.sources_append, publicLayerLog_sources, List.nil_append, gone]; rfl
        · rw [PublicUdpLog.sources_append, publicLayerLog_sources, List.nil_append, handed]
      · rw [clear]
        refine (PublicSourceHistory.extended (set' := { set with udp := { set.udp with udp := u' } })
          (items := pulled (.Up (.Sent (.Refused reason)))) ?_ ?_ (left.more []) next :
            PublicSourceHistory.OnRows _ udp c₀ facts₀ n _)
        · rw [PublicUdpLog.model_append, model, List.append_nil]; exact (publicLayerLog_model _).1
        · rw [PublicUdpLog.lookups_append, looks, List.append_nil]; exact (publicLayerLog_model _).2
  | true =>
    obtain ⟨e, queued, rfl, head⟩ := publicSourceAt_iff.mp front
    have occAt : publicSourceOccAt history.entries e.slot 0 = some e.occ := by
      rw [← head]; exact publicSourceOccAt_of_mem st.body.ordered queued
    cases e with
    | named t =>
      obtain ⟨c', after, config, pull, at_⟩ :=
        publicSource_pull_named_on_rows storage whole free queued head select run
      cases pull with
      | ready host =>
        rcases native with ⟨_, rows⟩ | ⟨_, _, _, no, _⟩
        · exact ⟨[], _, .idle free select config (.named queued head (.ready host)) (fun _ no => nomatch no) free',
            .silent free clear ⟨rfl, rfl⟩ settled rows fields, at_⟩
        · cases no
      | found check host =>
        rcases native with ⟨_, rows⟩ | ⟨_, _, _, no, _⟩
        · exact ⟨[], _, .idle free select config (.named queued head (.found check host)) (fun _ no => nomatch no)
            free',
            .silent free clear (publicSourceRechecks_events ..)
              ((publicSource_places_rechecked c' _ _).trans settled) rows fields, at_⟩
        · cases no
      | refused m why reason =>
        rcases native with ⟨no, _⟩ | ⟨i, why', same_, eq, rows⟩
        · cases no
        · obtain rfl := Option.some.inj same_
          obtain ⟨gone, handed⟩ := publicSourceRechecks_events c' 1 (publicSourceBehind history.entries t.occ.slot)
          refine ⟨[⟨t.occ.slot, some (.named t.occ), .answered why⟩], _, .idle free select config
            (.named queued head (.refused m why reason))
            (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, at_⟩
          refine .answered free clear occAt.symm ?_ ?_ (publicSource_places_dropped c' _ history.entries) rfl rows
            fields
          · change PublicSourceEvent.named (.refuse t.occ why) ::
              (publicSourceRechecks c' 1 (publicSourceBehind history.entries t.occ.slot)).sources.filter _ = _
            rw [gone]; rfl
          · exact handed
    | bootstrap t =>
      obtain ⟨rfl, next⟩ | ⟨fits, rfl, size, next⟩ := st.pull_bootstrap storage free queued head select run
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
      · rcases native with ⟨no, _⟩ | ⟨i, why', same_, eq, rows⟩
        · cases no
        obtain rfl := Option.some.inj same_
        obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
        obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries t.occ.slot)
        refine ⟨[⟨t.occ.slot, some (.bootstrap t.occ), .answered (if fits then .SourceNotLocal else .DoesNotFit)⟩], _,
          .idle free select st.body.config (.bootstrap queued head size)
          (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
        · refine .answered free clear occAt.symm ?_ ?_ (publicSource_places_dropped c _ history.entries) rfl rows
            fields
          · change PublicSourceEvent.bootstrap (.refuse t.occ _) ::
              (publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)).sources.filter _ = _
            rw [gone]; rfl
          · exact handed
        · rw [clear]
          exact (PublicSourceHistory.extended_quiet (set' := { set with udp := { set.udp with udp := u' } })
            (log := .source (.bootstrap (.refuse t.occ (if fits then .SourceNotLocal else .DoesNotFit))) ::
              publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)) model looks
            ((dropped t.occ.slot).more []) next : PublicSourceHistory.OnRows _ udp c₀ facts₀ n _)
    | late occ pos =>
      obtain rfl : pos = 0 := head
      obtain ⟨rfl, next⟩ | ⟨rfl, unfit, next⟩ := st.pull_late storage free queued select run
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
      · rcases native with ⟨no, _⟩ | ⟨i, why', same_, eq, rows⟩
        · cases no
        obtain rfl := Option.some.inj same_
        obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries occ.slot)
        obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries occ.slot)
        refine ⟨[⟨occ.slot, some occ, .answered .DoesNotFit⟩], _, .idle free select st.body.config
          (.late queued unfit)
          (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
        · refine .answered free clear occAt.symm ?_ ?_ (publicSource_places_dropped c _ history.entries) rfl rows
            fields
          · cases occ <;>
              exact (congrArg (_ :: ·) gone)
          · cases occ <;> exact handed
        · rw [clear]
          refine (PublicSourceHistory.extended_quiet (set' := { set with udp := { set.udp with udp := u' } })
            (log := .source (occ.refuseEvent .DoesNotFit) ::
              publicSourceRechecks c 1 (publicSourceBehind history.entries occ.slot)) ?_ ?_
            ((dropped occ.slot).more []) next : PublicSourceHistory.OnRows _ udp c₀ facts₀ n _)
          · cases occ <;> exact model
          · cases occ <;> exact looks
    | wildcard t =>
      obtain ⟨rfl, next⟩ | ⟨rfl, unchecked, noSource, next⟩ | ⟨rfl, unfit, next⟩ :=
        st.pull_wildcard storage free queued head select run
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config (.waits queued head unchecked noSource)
          (fun _ no => nomatch no) free', total, at_⟩
      · rcases native with ⟨no, _⟩ | ⟨i, why', same_, eq, rows⟩
        · cases no
        obtain rfl := Option.some.inj same_
        obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
        obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries t.occ.slot)
        refine ⟨[⟨t.occ.slot, some (.wildcard t.occ), .answered .DoesNotFit⟩], _, .idle free select st.body.config
          (.wildcard queued head unfit)
          (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
        · refine .answered free clear occAt.symm ?_ ?_ (publicSource_places_dropped c _ history.entries) rfl rows
            fields
          · change PublicSourceEvent.refuseWildcard t.occ t.pos .DoesNotFit ::
              (publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)).sources.filter _ = _
            rw [gone, show t.pos = 0 from head]; rfl
          · exact handed
        · rw [clear]
          exact (PublicSourceHistory.extended_quiet (set' := { set with udp := { set.udp with udp := u' } })
            (log := .source (.refuseWildcard t.occ t.pos .DoesNotFit) ::
              publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)) model looks
            ((dropped t.occ.slot).more []) next : PublicSourceHistory.OnRows _ udp c₀ facts₀ n _)

end StackGlue.Poll
