import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllOwed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPullRow

/-! # The pull with no report owed, with its totals -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem pulledUnsent_remote {i i' : Usize} {why why' : fictionet_interface_datagrams_with_ports.SendRefusal}
    {to_ to' : addresses.Address} (eq : (.Up (.Unsent i why to_) : layer.Pulled Ab) = .Up (.Unsent i' why' to')) :
    to_ = to' := by cases eq; rfl

theorem publicSourceRechecks_events (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c back entries).sources.filter (·.pullLeaves) = [] ∧
      (publicSourceRechecks c back entries).sources.filterMap (·.handedUp) = [] := by
  constructor <;>
  · induction entries with
    | nil => rfl
    | cons e rest ih => rcases e with _ | _ | _ <;> exact ih

/-- A pull that took nothing leaves each entry, without a chosen source. -/
theorem publicSource_checked_settled {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists}
    (entries : List PublicSourceEntry) : PublicSourceAllChecked s4 s6 a entries (entries.map (·.settled)) :=
  (PublicSourceAllChecked.refl entries).map _ fun _ => .inr (.inl rfl)

/-- The entries of one row were checked. -/
theorem publicSource_checked_row {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists} (i : Usize)
    {entries entries' : List PublicSourceEntry} (checked : PublicSourceAllChecked s4 s6 a entries entries') :
    PublicSourceAllChecked s4 s6 a entries (entries'.map (.onRow i (·.rechecked s4 s6 a))) :=
  checked.map _ fun e => by
    unfold PublicSourceEntry.onRow
    split
    · exact .inr (.inr rfl)
    · exact .inl rfl

/-- The first entry of row `i` left, and the others of the row were checked. -/
theorem publicSource_checked_dropped (c : Cfg) (i : Usize) (entries : List PublicSourceEntry) :
    PublicSourceAllChecked c.s4 c.s6 c.addrs (publicSourceAfterDrops (coldWildcardOneGone i) entries)
      (publicSourceDropped c entries i) := by
  unfold publicSourceDropped
  rw [publicSourceLeft_eq]
  exact publicSource_checked_row i ((publicSource_checked_settled entries).afterDrops _)

section Totals

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- A pull that reported nothing. -/
theorem PublicSourcePullTotals.silent {mem : memory.Memory UM U P Rows Addr} {history : PublicSourceHistory}
    {u u' : UdpState} {log : PublicUdpLog} {entries : List PublicSourceEntry} {c : Cfg}
    (config : SimConfig mem c u.source4 u.source6 u.size4_max u.size6_max u.addresses)
    (free : u.send_error = none) (clear : history.refusal = none)
    (events : log.sources.filter (·.pullLeaves) = [] ∧ log.sources.filterMap (·.handedUp) = [])
    (checked : PublicSourceAllChecked c.s4 c.s6 c.addrs history.entries entries)
    (rows : UdpQueuesLeft mem u.rows u'.rows fun _ => 0)
    (fields : u' = { u with
      rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }) :
    PublicSourcePullTotals mem history u [.Nothing] []
      (history.next [] log entries history.refusal history.lookups) u' := by
  have free' : u'.send_error = none := by rw [fields]; exact free
  refine ⟨⟨_, _, rfl, rfl, events.1, ?_⟩, ?_, (fun _ _ _ no => nomatch no), (fun _ _ _ no => nomatch no),
    ⟨c.addrs, config.addresses, ?_⟩, rfl, (fun _ no => nomatch no), rows, ?_⟩
  · rw [events.2]
    change [] ++ history.refusal.toList = _
    rw [clear]; rfl
  · unfold udpSlotReports; rw [free, free']; rfl
  · rw [publicSourceLeftCount_nil, publicSourceAfterDrops_zero, config.source4, config.source6]; exact checked
  · rw [fields]

/-- A pull that refused the first entry of row `d.slot` in its answer. -/
theorem PublicSourcePullTotals.answered {mem : memory.Memory UM U P Rows Addr} {history : PublicSourceHistory}
    {u u' : UdpState} {ordinary : List RetainedUdpEvent} {log : PublicUdpLog} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {why : fictionet_interface_datagrams_with_ports.SendRefusal} {i : Usize}
    {occ : Option PublicSourceOccurrence} {to_ : addresses.Address} {c : Cfg}
    (config : SimConfig mem c u.source4 u.source6 u.size4_max u.size6_max u.addresses)
    (free : u.send_error = none) (clear : history.refusal = none)
    (first : occ = publicSourceOccAt history.entries i 0)
    (took : ∃ m, UdpRowEntry mem u.rows i 0 m ∧ to_ = m.remote)
    (left : log.sources.filter (·.pullLeaves) = (PublicSourcePullLeft.terminal ⟨i, occ, .answered why, to_⟩).toList)
    (handed : log.sources.filterMap (·.handedUp) = [])
    (checked : PublicSourceAllChecked c.s4 c.s6 c.addrs
      (publicSourceAfterDrops (coldWildcardOneGone i) history.entries) entries)
    (looks : lookups = history.lookups.set i .none)
    (rows : UdpQueuesLeft mem u.rows u'.rows (coldWildcardOneGone i))
    (fields : u' = { u with
      rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }) :
    PublicSourcePullTotals mem history u [.Up (.Unsent i why to_)] [⟨i, occ, .answered why, to_⟩]
      (history.next ordinary log entries history.refusal lookups) u' := by
  have free' : u'.send_error = none := by rw [fields]; exact free
  have count := publicSourceLeftCount_one ⟨i, occ, .answered why, to_⟩
  refine ⟨⟨_, _, rfl, rfl, ?_, ?_⟩, ?_, fun j k d at_ => ?_, fun j k d at_ => ?_,
    ⟨c.addrs, config.addresses, ?_⟩, ?_, fun d hd token eq => ?_, ?_, ?_⟩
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
  · unfold publicSourceLeftAt at at_
    rw [List.filter_cons] at at_
    split at at_
    · rename_i here
      obtain rfl : i = j := by simpa using here
      cases k with
      | zero => obtain rfl := Option.some.inj at_; exact took
      | succ k => cases at_
    · cases at_
  · rw [count, config.source4, config.source6]; exact checked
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
  -- A pull that reported nothing and leaves the checks as they were.
  have stays : PublicSourceState (udpMemOf udp) c₀ facts₀ n u' history.ordinary history.log.model q tagged
      (history.entries.map (·.settled)) history.lookups none → p = .Nothing →
      (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } ∧
        PublicSourcePullTotals (udpMemOf udp) history set.udp.udp [p] []
          (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups) u' := by
    rintro next rfl
    refine ⟨by rw [clear]; exact PublicSourceHistory.extended_quiet rfl rfl (logged.settled.more []) next, ?_⟩
    rcases native with ⟨_, rows⟩ | ⟨_, _, _, _, no, _⟩
    · exact .silent st.body.config free clear ⟨rfl, rfl⟩ (publicSource_checked_settled _) rows fields
    · cases no
  cases r with
  | none =>
    rcases native with ⟨rfl, _⟩ | ⟨_, _, _, no, _⟩
    · obtain ⟨_, same_⟩ := Library.ok_pair_inj ((udp_pull_of_no_sender free select).symm.trans run)
      obtain ⟨at_, total⟩ := stays (same_ ▸ st.with_selection laws select.frame select.count select.rows) rfl
      exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
    · cases no
  | some i =>
  cases front : publicSourceAt history.entries i 0 with
  | false =>
    have idle := st.body.ordinary_idle front
    obtain ⟨rfl, next⟩ | ⟨earlier, packet, later, why, _, q', split, first, to_, answer, next⟩ :=
      st.pull_ordinary storage sendFacts free front select run
    · obtain ⟨at_, total⟩ := stays next rfl
      exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
    · obtain ⟨no, _⟩ | ⟨_, reason, m, same_, rfl, took, rows⟩ := native
      · rcases answer with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at no <;> cases no
      obtain rfl := Option.some.inj same_
      have left := dropped i
      rw [ColdWildcardLookups.set_idle idle] at left
      obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries i)
      obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries i)
      have none_ : publicSourceOccAt history.entries i 0 = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [publicSourceOccAt_isSome, front]; simp)
      refine ⟨[⟨i, none, .answered reason, m.remote⟩], _, .idle free select st.body.config
        (.ordinary front st.run (by rw [← st.body.queueMap, split]) first idle to_ answer)
        (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
      · refine .answered st.body.config free clear none_.symm ⟨m, took, rfl⟩ ?_ ?_
          (publicSource_checked_dropped c i history.entries)
          (ColdWildcardLookups.set_idle idle).symm rows fields
        · rw [PublicUdpLog.sources_append, publicLayerLog_sources, List.nil_append, gone]; rfl
        · rw [PublicUdpLog.sources_append, publicLayerLog_sources, List.nil_append, handed]
      · rw [clear]
        refine (PublicSourceHistory.extended (set' := { set with udp := { set.udp with udp := u' } })
          (items := pulled (.Up (.Unsent i reason m.remote))) ?_ ?_ (left.more []) next :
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
        rcases native with ⟨_, rows⟩ | ⟨_, _, _, _, no, _⟩
        · exact ⟨[], _, .idle free select config (.named queued head (.ready host)) (fun _ no => nomatch no) free',
            .silent config free clear ⟨rfl, rfl⟩ (publicSource_checked_settled _) rows fields, at_⟩
        · cases no
      | found check host =>
        rcases native with ⟨_, rows⟩ | ⟨_, _, _, _, no, _⟩
        · exact ⟨[], _, .idle free select config (.named queued head (.found check host)) (fun _ no => nomatch no)
            free',
            .silent config free clear (publicSourceRechecks_events ..)
              (publicSource_checked_row _ (publicSource_checked_settled _)) rows fields, at_⟩
        · cases no
      | refused m why reason =>
        rcases native with ⟨no, _⟩ | ⟨i, why', m₀, same_, eq, took, rows⟩
        · cases no
        · obtain rfl := Option.some.inj same_
          have to_ := pulledUnsent_remote eq
          obtain ⟨gone, handed⟩ := publicSourceRechecks_events c' 1 (publicSourceBehind history.entries t.occ.slot)
          refine ⟨[⟨t.occ.slot, some (.named t.occ), .answered why, t.occ.remote⟩], _, .idle free select config
            (.named queued head (.refused m why reason))
            (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, at_⟩
          refine .answered config free clear occAt.symm ⟨m₀, took, to_⟩ ?_ ?_
            (publicSource_checked_dropped c' _ history.entries) rfl rows fields
          · change PublicSourceEvent.named (.refuse t.occ why) ::
              (publicSourceRechecks c' 1 (publicSourceBehind history.entries t.occ.slot)).sources.filter _ = _
            rw [gone]; rfl
          · exact handed
    | bootstrap t =>
      obtain ⟨rfl, next⟩ | ⟨fits, rfl, size, next⟩ := st.pull_bootstrap storage free queued head select run
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
      · rcases native with ⟨no, _⟩ | ⟨i, why', m₀, same_, eq, took, rows⟩
        · cases no
        obtain rfl := Option.some.inj same_
        have to_ := pulledUnsent_remote eq
        obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
        obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries t.occ.slot)
        refine ⟨[⟨t.occ.slot, some (.bootstrap t.occ), .answered (if fits then .SourceNotLocal else .DoesNotFit),
            .V4 t.occ.remote⟩], _, .idle free select st.body.config (.bootstrap queued head size)
          (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
        · refine .answered st.body.config free clear occAt.symm ⟨m₀, took, to_⟩ ?_ ?_
            (publicSource_checked_dropped c _ history.entries) rfl rows fields
          · change PublicSourceEvent.bootstrap (.refuse t.occ _) ::
              (publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)).sources.filter _ = _
            rw [gone]; rfl
          · exact handed
        · rw [clear]
          exact (PublicSourceHistory.extended_quiet (set' := { set with udp := { set.udp with udp := u' } })
            (log := .source (.bootstrap (.refuse t.occ (if fits then .SourceNotLocal else .DoesNotFit))) ::
              publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot)) model looks
            ((dropped t.occ.slot).more []) next : PublicSourceHistory.OnRows _ udp c₀ facts₀ n _)
    | wildcard t =>
      obtain ⟨rfl, next⟩ | ⟨rfl, unchecked, noSource, next⟩ | ⟨rfl, unfit, next⟩ :=
        st.pull_wildcard storage free queued head select run
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config .stays (fun _ no => nomatch no) free', total, at_⟩
      · obtain ⟨at_, total⟩ := stays next rfl
        exact ⟨[], _, .idle free select st.body.config (.waits queued head unchecked noSource)
          (fun _ no => nomatch no) free', total, at_⟩
      · rcases native with ⟨no, _⟩ | ⟨i, why', m₀, same_, eq, took, rows⟩
        · cases no
        obtain rfl := Option.some.inj same_
        have to_ := pulledUnsent_remote eq
        obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind history.entries t.occ.slot)
        obtain ⟨gone, handed⟩ := publicSourceRechecks_events c 1 (publicSourceBehind history.entries t.occ.slot)
        refine ⟨[⟨t.occ.slot, some (.wildcard t.occ), .answered .DoesNotFit, t.occ.remote⟩], _,
          .idle free select st.body.config (.wildcard queued head unfit)
          (fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨rfl, _, rfl⟩) free', ?_, ?_⟩
        · refine .answered st.body.config free clear occAt.symm ⟨m₀, took, to_⟩ ?_ ?_
            (publicSource_checked_dropped c _ history.entries) rfl rows fields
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
