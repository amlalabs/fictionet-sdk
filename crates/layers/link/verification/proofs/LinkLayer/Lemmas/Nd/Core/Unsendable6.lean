import LinkLayer.Lemmas.KeptPlaces
import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Effect.WhenElapsed
import LinkLayer.Inv.State.Awaits
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair

/-! # `discovery::Link::unsendable6` against the RFC: the step `nsEnds`

A lookup ends when its solicitation is due and no address can send it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `unsendable6` answers on every cache row. -/
theorem unsendable6_ok (s : lm.State) (now : U64) (place : Usize) {row : nd.Neighbour6}
    (read : s.nd.cache.val[place.val]? = some row) (own : s.nd.own_len.val ≤ 4)
    (start : s.owed_up_start.val < s.owed_up.val.length) : ∃ s', discovery.Link.unsendable6 lm.mem s now place = ok s' := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨_, index, found⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice place (by simpa [Slice.length, cache_slice_val] using inside))
  obtain rfl : row = _ := value.symm.trans (by simpa [cache_slice_val] using found.symm)
  obtain ⟨tests, test, -⟩ := has_tentative_spec s.nd own
  obtain ⟨wait, hwait, -⟩ := unsendable_wait_spec s.nd.retrans_ms
  obtain ⟨base, hbase, -⟩ := unsendable_base_spec row
  have ends : ∃ s', (do
      let (told, s₁) ← discovery.Link.no_source_place lm.mem s row
      if told then discovery.Link.forget6 lm.mem s₁ place else ok s₁) = ok s' := by
    by_cases looked : row.entry.reach = .Incomplete ∧ row.failed = false
    · by_cases room : s.owed_up_len.val < s.owed_up.val.length
      · obtain ⟨told, post⟩ := queue_up_spec s (.NoSource row.address) s.owed_up.to_slice.len start (by simp) (by simpa using room)
        rw [(no_source_place_effect lm.mem s row true told).mpr (.resolving looked.1 looked.2 (up_capacity_spec s) post.run)]
        obtain ⟨_, -, forget⟩ := forget6_spec told place (row := row) (by rw [post.frame]; exact read)
        exact ⟨_, by simpa using forget⟩
      · have full := (queue_up_effect lm.mem s (.NoSource row.address) s.owed_up.to_slice.len false s).mpr
          (.full (by simpa using room))
        rw [(no_source_place_effect lm.mem s row false s).mpr (.resolving looked.1 looked.2 (up_capacity_spec s) full)]
        exact ⟨s, by simp⟩
    · rw [(no_source_place_effect lm.mem s row true s).mpr (.idle looked)]
      obtain ⟨_, -, forget⟩ := forget6_spec s place read
      exact ⟨_, by simpa using forget⟩
  unfold discovery.Link.unsendable6 discovery.Link.ns_ready
  rw [mem_cache_ref, Std.bind_ok, index, Std.bind_ok, hwait, Std.bind_ok, test, Std.bind_ok]
  cases tests <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [when_elapsed_spec]
    cases row.want_ns <;> cases row.ns_spaced_from <;>
      simp only [Std.bind_ok, assigned_source_eq s.nd own] <;> split <;>
      first | exact ⟨_, rfl⟩ | exact ends
  · rw [hbase, Std.bind_ok, LinkLayerState.elapsed_spec, when_elapsed_spec]
    cases row.want_ns <;> cases row.ns_spaced_from <;>
      simp only [Std.bind_ok, assigned_source_eq s.nd own] <;> split <;>
      first | exact ⟨_, rfl⟩ | exact ends

/-- What `give_up_place` leaves of a row it lets go: IP is told if it was looked up. -/
structure LetGo (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (row : nd.Neighbour6)
    (told : lm.State) : Prop where
  frame : told = { s with owed_up := told.owed_up, owed_up_len := told.owed_up_len }
  longer : s.owed_up_len.val ≤ told.owed_up_len.val
  room : (readEntry row.entry).reach = .incomplete → !(c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length))
  inv : StateInv c told { q with nd := { q.nd with
    owedUp := q.nd.owedUp ++ if (readEntry row.entry).reach = .incomplete
      then [_root_.Link.Calls.Up.unreachable (ip6Of row.address).toList false] else [] } }

variable {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} {row : nd.Neighbour6}

theorem let_go {told : lm.State} (inv : StateInv c s q) (live : row.failed = false)
    (run : discovery.Link.no_source_place lm.mem s row = ok (true, told)) : LetGo c s q row told := by
  have reach : (readEntry row.entry).reach = .incomplete ↔ row.entry.reach = .Incomplete := by
    cases is : row.entry.reach <;> simp [readEntry, readReach, is]
  cases (no_source_place_effect lm.mem s row true told).mp run with
  | idle other =>
    have other : (readEntry row.entry).reach ≠ .incomplete := fun looked => other ⟨reach.mp looked, live⟩
    exact ⟨rfl, le_rfl, fun looked => absurd looked other, by rw [ite_eq_right other, List.append_nil]; exact inv⟩
  | resolving looked _ capacity queue =>
    obtain rfl := Library.ok_inj ((up_capacity_spec s).symm.trans capacity)
    have room : s.owed_up_len.val < s.owed_up.val.length := by
      cases (queue_up_effect lm.mem _ _ _ _ _).mp queue with | queued room => simpa using room
    obtain ⟨_, post⟩ := queue_up_spec s (.NoSource row.address) s.owed_up.to_slice.len inv.owed_up_start_lt
      (by simp) (by simpa using room)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj (queue.symm.trans post.run))
    have longer := post.len_eq
    refine ⟨post.frame, by omega, fun _ => ?_, ?_⟩
    · rw [inv.notice_places.most, inv.owed_up_eq]
      simpa [ringElems] using room
    · rw [ite_eq_left (reach.mpr looked)]
      exact LinkStateFrame.inv_frame inv [.owedUp, .owedUpLen] [.ndOwedUp]
        (by frame_same [post.frame]) (by frame_same)
        (by
          state_frame_rest
          case noticePlaces => exact inv.notice_places.same (queue_up_places queue) (by rw [post.frame])
          case owedUpStartLt =>
            rw [post.start_eq, (tablePlaces_eq.mp (queue_up_places queue)).2.2]
            exact inv.owed_up_start_lt
          case nbTold =>
            rw [post.frame]
            refine inv.nb_told.of_failures4 ?_
            rw [failures4_append, failures4_unreachable6, List.append_nil]
          case owedUpLenLe =>
            rw [(tablePlaces_eq.mp (queue_up_places queue)).2.2]
            omega
          case owedUpEq => rw [post.ring, List.map_append, ← inv.owed_up_eq]; rfl)

/-- What `unsendable6` does to the row at `place` and to the record. -/
structure Unsendable6Post (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (place : Usize)
    (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.unsendable6 lm.mem s s.now place = ok s'
  runs : Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) es q'
  silent : ∀ e ∈ es, QuietAt c s.now.val e
  frame : s' = { s with
    nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }
    owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  longer : s.owed_up_len.val ≤ s'.owed_up_len.val
  inv : StateInv c s' q'

theorem unsendable6_spec (inv : StateInv c s q) {place : Usize} (inside : place.val < s.nd.cache.val.length)
    (read : s.nd.cache.val[place.val]? = some row) (wanted : row.want_ns ≠ .Nothing → row.address ≠ 0#u128) :
    ∃ s' es q', Unsendable6Post c s q place s' es q' := by
  obtain ⟨s', run⟩ := unsendable6_ok s s.now place read inv.own_len_le inv.owed_up_start_lt
  obtain ⟨_, same, steps⟩ := unsendable6_run run
  obtain rfl := Option.some.inj (read.symm.trans same)
  cases steps with
  | stays | full => exact ⟨s, [], q, run, .nil rfl, by simp, rfl, le_rfl, inv⟩
  | @ends told _ unsendable giveUp forget =>
    have held := wanted unsendable.wants
    have member := List.mem_of_getElem? read
    have live := live_of_want inv member held unsendable.wants
    have gone := let_go inv live giveUp
    have sameNd : told.nd = s.nd := by rw [gone.frame]
    have sameNow : told.now = s.now := by rw [gone.frame]
    have readTold : told.nd.cache.val[place.val]? = some row := sameNd ▸ read
    obtain ⟨m, missed⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
    have missedTold : _root_.Link.Calls.missedAt c { q.nd with
        owedUp := q.nd.owedUp ++ if (readEntry row.entry).reach = .incomplete
          then [_root_.Link.Calls.Up.unreachable (ip6Of row.address).toList false] else [] } told.now.val m := sameNow ▸ missed
    obtain ⟨first⟩ := apply6_step12 gone.inv row.address none nd.NO_ACTIONS .No m missedTold held
      (by simp [no_actions_eq]) (by simp [no_actions_eq])
    obtain ⟨_, forgets, left⟩ := apply6_without_entry gone.inv row.address nd.NO_ACTIONS .No m missedTold held
      (by simp [no_actions_eq]) first false
    rw [apply6_forgets told told.now (place_of_row told.nd gone.inv.cache_nodup (by rw [sameNd]; exact inside)
      readTold held) readTold live
      (by simp [no_actions_eq]) (by simp [no_actions_eq]), forget] at forgets
    obtain rfl := Library.ok_inj forgets
    obtain ⟨_, -, forgotten⟩ := forget6_spec told place readTold
    obtain rfl := Library.ok_inj (forget.symm.trans forgotten)
    obtain ⟨act, asks⟩ : ∃ act, readSolicit row.want_ns = some act := by
      cases is : row.want_ns <;> simp [readSolicit]
      exact unsendable.wants is
    obtain ⟨tests, test, tested⟩ := has_tentative_spec s.nd inv.own_len_le
    have spaced := unsendable.spaced
    unfold discovery.Link.ns_ready at spaced
    rw [when_elapsed_spec] at spaced
    have huntested : (¬ ∃ a, q.nd.tentative a = true) ∨
        q.nd.unsendableBase (ip6Of row.address) + _root_.Link.Nd.Host.maxMulticastSolicit * q.nd.vars.retransTimer ≤
          s.now.val := by
      rcases unsendable.due with hno | ⟨hyes, hle⟩
      · obtain rfl := Library.ok_inj (hno.symm.trans test)
        exact .inl fun tentative => absurd (tested.mpr (inv.tests_iff.mpr tentative)) (by simp)
      · right
        have hcf := inv.cache_fields row member held
        have hcu := inv.cache_unsendable row member held live
        have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
        have hwait_eq : unsendableWaitVal s.nd.retrans_ms.val = 3 * s.nd.retrans_ms.val := by
          have hrb := inv.retrans_bounds.2
          have hu32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
          have hu64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
          unfold unsendableWaitVal; omega
        have hbase_eq : unsendableBaseVal row = q.nd.unsendableBase (ip6Of row.address) := by
          unfold unsendableBaseVal _root_.Link.Calls.NdState.unsendableBase
          rw [← hcf.sent_eq live]
          by_cases hpos : 0 < row.sent.val
          · obtain ⟨t0, hsp, hlast⟩ := hcu.sent_pos_spaced hpos
            simp [hpos, hsp, hlast]
          · have h0 : row.sent.val = 0 := by omega
            simp [hpos, hcu.unsent_entered h0 unsendable.wants]
        have h3 : _root_.Link.Nd.Host.maxMulticastSolicit = 3 := rfl
        rw [h3, hret_eq, ← hbase_eq, ← hwait_eq]; exact hle
    refine ⟨_, [.nsEnds s.now.val (ip6Of row.address)], _, run, runs_single_step ?_,
      by simpa using ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, trivial⟩, by rw [gone.frame], gone.longer, left.inv⟩
    refine LinkStep.nsEnds_iff.mpr ⟨m, readEntry row.entry, {
      clock_le := inv.clock_eq.le
      ipv6_on := inv.ipv6_enabled
      owed := ⟨act, inv.owedNs_perm.mem_iff.mpr (List.mem_filterMap.mpr ⟨row, member, by simp [held, asks]⟩)⟩
      unassigned := inv.sourceIn_eq_zero_iff.mp
        (Library.ok_inj ((assigned_source_eq s.nd inv.own_len_le).symm.trans unsendable.source))
      untested := huntested
      due := fun last went => ?_
      missed := missed
      found := by rw [cache_of_mem inv member held, live]; rfl
      room := gone.room
      next := ?_ }⟩
    · rw [show q.nd.vars.retransTimer = s.nd.retrans_ms.val by rw [inv.vars_eq]]
      rcases inv.nsTimes_bound _ last (List.mem_of_mem_getLast? went) with
        ⟨other, there, used, address, l, from_, le⟩ | ⟨absent, -⟩
      · obtain ⟨i, insideI, rfl⟩ := List.getElem_of_mem there
        have inI : i < s.nd.cache.val.length := by simpa using insideI
        obtain rfl : i = place.val := by
          by_contra differ
          exact inv.cache_nodup i _ inI inside differ _ _ (List.getElem?_eq_getElem insideI) read used held
            (ip6Of_inj address)
        obtain rfl := Option.some.inj ((List.getElem?_eq_getElem insideI).symm.trans read)
        rw [from_] at spaced
        have := of_decide_eq_true (Library.ok_inj spaced)
        omega
      · exact absurd rfl (absent row member held)
    · rw [state_at_self q s.now.val inv.clock_eq]
      simp [apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, readActions, no_actions_eq,
        readConfirmed, sameNow]

end LinkLayerNdCore
