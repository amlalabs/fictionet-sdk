import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.Discovery.TimersLoop1
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Core.TimerRow
import LinkLayer.Lemmas.Nd.Core.Unsendable6

/-! # What the timers leave in the Neighbor Cache

Nothing that a second pass at the same time would change, and a lookup or probe under way where there was one,
unless its end was told to IP. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkEffect

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `unsendable6` ends the lookup of `row`: its solicitation is due with no address to send it from, and IP has
room for the notice where there is one. -/
def Ends (s : lm.State) (row : nd.Neighbour6) : Prop :=
  Unsendable s s.now row ∧ (row.entry.reach = .Incomplete → row.failed = false → s.owed_up_len.val < s.owed_up.val.length)

theorem Ends.of_later {s s' : lm.State} {row : nd.Neighbour6} (ends : Ends s' row) (now : s'.now = s.now)
    (own : s'.nd.own = s.nd.own) (len : s'.nd.own_len = s.nd.own_len) (retrans : s'.nd.retrans_ms = s.nd.retrans_ms)
    (longer : s.owed_up_len.val ≤ s'.owed_up_len.val)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) : Ends s row := by
  exact ⟨now ▸ ends.1.of_same own.symm len.symm retrans.symm,
    fun looked live => longer.trans_lt ((ends.2 looked live).trans_eq ups)⟩

/-- What `unsendable6` does to the row at `place`. -/
inductive Unsendable6Pure (s : lm.State) (place : Usize) (row : nd.Neighbour6) : lm.State → Prop
  | stays (goes_on : ¬ Ends s row) : Unsendable6Pure s place row s
  | ends {s' : lm.State} (ends : Ends s row) (cache : s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6)
      (kept : LinkRecord.Keeps [.ndCache, .ndNsUnheld, .owedUp, .owedUpLen] s s')
      (told : row.entry.reach = .Incomplete → row.failed = false → s.owed_up_len.val < s'.owed_up_len.val)
      (longer : s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.owed_up_len.val ≤ s'.owed_up.val.length) : Unsendable6Pure s place row s'

theorem unsendable6_pure {s : lm.State} (pure : CachePure s) {place : Usize} {row : nd.Neighbour6}
    (read : s.nd.cache.val[place.val]? = some row) :
    ∃ s', discovery.Link.unsendable6 lm.mem s s.now place = ok s' ∧ Unsendable6Pure s place row s' := by
  obtain ⟨s', run⟩ := unsendable6_ok s s.now place read pure.own_len_le pure.owed_up_start_lt
  refine ⟨s', run, ?_⟩
  have places := (tablePlaces_eq.mp (LinkLayerArp.unsendable6_step_kept run).places).2.2
  obtain ⟨_, same, steps⟩ := unsendable6_run run
  obtain rfl := Option.some.inj (read.symm.trans same)
  cases steps with
  | stays sendable => exact .stays fun ends => sendable ends.1
  | full _ refused =>
    cases (no_source_place_effect lm.mem s row false s).mp refused with
    | resolving looked live capacity queue =>
      obtain rfl := Library.ok_inj ((up_capacity_spec s).symm.trans capacity)
      cases (queue_up_effect lm.mem _ _ _ _ _).mp queue with
      | full room => exact .stays fun ends => absurd (ends.2 looked live) (Nat.not_lt.mpr (by simpa using room))
  | @ends told _ unsendable giveUp forget =>
    obtain ⟨_, _, emptied, forgot⟩ := forget6_fields forget
    have ups := congrArg UScalar.val forgot.owed_up_len
    cases (no_source_place_effect lm.mem s row true told).mp giveUp with
    | idle other =>
      exact .ends ⟨unsendable, fun looked live => absurd ⟨looked, live⟩ other⟩ emptied forgot.mono
        (fun looked live => absurd ⟨looked, live⟩ other) ⟨by rw [ups], by rw [ups, places]; exact pure.owed_up_len_le⟩
    | resolving _ _ capacity queue =>
      obtain rfl := Library.ok_inj ((up_capacity_spec s).symm.trans capacity)
      have queued := queue_up_keeps_parts lm.mem queue
      cases (queue_up_effect lm.mem _ _ _ _ _).mp queue with
      | queued room _ _ _ _ count =>
        have room : s.owed_up_len.val < s.owed_up.val.length := by simpa using room
        dsimp only at ups
        exact .ends ⟨unsendable, fun _ _ => room⟩ (by rw [emptied, queued.nd]) (queued.trans forgot).mono
          (fun _ _ => by omega) ⟨by omega, by omega⟩

/-- A row the timers have passed: its own timer runs out later, a failure is remembered for longer, and its
lookup goes on. -/
structure Passed (s : lm.State) (row : nd.Neighbour6) : Prop where
  quiet : row.failed = false → row.want_ns = .Nothing → LiveRowQuiet s row
  failed : row.failed = true → s.now.val + 1 < U64.max → s.now.val < row.deadline.val
  failed_end : row.failed = true → U64.max ≤ s.now.val + 1 → U64.max - 1 ≤ row.deadline.val
  goes_on : ¬ Ends s row

/-- A row the timers leave as it is. -/
structure Calm (s : lm.State) (row : nd.Neighbour6) : Prop where
  quiet : row.failed = false → row.want_ns = .Nothing → LiveRowQuiet s row
  failed : row.failed = true → s.now.val < row.deadline.val
  goes_on : ¬ Ends s row

/-- The timers went over the places from `a` to `b` of the Neighbor Cache. -/
structure CachePass (s s' : lm.State) (a b : Nat) : Prop where
  cache_pure : CachePure s'
  places : tablePlaces s' = tablePlaces s
  now_eq : s'.now = s.now
  own_eq : s'.nd.own = s.nd.own
  own_len_eq : s'.nd.own_len = s.nd.own_len
  retrans_ms_eq : s'.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : s'.nd.reachable_ms = s.nd.reachable_ms
  notices_eq : s'.upward_notices = s.upward_notices
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  others : ∀ j, ¬ (a ≤ j ∧ j < b) → s'.nd.cache.val[j]? = s.nd.cache.val[j]?
  passed : ∀ j row, a ≤ j → j < b → s'.nd.cache.val[j]? = some row → row.address ≠ 0#u128 → Passed s' row
  noop : (∀ j row, a ≤ j → j < b → s.nd.cache.val[j]? = some row → row.address ≠ 0#u128 → Calm s row) → s' = s
  active : s'.owed_up_len.val < s'.owed_up.val.length → s'.owed_up_len.val = s.owed_up_len.val →
    ∀ j row, a ≤ j → j < b → s.nd.cache.val[j]? = some row → IsLiveActive s row →
      ∃ row', s'.nd.cache.val[j]? = some row' ∧ IsLiveActive s' row'
  inactive : ∀ j row, a ≤ j → j < b → s.nd.cache.val[j]? = some row →
    row.failed = false → (row.entry.reach = .Stale ∨ row.entry.reach = .Reachable) →
    ∃ row', s'.nd.cache.val[j]? = some row' ∧ row'.address = row.address ∧
      row'.failed = false ∧ (row'.entry.reach = .Stale ∨ row'.entry.reach = .Reachable)
  row_after : ∀ j row', a ≤ j → j < b → s'.nd.cache.val[j]? = some row' → row'.address ≠ 0#u128 →
    ∃ row, s.nd.cache.val[j]? = some row ∧ row'.address = row.address ∧
      ¬ (row.failed = true ∧ row.deadline.val ≤ s.now.val)
  failed_no_notice : s'.owed_up_len.val = 0 →
    ∀ j row', a ≤ j → j < b → s'.nd.cache.val[j]? = some row' →
      row'.address ≠ 0#u128 → row'.failed = true → s'.now.val < row'.deadline.val

variable {s s₁ s₂ : lm.State} {row : nd.Neighbour6} {a b d : Nat}

theorem Passed.of_same (passed : Passed s row) (now : s₁.now = s.now) (own : s₁.nd.own = s.nd.own)
    (len : s₁.nd.own_len = s.nd.own_len) (retrans : s₁.nd.retrans_ms = s.nd.retrans_ms)
    (reachable : s₁.nd.reachable_ms = s.nd.reachable_ms) (longer : s.owed_up_len.val ≤ s₁.owed_up_len.val)
    (ups : s₁.owed_up.val.length = s.owed_up.val.length := by rfl) :
    Passed s₁ row where
  quiet live waits := liveRowQuiet_mono (passed.quiet live waits) now retrans reachable longer ups
  failed := by rw [now]; exact passed.failed
  failed_end := by rw [now]; exact passed.failed_end
  goes_on ends := passed.goes_on (ends.of_later now own len retrans longer ups)

theorem CachePass.refl (pure : CachePure s) (none : b ≤ a) : CachePass s s a b where
  cache_pure := pure
  places := rfl
  now_eq := rfl
  own_eq := rfl
  own_len_eq := rfl
  retrans_ms_eq := rfl
  reachable_ms_eq := rfl
  notices_eq := rfl
  owed_up_len_le := le_rfl
  others _ _ := rfl
  passed _ _ from_ below := by omega
  noop _ := rfl
  active _ _ _ _ from_ below := by omega
  inactive _ _ from_ below := by omega
  row_after _ _ from_ below := by omega
  failed_no_notice _ _ _ from_ below := by omega

theorem CachePass.trans (first : CachePass s s₁ a b) (second : CachePass s₁ s₂ b d) (ab : a ≤ b) (bd : b ≤ d) :
    CachePass s s₂ a d where
  cache_pure := second.cache_pure
  places := second.places.trans first.places
  now_eq := second.now_eq.trans first.now_eq
  own_eq := second.own_eq.trans first.own_eq
  own_len_eq := second.own_len_eq.trans first.own_len_eq
  retrans_ms_eq := second.retrans_ms_eq.trans first.retrans_ms_eq
  reachable_ms_eq := second.reachable_ms_eq.trans first.reachable_ms_eq
  notices_eq := second.notices_eq.trans first.notices_eq
  owed_up_len_le := first.owed_up_len_le.trans second.owed_up_len_le
  others j outside := (second.others j (by omega)).trans (first.others j (by omega))
  passed j row from_ below read held := by
    by_cases before : j < b
    · rw [second.others j (by omega)] at read
      exact (first.passed j row from_ before read held).of_same second.now_eq second.own_eq second.own_len_eq
        second.retrans_ms_eq second.reachable_ms_eq second.owed_up_len_le (tablePlaces_eq.mp second.places).2.2
    · exact second.passed j row (by omega) below read held
  noop calm := by
    obtain rfl := first.noop fun j row from_ below => calm j row from_ (by omega)
    exact second.noop fun j row from_ below => calm j row (by omega) below
  active room same j row from_ below read live := by
    have := (tablePlaces_eq.mp second.places).2.2
    have := first.owed_up_len_le
    have := second.owed_up_len_le
    by_cases before : j < b
    · obtain ⟨row', read', live'⟩ := first.active (by omega) (by omega) j row from_ before read live
      refine ⟨row', (second.others j (by omega)).trans read', live'.of_same second.now_eq second.own_eq
        second.own_len_eq second.retrans_ms_eq⟩
    · exact second.active room (by omega) j row (by omega) below ((first.others j (by omega)).trans read)
        (live.of_same first.now_eq first.own_eq first.own_len_eq first.retrans_ms_eq)
  inactive j row from_ below read alive reach := by
    by_cases before : j < b
    · obtain ⟨row', read', addr, alive', reach'⟩ := first.inactive j row from_ before read alive reach
      exact ⟨row', (second.others j (by omega)).trans read', addr, alive', reach'⟩
    · exact second.inactive j row (by omega) below ((first.others j (by omega)).trans read) alive reach
  row_after j row' from_ below read held := by
    by_cases before : j < b
    · rw [second.others j (by omega)] at read
      exact first.row_after j row' from_ before read held
    · obtain ⟨row, read1, addr, notDue⟩ := second.row_after j row' (by omega) below read held
      rw [first.others j (by omega)] at read1
      exact ⟨row, read1, addr, first.now_eq ▸ notDue⟩
  failed_no_notice zero j row' from_ below read held failed := by
    have := first.owed_up_len_le
    have := second.owed_up_len_le
    by_cases before : j < b
    · rw [second.others j (by omega)] at read
      rw [second.now_eq]
      exact first.failed_no_notice (by omega) j row' from_ before read held failed
    · exact second.failed_no_notice zero j row' (by omega) below read held failed

private structure Unsendable6Pass (s s' : lm.State) (a b : Nat) : Prop where
  cache_pure : CachePure s'
  places : tablePlaces s' = tablePlaces s
  now_eq : s'.now = s.now
  own_eq : s'.nd.own = s.nd.own
  own_len_eq : s'.nd.own_len = s.nd.own_len
  retrans_ms_eq : s'.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : s'.nd.reachable_ms = s.nd.reachable_ms
  notices_eq : s'.upward_notices = s.upward_notices
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  others : ∀ j, ¬ (a ≤ j ∧ j < b) → s'.nd.cache.val[j]? = s.nd.cache.val[j]?
  passed : ∀ j row, a ≤ j → j < b → s'.nd.cache.val[j]? = some row → row.address ≠ 0#u128 → Passed s' row
  noop : (∀ j row, a ≤ j → j < b → s.nd.cache.val[j]? = some row → row.address ≠ 0#u128 → Calm s row) → s' = s
  active : s'.owed_up_len.val < s'.owed_up.val.length → s'.owed_up_len.val = s.owed_up_len.val →
    ∀ j row, a ≤ j → j < b → s.nd.cache.val[j]? = some row → IsLiveActive s row →
      ∃ row', s'.nd.cache.val[j]? = some row' ∧ IsLiveActive s' row'
  inactive : ∀ j row, a ≤ j → j < b → s.nd.cache.val[j]? = some row →
    row.failed = false → (row.entry.reach = .Stale ∨ row.entry.reach = .Reachable) →
    ∃ row', s'.nd.cache.val[j]? = some row' ∧ row'.address = row.address ∧
      row'.failed = false ∧ (row'.entry.reach = .Stale ∨ row'.entry.reach = .Reachable)
  same_addr : ∀ j row', a ≤ j → j < b → s'.nd.cache.val[j]? = some row' → row'.address ≠ 0#u128 →
    ∃ row, s.nd.cache.val[j]? = some row ∧ row'.address = row.address
  failed_no_notice : s'.owed_up_len.val = 0 →
    ∀ j row', a ≤ j → j < b → s'.nd.cache.val[j]? = some row' →
      row'.address ≠ 0#u128 → row'.failed = true → s'.now.val < row'.deadline.val

/-- `unsendable6` after the row's own timer. -/
private theorem unsendable6_pass {place : Usize} (pure : CachePure s)
    (read : s.nd.cache.val[place.val]? = some row) (wanted : row.want_ns ≠ .Nothing → row.address ≠ 0#u128)
    (quiet : row.address ≠ 0#u128 → row.failed = false → row.want_ns = .Nothing → LiveRowQuiet s row)
    (failed : row.address ≠ 0#u128 → row.failed = true → s.now.val + 1 < U64.max → s.now.val < row.deadline.val)
    (failedEnd : row.address ≠ 0#u128 → row.failed = true → U64.max ≤ s.now.val + 1 → U64.max - 1 ≤ row.deadline.val)
    (failedNoNotice : s.owed_up_len.val = 0 → row.address ≠ 0#u128 → row.failed = true → s.now.val < row.deadline.val) :
    ∃ s', discovery.Link.unsendable6 lm.mem s s.now place = ok s' ∧ Unsendable6Pass s s' place.val (place.val + 1) := by
  have at_place {j : Nat} (from_ : place.val ≤ j) (below : j < place.val + 1) : j = place.val := by omega
  obtain ⟨s', run, steps⟩ := unsendable6_pure pure read
  refine ⟨s', run, ?_⟩
  have places := (LinkLayerArp.unsendable6_step_kept run).places
  cases steps with
  | stays goes_on =>
    refine {
      cache_pure := pure, places, now_eq := rfl, own_eq := rfl, own_len_eq := rfl, retrans_ms_eq := rfl,
      reachable_ms_eq := rfl, notices_eq := rfl, owed_up_len_le := le_rfl,
      others := fun _ _ => rfl, noop := fun _ => rfl, passed := ?_, active := ?_,
      inactive := ?_, same_addr := ?_, failed_no_notice := ?_ }
    · intro j other from_ below there held
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (read.symm.trans there)
      exact ⟨quiet held, failed held, failedEnd held, goes_on⟩
    · exact fun _ _ _ _ _ _ there live => ⟨_, there, live⟩
    · exact fun _ _ _ _ there alive reach => ⟨_, there, rfl, alive, reach⟩
    · exact fun _ _ _ _ there _ => ⟨_, there, rfl⟩
    · intro zero j other from_ below there held isFailed
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (read.symm.trans there)
      exact failedNoNotice zero held isFailed
  | ends ends cache kept told longer =>
    have empty : s'.nd.cache.val[place.val]? = some nd.NO_NEIGHBOUR6 := by
      rw [cache, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
    refine {
      cache_pure := pure.empty kept cache (tablePlaces_eq.mp places).2.2 longer.2
      places
      now_eq := kept.now
      own_eq := kept.nd_own
      own_len_eq := kept.nd_own_len
      retrans_ms_eq := kept.nd_retrans_ms
      reachable_ms_eq := kept.nd_reachable_ms
      notices_eq := kept.upward_notices
      owed_up_len_le := longer.1
      others := fun j outside => by rw [cache, List.getElem?_set_ne (by omega)]
      passed := ?_, noop := ?_, active := ?_, inactive := ?_, same_addr := ?_, failed_no_notice := ?_ }
    · intro j other from_ below there held
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (empty.symm.trans there)
      simp [no_neighbour6_eq] at held
    · exact fun calm => absurd ends (calm place.val row le_rfl (by omega) read (wanted ends.1.wants)).goes_on
    · intro _ same j other from_ below there live
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (read.symm.trans there)
      obtain ⟨alive, looks⟩ := pure.want_ns_live row (List.mem_of_getElem? read) live.1 ends.1.wants
      rcases looks with looked | probed
      · exact absurd (told looked alive) (by omega)
      · obtain ⟨_, ⟨failed, _⟩ | ⟨_, looked | ⟨delayed, _⟩ | ⟨_, sendable, _⟩⟩⟩ := live
        · simp [alive] at failed
        · simp [probed] at looked
        · simp [probed] at delayed
        · exact absurd ends.1 sendable
    · intro j other from_ below there _ reach
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (read.symm.trans there)
      obtain ⟨_, looks⟩ := pure.want_ns_live row (List.mem_of_getElem? read) (wanted ends.1.wants) ends.1.wants
      rcases looks with h | h <;> rcases reach with h' | h' <;> rw [h'] at h <;> cases h
    · intro j other from_ below there held
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (empty.symm.trans there)
      simp [no_neighbour6_eq] at held
    · intro _ j other from_ below there held _
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (empty.symm.trans there)
      simp [no_neighbour6_eq] at held

private theorem neighbour_timer_no_failed_when_empty {place : Usize} (inside : place.val < s.nd.cache.val.length)
    (pure : CachePure s) (read : s.nd.cache.val[place.val]? = some row) (held : row.address ≠ 0#u128)
    (waits : row.want_ns = .Nothing) {s₁ : lm.State} (timed : NeighbourTimerQuiescentPurePost s place row s₁)
    (zero : s₁.owed_up_len.val = 0) {new : nd.Neighbour6} (there : s₁.nd.cache.val[place.val]? = some new)
    (kept : new.address ≠ 0#u128) (isFailed : new.failed = true) : False := by
  have grows := timed.owed_up_len_ge
  have := pure.owed_up_start_lt
  cases hfl : row.failed with
  | true =>
    obtain rfl := Option.some.inj ((timed.failed_clear hfl).1.symm.trans there)
    simp [no_neighbour6_eq] at kept
  | false =>
    cases hrc : row.entry.reach with
    | Stale | Reachable =>
      obtain ⟨nb', post⟩ := neighbour_timer_inactive_slot s pure place inside row read held hfl waits
        (by simp [hrc]) s₁ timed.run
      obtain rfl := Option.some.inj (post.slot.symm.trans there)
      rw [post.failed_eq] at isFailed; cases isFailed
    | Incomplete | Delay =>
      obtain ⟨nb', hnb', _, hnf', _, _⟩ := timed.active hfl (by simp [hrc]) (by omega) (by omega)
      obtain rfl := Option.some.inj (hnb'.symm.trans there)
      rw [hnf'] at isFailed; cases isFailed
    | Probe =>
      by_cases hact : row.sent.val < 3 ∨ s.now.val < row.since.val + s.nd.retrans_ms.val
      · obtain ⟨nb', hnb', _, hnf', _, _⟩ := timed.active hfl (.inr (.inr ⟨hrc, hact⟩)) (by omega) (by omega)
        obtain rfl := Option.some.inj (hnb'.symm.trans there)
        rw [hnf'] at isFailed; cases isFailed
      · have hrun := timed.run
        unfold discovery.Link.neighbour_timer at hrun
        have hel : row.since.val + s.nd.retrans_ms.val ≤ s.now.val := by omega
        have hlt3 : ¬ row.sent < nd.MAX_UNICAST_SOLICIT := by
          intro h
          have : row.sent.val < 3 := by simpa [LinkEffect.max_unicast_solicit_eq] using h
          exact hact (Or.inl this)
        have hnud : nd.nud_step (some row.entry) (nd.Event.RetransTimeout row.sent) = ok (none, nd.NO_ACTIONS) :=
          LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc hlt3)
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok,
          decide_eq_true hel, hnud, uncurry_apply_pair] at hrun
        cases (apply6_effect lm.mem _ _ _ _ _ _ _).mp hrun with
        | unreachable _ queued _ => simp [no_actions_eq] at queued
        | kept settle rest =>
          obtain ⟨rfl, hpl, _, _⟩ := apply6_held_settle pure.cache_nodup read held (by simp [no_actions_eq]) settle
          cases rest with
          | absent =>
            obtain rfl := Option.some.inj (read.symm.trans there)
            rw [hfl] at isFailed; cases isFailed
          | forget _ forgotten =>
            obtain ⟨_, _, emptied, _⟩ := forget6_fields forgotten
            have empty : s₁.nd.cache.val[place.val]? = some nd.NO_NEIGHBOUR6 := by
              rw [emptied, hpl, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
            obtain rfl := Option.some.inj (empty.symm.trans there)
            simp [no_neighbour6_eq] at kept

/-- One row of the timers. -/
theorem row_timers_pass {place : Usize} (inside : place.val < s.nd.cache.val.length) (pure : CachePure s)
    (read : s.nd.cache.val[place.val]? = some row) :
    ∃ s', rowTimers s s.now place row = ok s' ∧ CachePass s s' place.val (place.val + 1) := by
  have at_place {j : Nat} (from_ : place.val ≤ j) (below : j < place.val + 1) : j = place.val := by omega
  have member := List.mem_of_getElem? read
  by_cases held : row.address = 0#u128
  · refine ⟨s, ite_eq_left held, { CachePass.refl (b := place.val) pure le_rfl with
      others := fun _ _ => rfl, noop := fun _ => rfl, passed := ?_, active := ?_,
      inactive := ?_, row_after := ?_, failed_no_notice := ?_ }⟩
    · intro j other from_ below there live
      obtain rfl := at_place from_ below
      exact absurd held (Option.some.inj (read.symm.trans there) ▸ live)
    · intro _ _ j other from_ below there live
      obtain rfl := at_place from_ below
      exact absurd held (Option.some.inj (read.symm.trans there) ▸ live.1)
    · exact fun _ _ _ _ there alive reach => ⟨_, there, rfl, alive, reach⟩
    · intro j other from_ below there live
      obtain rfl := at_place from_ below
      exact absurd held (Option.some.inj (read.symm.trans there) ▸ live)
    · intro _ j other from_ below there live _
      obtain rfl := at_place from_ below
      exact absurd held (Option.some.inj (read.symm.trans there) ▸ live)
  by_cases out : row.want_ns = .Nothing ∧ row.deadline.val ≤ s.now.val
  · obtain ⟨s₁, timed⟩ := neighbour_timer_quiescent_pure s pure place inside row read held out.1
    have places := (LinkLayerArp.neighbour_timer_step_kept timed.run).places
    obtain ⟨new, there, named⟩ := neighbour_timer_row pure.cache_nodup read held timed.run
    obtain ⟨s₂, run, pass⟩ := unsendable6_pass timed.cache_pure there
      (by rcases named with same | rfl
          · exact fun _ => same ▸ held
          · simp [no_neighbour6_eq])
      (timed.quiet_row new there) (by rw [timed.now_eq]; exact timed.failed_row new there)
      (by rw [timed.now_eq]; exact timed.failed_row_end new there)
      (fun zero newHeld newFl => (neighbour_timer_no_failed_when_empty inside pure read held out.1 timed zero there newHeld newFl).elim)
    refine ⟨s₂, by rw [rowTimers, ite_eq_right held, ite_eq_left out, timed.run, Std.bind_ok, ← timed.now_eq]; exact run, {
      cache_pure := pass.cache_pure
      places := pass.places.trans places
      now_eq := pass.now_eq.trans timed.now_eq
      own_eq := pass.own_eq.trans timed.own_eq
      own_len_eq := pass.own_len_eq.trans timed.own_len_eq
      retrans_ms_eq := pass.retrans_ms_eq.trans timed.retrans_ms_eq
      reachable_ms_eq := pass.reachable_ms_eq.trans timed.reachable_ms_eq
      notices_eq := pass.notices_eq.trans timed.notices_eq
      owed_up_len_le := timed.owed_up_len_ge.trans pass.owed_up_len_le
      others := fun j outside => ?_
      passed := pass.passed
      noop := fun calm => ?_
      active := ?_
      inactive := ?_
      row_after := ?_
      failed_no_notice := pass.failed_no_notice }⟩
    · refine (pass.others j outside).trans ?_
      by_cases beyond : j < s.nd.cache.val.length
      · exact timed.others_kept j (by rw [(tablePlaces_eq.mp places).2.1]; exact beyond) (by omega)
      · rw [List.getElem?_eq_none (by rw [(tablePlaces_eq.mp places).2.1]; omega), List.getElem?_eq_none (by omega)]
    · have here := calm place.val row le_rfl (by omega) read held
      obtain rfl : s₁ = s := by
        cases failed : row.failed
        · exact timed.noop failed (here.quiet failed out.1)
        · exact absurd (here.failed failed) (Nat.not_lt.mpr out.2)
      exact pass.noop calm
    · intro room same j other from_ below there live
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (read.symm.trans there)
      have grows := timed.owed_up_len_ge
      have grows' := pass.owed_up_len_le
      have ups := (tablePlaces_eq.mp places).2.2
      have ups' := (tablePlaces_eq.mp pass.places).2.2
      obtain ⟨_, ⟨_, later⟩ | ⟨alive, looks⟩⟩ := live
      · exact absurd later (Nat.not_lt.mpr out.2)
      by_cases quiet : LiveRowQuiet s row
      · obtain rfl := timed.noop alive quiet
        exact pass.active room (by omega) _ row from_ below read ⟨held, .inr ⟨alive, looks⟩⟩
      obtain ⟨new', there', held', alive', looks', stays⟩ := timed.active alive (by grind) (by omega) (by omega)
      refine pass.active room (by omega) _ new' from_ below there' ⟨held', .inr ⟨alive', ?_⟩⟩
      rcases looks with looked | later
      · exact .inl (stays looked)
      have can : CanSolicit s₁ := by
        refine CanSolicit.of_same ?_ timed.own_eq timed.own_len_eq
        by_contra cannot
        refine quiet ⟨?_, ?_, ?_⟩ <;> grind
      have sendable : ¬ LinkEffect.Unsendable s₁ s₁.now new' := fun u => can ⟨u.source, u.untested⟩
      rw [timed.now_eq, timed.retrans_ms_eq] at *
      tauto
    · intro j other from_ below there0 alive reach
      obtain rfl := at_place from_ below
      obtain rfl := Option.some.inj (read.symm.trans there0)
      obtain ⟨nb1, post1⟩ := neighbour_timer_inactive_slot s pure place inside row read held alive out.1 reach s₁ timed.run
      obtain ⟨nb2, hnb2, hnb2a, hnb2f, hnb2r⟩ := pass.inactive place.val nb1 from_ below post1.slot post1.failed_eq post1.reach
      exact ⟨nb2, hnb2, hnb2a.trans post1.address_eq, hnb2f, hnb2r⟩
    · intro j other from_ below there2 live
      obtain rfl := at_place from_ below
      obtain ⟨mid, midThere, midAddr⟩ := pass.same_addr place.val other from_ below there2 live
      obtain rfl := Option.some.inj (there.symm.trans midThere)
      refine ⟨row, read, ?_, ?_⟩
      · rcases named with same | rfl
        · exact midAddr.trans same
        · rw [midAddr] at live; simp [no_neighbour6_eq] at live
      · rintro ⟨hfl, _⟩
        obtain rfl := Option.some.inj ((timed.failed_clear hfl).1.symm.trans there)
        rw [midAddr] at live; simp [no_neighbour6_eq] at live
  · have later (waits : row.want_ns = .Nothing) : s.now.val < row.deadline.val :=
      Nat.not_le.mp fun due => out ⟨waits, due⟩
    have quiet (alive : row.failed = false) (waits : row.want_ns = .Nothing) : LiveRowQuiet s row := by
      have deadline := pure.cache_deadline_eq row member held alive waits
      have later := later waits
      refine ⟨fun is => ?_, fun is => ?_, fun is => ?_⟩
      · simp only [cacheDeadline, is] at deadline
        have := activeAt_le (row.since.val + s.nd.reachable_ms.val)
        omega
      · simp only [cacheDeadline, is] at deadline
        have := activeAt_le (row.since.val + 5000)
        omega
      · have := activeAt_le (row.since.val + s.nd.retrans_ms.val)
        rcases is with ⟨is, _⟩ | is <;> simp only [cacheDeadline, is, waits] at deadline <;> omega
    have over (failed : row.failed = true) : s.now.val < row.deadline.val := later <| by
      by_contra wants
      simp [(pure.want_ns_live row member held wants).1] at failed
    obtain ⟨s', run, pass⟩ := unsendable6_pass pure read (fun _ => held) (fun _ => quiet)
      (fun _ failed _ => over failed) (fun _ failed _ => by have := over failed; omega)
      (fun _ _ failed => over failed)
    refine ⟨s', by rw [rowTimers, ite_eq_right held, ite_eq_right out, Std.bind_ok]; exact run, {
      cache_pure := pass.cache_pure
      places := pass.places
      now_eq := pass.now_eq
      own_eq := pass.own_eq
      own_len_eq := pass.own_len_eq
      retrans_ms_eq := pass.retrans_ms_eq
      reachable_ms_eq := pass.reachable_ms_eq
      notices_eq := pass.notices_eq
      owed_up_len_le := pass.owed_up_len_le
      others := pass.others
      passed := pass.passed
      noop := pass.noop
      active := pass.active
      inactive := pass.inactive
      row_after := fun j other from_ below there' live => by
        obtain rfl := at_place from_ below
        obtain ⟨mid, midThere, midAddr⟩ := pass.same_addr place.val other from_ below there' live
        obtain rfl := Option.some.inj (read.symm.trans midThere)
        exact ⟨row, read, midAddr, fun ⟨hfl, hdue⟩ => absurd (over hfl) (Nat.not_lt.mpr hdue)⟩
      failed_no_notice := pass.failed_no_notice }⟩

/-- The timers of the Neighbor Cache from `place` on. -/
theorem timers_loop1_pass (m : Nat) (pure : CachePure s) (place : Usize) (left : s.nd.cache.val.length - place.val = m) :
    ∃ s', discovery.Link.timers_loop1 lm.mem s s.now place = ok (LinkMarkFree.rowOf s') ∧ CachePass s s' place.val s.nd.cache.val.length := by
  induction m generalizing s place with
  | zero => exact ⟨s, timers_loop1_end (by omega), .refl pure (by omega)⟩
  | succ m ih =>
    have inside : place.val < s.nd.cache.val.length := by omega
    obtain ⟨s₁, run, first⟩ := row_timers_pass inside pure (List.getElem?_eq_getElem (by simpa using inside))
    obtain ⟨next, -, after⟩ := Loop.loopIndex_next place s.nd.cache.to_slice.len (by simpa using inside)
    have size := (tablePlaces_eq.mp first.places).2.1
    obtain ⟨s', rest, pass⟩ := ih first.cache_pure next (by omega)
    rw [size] at pass
    exact ⟨s', (timers_loop1_next inside (List.getElem?_eq_getElem _) run after).trans (first.now_eq ▸ rest),
      first.trans (after ▸ pass) (by omega) (by omega)⟩

end LinkLayerNdBridge
