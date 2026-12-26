import LinkLayer.Top.StillAsks6

/-! # What the sending side does to the Neighbor Cache

A step of the sending side writes one entry at most (`CacheStep`). An entry goes on under its address, looked up as before.
Or it goes: its address failed, its last probe had no answer, or no address of the host is left to ask from. Or a new
lookup takes a place. So the sending side learns no link address (`NoneLearned`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b c : ArrayLink} {now : U64} {slot : Nat} {row new : nd.Neighbour6}

/-- What becomes of the entry `row` at `now`. -/
inductive RowGoes (n : ArrayNd) (now : U64) (row new : nd.Neighbour6) : Prop
  | stays (named : new.address = row.address) (known : row.entry.reach = .Incomplete ↔ new.entry.reach = .Incomplete)
      (since : new.failed = false → new.since = now)
  | goes (empty : new = nd.NO_NEIGHBOUR6)
      (why : row.failed = true ∨ ranOut n now row = true ∧ row.entry.reach = .Probe ∨
        nd.Nd.assigned_source Mem n = ok 0#u128)

/-- What a step at `now` does to the Neighbor Cache. -/
inductive CacheStep (now : U64) (a b : ArrayLink) : Prop
  | same (cache : b.nd.cache = a.nd.cache)
  | row {slot : Nat} {row new : nd.Neighbour6} (read : a.nd.cache.val[slot]? = some row)
      (write : b.nd.cache.val = a.nd.cache.val.set slot new) (goes : RowGoes a.nd now row new)
  | lookup {slot : Nat} {row new : nd.Neighbour6} (read : a.nd.cache.val[slot]? = some row)
      (write : b.nd.cache.val = a.nd.cache.val.set slot new) (absent : ∀ other ∈ a.nd.cache.val, other.address ≠ new.address)
      (looks : new.entry.reach = .Incomplete)

theorem CacheStep.distinct (step : CacheStep now a b) (before : CacheNodup a) : CacheNodup b := by
  cases step with
  | same cache => unfold CacheNodup; rwa [cache]
  | row read write goes =>
    cases goes with
    | stays named => exact cacheNodup_set_same_addr before read write named
    | goes empty => exact cacheNodup_set_zero before (empty ▸ write)
  | lookup _ write absent => exact cacheNodup_set_fresh before write fun _ _ _ row read => absent row (List.mem_of_getElem? read)

/-- Any number of steps at `now`, from a cache with one entry for an address. -/
abbrev CacheSteps (now : U64) := Relation.ReflTransGen fun a b => CacheNodup a ∧ CacheStep now a b

theorem CacheSteps.distinct (steps : CacheSteps now a b) (before : CacheNodup a) : CacheNodup b := by
  induction steps with
  | refl => exact before
  | tail _ step _ => exact step.2.distinct step.1

/-- A step for the entry `row` in the place `slot` leaves the cache, or writes that place. -/
private def Writes (a b : ArrayLink) (now : U64) (slot : Nat) (row : nd.Neighbour6) : Prop :=
  b.nd.cache = a.nd.cache ∨ ∃ new, b.nd.cache.val = a.nd.cache.val.set slot new ∧ RowGoes a.nd now row new

private theorem Writes.step (writes : Writes a b now slot row) (read : a.nd.cache.val[slot]? = some row) : CacheStep now a b :=
  writes.elim .same fun ⟨_, write, goes⟩ => .row read write goes

/-- An entry left there is that of the same address. -/
private theorem Writes.named (writes : Writes a b now slot row) (read : a.nd.cache.val[slot]? = some row)
    (after : b.nd.cache.val[slot]? = some new) (some_ : new ≠ nd.NO_NEIGHBOUR6) : new.address = row.address := by
  rcases writes with same | ⟨_, write, goes⟩
  · rw [same] at after; rw [Option.some.inj (after.symm.trans read)]
  · rw [write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at after
    obtain rfl := Option.some.inj after
    cases goes with
    | stays named => exact named
    | goes empty => exact absurd empty some_

/-- A step of the state machine for an entry that no message came for. -/
private theorem of_row (distinct : CacheNodup a) (read : a.nd.cache.val[slot]? = some row) (some_ : row.address ≠ 0#u128)
    (step : RowStep a now slot row b) : Writes a b now slot row := by
  cases step with
  | same is => exact .inl (is ▸ rfl)
  | fails _ _ run =>
    rcases fail_resolution6_steps distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl some_ run with
      rfl | ⟨_, _, _, _, queue, drop, _, write, pass⟩
    · exact .inl rfl
    rw [(drop_owed_na_to_keeps_parts Mem drop).nd.trans (queue_up_keeps_parts Mem queue).nd,
      ← (pass_router_keeps_parts Mem pass).nd_cache] at write
    exact .inr ⟨_, write, .stays rfl .rfl nofun⟩
  | forgets w _ over => exact .inr ⟨_, w.write, .goes rfl (over.imp_right .inl)⟩
  | restarts w named _ since known => exact .inr ⟨_, w.write, .stays named known fun _ => since⟩

private theorem neighbour_timer (distinct : CacheNodup a) (read : a.nd.cache.val[slot]? = some row)
    (some_ : row.address ≠ 0#u128) (run : discovery.Link.neighbour_timer Mem a now row = ok b) : Writes a b now slot row := by
  rcases neighbour_timer_quiet run with rfl | ⟨_, _, quiet, run⟩
  · exact .inl rfl
  · exact of_row distinct read some_ (apply6_held distinct read some_ quiet run)

private theorem unsendable {place : Usize} (run : discovery.Link.unsendable6 Mem a now place = ok b) : CacheStep now a b := by
  obtain ⟨row, read, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact .same rfl
  | ends unsendable giveUp forget =>
    obtain ⟨_, -, emptied, -⟩ := forget6_fields forget
    rw [(give_up_place_fields giveUp).2.1] at emptied
    exact .row read emptied (.goes rfl (.inr (.inr unsendable.source)))

private theorem timers (distinct : CacheNodup a) (run : discovery.Link.timers Mem a now = ok b) : CacheSteps now a b := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact .refl
  | @tail timed next _ step before =>
    have distinct := before.distinct distinct
    cases step with
    | dad inside read tentative run =>
      cases (dad_timer_effect read).mp run with
      | waits => exact before
      | ends _ owe =>
        exact before.tail ⟨distinct, .same (queue_up_keeps_parts Mem ((owe_up_run Mem).mp owe)).nd_cache⟩
    | neighbour read some_ timer run =>
      rcases timer with rfl | timer
      · exact before.tail ⟨distinct, unsendable run⟩
      · have first := (neighbour_timer distinct read some_ timer).step read
        exact (before.tail ⟨distinct, first⟩).tail ⟨first.distinct distinct, unsendable run⟩
    | router _ _ _ _ drop run =>
      exact before.tail ⟨distinct, .same ((routers_changed_keeps_parts Mem run).nd_cache.trans
        (by rw [drop_router_frame Mem drop]))⟩
    | due => exact before.tail ⟨distinct, .same rfl⟩

private theorem due_timers (distinct : CacheNodup a)
    (run : (if now ≥ a.due then discovery.Link.timers Mem a now else ok a) = ok b) : CacheSteps now a b := by
  split at run
  · exact timers distinct run
  · exact Library.ok_inj run ▸ .refl

private theorem evicted_cache {fresh : Bool} (step : Apply6Evict Mem a fresh row b) : b.nd.cache = a.nd.cache := by
  cases step with
  | keep => rfl
  | note _ _ giveUp note => exact (note_ns_evicted_kept note).1.nd_cache.trans (give_up_told giveUp).1.nd_cache

private theorem resolve6 {address : U128} (distinct : CacheNodup a) (run : discovery.Link.resolve6 Mem a now address = ok b) :
    CacheSteps now a b := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact .refl
  have before := due_timers distinct timers
  cases (resolve6_now_effect Mem _ _ _ _).mp look with
  | stays => exact before
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full => exact before
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact (give_up_place_fields giveUp).2.2.2.2.1 rfl ▸ before
    | fresh _ _ _ _ new =>
      have cache := evicted_cache new.evict
      obtain ⟨_, w, named, entry, -⟩ := placed new cache (by simp [apply6Restamp, apply6Moved])
      exact before.tail ⟨before.distinct distinct, .lookup (cache ▸ w.read) (cache ▸ w.write)
        (named ▸ absent_of_place allowed.wanted.specified absent) (entry ▸ rfl)⟩

private theorem sending6 {hop destination : U128} (distinct : CacheNodup a)
    (run : discovery.Link.sending6 Mem a now hop destination = ok b) : CacheSteps now a b := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have remembered : s1.nd.cache = a.nd.cache := by
    cases dest with
    | remembered set => rw [set_dest_frame Mem set]
    | passed => rfl
  have first : CacheSteps now a s1 := .single ⟨distinct, .same remembered⟩
  replace distinct := first.distinct distinct
  cases steps with
  | unheld => exact first
  | @held at_ row used s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd hop
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row', read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    have second : Writes s1 s2 now at_.val row' := by
      cases timer with
      | passed => exact .inl rfl
      | reachable _ _ run => exact neighbour_timer distinct read live run
    have before := first.tail ⟨distinct, second.step read⟩
    cases use with
    | passed => exact before
    | stale state step run =>
      have named := second.named read reread fun empty => by
        rw [empty, no_neighbour6_eq] at state; cases state
      rw [← named] at live run
      have distinct := (second.step read).distinct distinct
      exact before.tail ⟨distinct, (of_row distinct reread live
        (apply6_held distinct reread live (stale_quiet state step) run)).step reread⟩

private theorem QuietStep.cache (distinct : CacheNodup a) (step : QuietStep a b) : CacheSteps a.now a b := by
  cases step with
  | due => exact .single ⟨distinct, .same rfl⟩
  | timers run => exact timers distinct run
  | prune run =>
    rw [prune_owed_eq] at run
    obtain ⟨timed, ran, expire⟩ := Library.bind_ok_inv run
    have before := due_timers distinct ran
    exact before.tail ⟨before.distinct distinct, .same (expire_anycast_owed_keeps_parts Mem expire).nd_cache⟩
  | sending6 run => exact sending6 distinct run
  | resolve6 run => exact resolve6 distinct run
  | popOwed run => exact .single ⟨distinct, .same (pop_owed_keeps_parts Mem run).nd_cache⟩
  | dadRefused run =>
    obtain ⟨_, _, _, _, keeps⟩ := dad_refused_row run
    exact .single ⟨distinct, .same keeps.nd_cache⟩
  | writeNd run =>
    cases write_nd_ready_steps run with
    | dad run =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
      exact .single ⟨distinct, .same rfl⟩
    | ns run =>
      obtain ⟨_, _, _, read, write, _⟩ := emit_ns_row run
      exact .single ⟨distinct, .row read write (.stays rfl .rfl fun _ => rfl)⟩
    | rs run => exact .single ⟨distinct, .same (emit_rs_keeps_parts run).nd_cache⟩
    | none => exact .refl

private theorem SendStep.cache (distinct : CacheNodup a) (step : SendStep a b) : CacheSteps a.now a b := by
  have same (nd : b.nd.cache = a.nd.cache) : CacheSteps a.now a b := .single ⟨distinct, .same nd⟩
  cases step with
  | quiet step => exact QuietStep.cache distinct step
  | resolve4 run => exact same (congrArg (·.cache) (resolve4_keeps_parts run).nd)
  | failDueArp _ run => exact same (congrArg (·.cache) (fail_due_arp_keeps_parts Mem run).nd)
  | requestHeader run =>
    cases (request_header_effect Mem _ _ _).mp run with
    | early => exact .refl
    | scanned _ failed scan =>
      refine same ?_
      rw [scan.frame]
      exact congrArg (·.cache) (fail_due_arp_keeps_parts Mem failed).nd
  | writeRequest run =>
    obtain ⟨at_, count, -, -, stays, other⟩ := write_request_effect Mem run
    by_cases last : at_ = count
    · exact stays last ▸ .refl
    · exact same (congrArg (·.cache) (other last).keeps.nd)

/-- Link has a link address for `address`: the entry is not looked up. -/
def Resolved6 (link : ArrayLink) (address : U128) : Prop :=
  address ≠ 0#u128 ∧ ∃ row ∈ link.nd.cache.val, row.address = address ∧ row.entry.reach ≠ .Incomplete

/-- An address has one entry at `b` if it had one at `a`, and each that has a link address at `b` had one at `a`. -/
def NoneLearned (a b : ArrayLink) : Prop :=
  CacheNodup a → CacheNodup b ∧ ∀ {address}, Resolved6 b address → Resolved6 a address

namespace NoneLearned

theorem refl (a : ArrayLink) : NoneLearned a a := fun distinct => ⟨distinct, id⟩

theorem trans (first : NoneLearned a b) (second : NoneLearned b c) : NoneLearned a c := fun distinct =>
  have ⟨distinct, first⟩ := first distinct
  have ⟨distinct, second⟩ := second distinct
  ⟨distinct, first ∘ second⟩

theorem same (cache : b.nd.cache = a.nd.cache) : NoneLearned a b := fun distinct =>
  ⟨by unfold CacheNodup; rwa [cache], by unfold Resolved6; rw [cache]; exact id⟩

private theorem step (step : CacheStep now a b) : NoneLearned a b := fun distinct => by
  refine ⟨step.distinct distinct, fun {address} ⟨some_, other, member, named, known⟩ => ?_⟩
  cases step with
  | same cache => exact ⟨some_, other, cache ▸ member, named, known⟩
  | row read write goes =>
    rw [write] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact ⟨some_, other, old, named, known⟩
    · cases goes with
      | stays same looks => exact ⟨some_, _, List.mem_of_getElem? read, same.symm.trans named, mt looks.mp known⟩
      | goes empty => exact absurd (named.symm.trans (by rw [empty, no_neighbour6_eq])) some_
  | lookup _ write _ looks =>
    rw [write] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact ⟨some_, other, old, named, known⟩
    · exact absurd looks known

theorem steps (steps : CacheSteps now a b) : NoneLearned a b := by
  induction steps with
  | refl => exact .refl a
  | tail _ next before => exact before.trans (.step next.2)

end NoneLearned

/-- **The sending side learns no link address.** -/
theorem noneLearnedKeeper : SendKeeper now (NoneLearned a) where
  advance before := before.trans (.same rfl)
  dfs before ran := by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact before
    | remembered _ _ remember => cases (remember_neighbour_effect Mem _ _ _).mp remember; exact before.trans (.same rfl)
  step _ before step :=
    before.trans fun distinct => NoneLearned.steps (SendStep.cache distinct step) distinct

end LinkLayerTop
