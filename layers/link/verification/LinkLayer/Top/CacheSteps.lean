import LinkLayer.Top.StillAsks6

/-! # What the sending side does to the Neighbor Cache

A step of the sending side writes one entry at most (`CacheStep`). An entry goes on under its address, looked up as before.
Or it goes: its address failed, its last probe had no answer, or no address of the host is left to ask from. Or a new
lookup takes a place (`LookupTakes`). So the sending side learns no link address (`NoneLearned`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b c : ArrayLink} {now : U64} {slot : Nat} {row new other : nd.Neighbour6}

/-- An address has one entry. -/
theorem one_row (distinct : CacheNodup a) (member : row ∈ a.nd.cache.val) (there : other ∈ a.nd.cache.val)
    (some_ : row.address ≠ 0#u128) (same : row.address = other.address) : row = other := by
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨j, inside', rfl⟩ := List.getElem_of_mem there
  by_cases is : i = j
  · subst is; rfl
  · exact absurd same (distinct i j (by simpa using inside) (by simpa using inside') is _ _
      (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside') some_ (same ▸ some_))

/-- An entry without a link address is looked up, or its lookup failed. -/
theorem looks_of_unresolved (distinct : CacheNodup a)
    (cold : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → row.entry.reach = .Incomplete)
    (member : row ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) (none_ : nd.Nd.resolved Mem a.nd row.address = ok none) :
    row.entry.reach = .Incomplete := by
  obtain ⟨_, run, value⟩ := resolved_spec a.nd row.address
  obtain rfl := Library.ok_inj (none_.symm.trans run)
  cases first : a.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of row.address)) with
  | none => exact absurd (List.find?_eq_none.mp first row member) (by simp [some_])
  | some other =>
    have found := List.find?_some first
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at found
    obtain rfl := one_row distinct member (List.mem_of_find?_eq_some first) some_ (ip6Of_inj found.2).symm
    rw [first] at value
    by_contra known
    have live : row.failed = false := Bool.eq_false_iff.mpr (mt (cold row member some_) known)
    simp [live, known] at value

/-- The host has no IPv6 address to ask from, and tests none. -/
structure NoneAsks (n : ArrayNd) : Prop where
  source : nd.Nd.assigned_source Mem n = ok 0#u128
  untested : nd.Nd.has_tentative Mem n = ok false

/-- What becomes of the entry `row` at `now`. -/
inductive RowGoes (n : ArrayNd) (now : U64) (row new : nd.Neighbour6) : Prop
  | stays (named : new.address = row.address) (known : row.entry.reach = .Incomplete ↔ new.entry.reach = .Incomplete)
      (since : new.failed = false → new.since = now) (cold : new.failed = true → row.failed = true ∨ new.entry.reach = .Incomplete)
  | goes (empty : new = nd.NO_NEIGHBOUR6)
      (why : row.failed = true ∨ ranOut n now row = true ∧ row.entry.reach = .Probe ∧ ¬ row.sent < nd.MAX_UNICAST_SOLICIT ∨
        NoneAsks n)

/-- What a step at `now` does to the Neighbor Cache. -/
inductive CacheStep (now : U64) (a b : ArrayLink) : Prop
  | same (cache : b.nd.cache = a.nd.cache)
  | row {slot : Nat} {row new : nd.Neighbour6} (read : a.nd.cache.val[slot]? = some row)
      (write : b.nd.cache.val = a.nd.cache.val.set slot new) (goes : RowGoes a.nd now row new)

theorem CacheStep.distinct (step : CacheStep now a b) (before : CacheNodup a) : CacheNodup b := by
  cases step with
  | same cache => unfold CacheNodup; rwa [cache]
  | row read write goes =>
    cases goes with
    | stays named => exact cacheNodup_set_same_addr before read write named
    | goes empty => exact cacheNodup_set_zero before (empty ▸ write)

/-- Any number of steps at `now`, from a cache with one entry for an address. They leave the tests of the host's addresses
while none is over. -/
abbrev CacheSteps (now : U64) := Relation.ReflTransGen fun a b =>
  CacheNodup a ∧ CacheStep now a b ∧ (LinkReady a → Tested a now.val → TellsNone a b)

namespace CacheSteps

theorem distinct (steps : CacheSteps now a b) (before : CacheNodup a) : CacheNodup b := by
  induction steps with
  | refl => exact before
  | tail _ step _ => exact step.2.1.distinct step.1

/-- One more step, that leaves the tests. -/
theorem after (steps : CacheSteps now a b) (before : CacheNodup a) (step : CacheStep now b c) (tells : TellsNone b c) :
    CacheSteps now a c :=
  steps.tail ⟨steps.distinct before, step, fun _ _ => tells⟩

theorem one (before : CacheNodup a) (step : CacheStep now a b) (tells : TellsNone a b) : CacheSteps now a b :=
  .after .refl before step tells

end CacheSteps

/-- A new lookup of `address` takes the place `slot` of the Neighbor Cache. -/
structure LookupTakes (a b : ArrayLink) (address : U128) (slot : Usize) (row new : nd.Neighbour6) : Prop where
  victim : ∃ claim, discovery.Link.claim_of Mem a address .Multicast = ok claim ∧ nd.Nd.victim Mem a.nd claim = ok slot
  read : a.nd.cache.val[slot.val]? = some row
  write : b.nd.cache.val = a.nd.cache.val.set slot new
  absent : nd.Nd.place Mem a.nd address = ok 8#usize
  specified : address ≠ 0#u128
  named : new.address = address
  looks : LooksUp new
  tells : TellsNone a b

theorem LookupTakes.distinct {address : U128} {slot : Usize} (takes : LookupTakes a b address slot row new)
    (before : CacheNodup a) : CacheNodup b :=
  cacheNodup_set_fresh before takes.write fun _ _ _ _ read =>
    takes.named ▸ absent_of_place takes.specified takes.absent _ (List.mem_of_getElem? read)

/-- What a step of the sending side does to the Neighbor Cache: with a lookup only if `looks`. -/
inductive CacheRun (looks : Prop) (now : U64) (a b : ArrayLink) : Prop
  | same (cache : b.nd.cache = a.nd.cache)
  | steps (steps : CacheSteps now a b)
  | lookup {mid : ArrayLink} {address : U128} {slot : Usize} {row new : nd.Neighbour6} (asked : looks)
      (before : CacheSteps now a mid) (takes : LookupTakes mid b address slot row new)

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
  | fails looks _ run =>
    rcases fail_resolution6_steps distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl some_ run with
      rfl | ⟨_, _, _, _, queue, drop, _, write, pass⟩
    · exact .inl rfl
    rw [(drop_owed_na_to_keeps_parts Mem drop).nd.trans (queue_up_keeps_parts Mem queue).nd,
      ← (pass_router_keeps_parts Mem pass).nd_cache] at write
    exact .inr ⟨_, write, .stays rfl .rfl nofun fun _ => .inr looks.1⟩
  | forgets w _ over => exact .inr ⟨_, w.write, .goes rfl (over.imp_right .inl)⟩
  | restarts w named live since known =>
    exact .inr ⟨_, w.write, .stays named known (fun _ => since) fun failed => by rw [live] at failed; cases failed⟩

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
    exact .row read emptied (.goes rfl (.inr (.inr ⟨unsendable.source, unsendable.untested⟩)))

private theorem timers (distinct : CacheNodup a) (run : discovery.Link.timers Mem a now = ok b) : CacheSteps now a b := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact .refl
  | @tail timed next _ step before =>
    have there := before.distinct distinct
    cases step with
    | dad inside read tentative run =>
      refine before.tail ⟨there, .same ?_, fun ready tested => dad_waits ready read (tested _ inside _ read tentative) run ▸ .refl _⟩
      cases (dad_timer_effect read).mp run with
      | waits => rfl
      | ends _ owe => exact (queue_up_keeps_parts Mem ((owe_up_run Mem).mp owe)).nd_cache
    | neighbour read some_ timer run =>
      rcases timer with rfl | timer
      · exact before.after distinct (unsendable run) (.unsendable6 run)
      · have first := (neighbour_timer there read some_ timer).step read
        exact (before.after distinct first (.neighbour_timer timer)).after distinct (unsendable run) (.unsendable6 run)
    | router _ _ _ _ drop run =>
      exact before.after distinct (.same ((routers_changed_keeps_parts Mem run).nd_cache.trans (by rw [drop_router_frame Mem drop])))
        ((TellsNone.routers_changed run).after (by rw [drop_router_frame Mem drop]; rfl))
    | due => exact before.after distinct (.same rfl) (.same rfl rfl)

private theorem due_timers (distinct : CacheNodup a)
    (run : (if now ≥ a.due then discovery.Link.timers Mem a now else ok a) = ok b) : CacheSteps now a b := by
  split at run
  · exact timers distinct run
  · exact Library.ok_inj run ▸ .refl

private theorem evicted_cache {fresh : Bool} (step : Apply6Evict Mem a fresh row b) : b.nd.cache = a.nd.cache := by
  cases step with
  | keep => rfl
  | note _ _ giveUp note => exact (note_ns_evicted_kept note).1.nd_cache.trans (give_up_told giveUp).1.nd_cache

/-- A lookup changes nothing, or takes a place. -/
theorem resolve6_now_takes {address : U128} (run : discovery.Link.resolve6_now Mem a now address = ok b) :
    b = a ∨ ∃ slot row new, LookupTakes a b address slot row new := by
  cases (resolve6_now_effect Mem _ _ _ _).mp run with
  | stays => exact .inl rfl
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full => exact .inl rfl
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact .inl ((give_up_place_fields giveUp).2.2.2.2.1 rfl)
    | fresh _ claimed victim _ new =>
      have cache := evicted_cache new.evict
      obtain ⟨_, w, named, entry, live, -⟩ := placed new cache (by simp [apply6Restamp, apply6Moved])
      exact .inr ⟨_, _, _, ⟨_, claimed, victim⟩, cache ▸ w.read, cache ▸ w.write, absent, allowed.wanted.specified, named,
        ⟨entry ▸ rfl, live⟩, .apply6 run⟩

private theorem resolve6 {looks : Prop} (asked : looks) {address : U128} (distinct : CacheNodup a)
    (run : discovery.Link.resolve6 Mem a now address = ok b) : CacheRun looks now a b := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact .same rfl
  have before := due_timers distinct timers
  rcases resolve6_now_takes look with rfl | ⟨_, _, _, takes⟩
  · exact .steps before
  · exact .lookup asked before takes

private theorem sending6 {hop destination : U128} (distinct : CacheNodup a)
    (run : discovery.Link.sending6 Mem a now hop destination = ok b) : CacheSteps now a b := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have first : CacheSteps now a s1 := by
    cases dest with
    | remembered set => exact .one distinct (.same (by rw [set_dest_frame Mem set])) (.same (by rw [set_dest_frame Mem set]; rfl) rfl)
    | passed => exact .refl
  have there := first.distinct distinct
  cases steps with
  | unheld => exact first
  | @held at_ row used s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd hop
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row', read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    have ⟨second, tells⟩ : Writes s1 s2 now at_.val row' ∧ TellsNone s1 s2 := by
      cases timer with
      | passed => exact ⟨.inl rfl, .refl _⟩
      | reachable _ _ run => exact ⟨neighbour_timer there read live run, .neighbour_timer run⟩
    have before := first.after distinct (second.step read) tells
    cases use with
    | passed => exact before
    | stale state step run =>
      have named := second.named read reread fun empty => by
        rw [empty, no_neighbour6_eq] at state; cases state
      rw [← named] at live run
      have there := (second.step read).distinct there
      exact before.after distinct ((of_row there reread live
        (apply6_held there reread live (stale_quiet state step) run)).step reread) (.apply6 run)

variable {looks : Prop}

theorem _root_.LinkLayerArp.QuietStepIf.cache (step : QuietStepIf looks a b) (distinct : CacheNodup a) : CacheRun looks a.now a b := by
  cases step with
  | due => exact .same rfl
  | timers run => exact .steps (timers distinct run)
  | prune run =>
    rw [prune_owed_eq] at run
    obtain ⟨timed, ran, expire⟩ := Library.bind_ok_inv run
    have keeps := expire_anycast_owed_keeps_parts Mem expire
    exact .steps ((due_timers distinct ran).after distinct (.same keeps.nd_cache)
      (.of_keeps (expire_anycast_owed_step_kept expire) keeps))
  | sending6 run => exact .steps (sending6 distinct run)
  | resolve6 run asked => exact resolve6 asked distinct run
  | popOwed run => exact .same (pop_owed_keeps_parts Mem run).nd_cache
  | dadRefused run =>
    obtain ⟨_, _, _, _, keeps⟩ := dad_refused_row run
    exact .same keeps.nd_cache
  | writeNd run =>
    have kept := write_nd_ready_step_kept run
    cases write_nd_ready_steps run with
    | dad run =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
      exact .same rfl
    | ns run =>
      obtain ⟨_, _, _, read, write, keeps⟩ := emit_ns_row run
      exact .steps (.one distinct (.row read write (.stays rfl .rfl (fun _ => rfl) .inl)) (.of_keeps kept keeps))
    | rs run => exact .same (emit_rs_keeps_parts run).nd_cache
    | none => exact .same rfl

/-- A step that is none of Neighbor Discovery leaves its state, and no step moves the clock. -/
theorem _root_.LinkLayerArp.SendStepIf.quiet_or_nd (step : SendStepIf looks a b) :
    QuietStepIf looks a b ∨ b.nd = a.nd ∧ b.now = a.now := by
  have failed {t : U64} {a b : ArrayLink} (run : Link.fail_due_arp Mem a t = ok b) : b.nd = a.nd ∧ b.now = a.now :=
    have keeps := fail_due_arp_keeps_parts Mem run
    ⟨keeps.nd, keeps.now⟩
  cases step with
  | quiet step => exact .inl step
  | resolve4 run => exact .inr ⟨(resolve4_keeps_parts run).nd, (resolve4_keeps_parts run).now⟩
  | failDueArp _ run => exact .inr (failed run)
  | requestHeader run =>
    cases (request_header_effect Mem _ _ _).mp run with
    | early => exact .inr ⟨rfl, rfl⟩
    | scanned _ run scan =>
      have same := failed run
      rw [scan.frame]
      exact .inr same
  | writeRequest run =>
    obtain ⟨at_, count, -, -, stays, other⟩ := write_request_effect Mem run
    by_cases last : at_ = count
    · exact .inr (stays last ▸ ⟨rfl, rfl⟩)
    · exact .inr ⟨(other last).keeps.nd, (other last).keeps.now⟩

theorem _root_.LinkLayerArp.SendStepIf.cache (step : SendStepIf looks a b) (distinct : CacheNodup a) : CacheRun looks a.now a b :=
  step.quiet_or_nd.elim (·.cache distinct) fun nd => .same (congrArg (·.cache) nd.1)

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

private theorem takes {address : U128} {place : Usize} (takes : LookupTakes a b address place row new) : NoneLearned a b := by
  refine fun distinct => ⟨takes.distinct distinct, fun ⟨some_, other, member, named, known⟩ => ?_⟩
  rw [takes.write] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact ⟨some_, other, old, named, known⟩
  · exact absurd takes.looks.1 known

theorem steps (steps : CacheSteps now a b) : NoneLearned a b := by
  induction steps with
  | refl => exact .refl a
  | tail _ next before => exact before.trans (.step next.2.1)

theorem run (run : CacheRun looks now a b) : NoneLearned a b := by
  cases run with
  | same cache => exact .same cache
  | steps run => exact .steps run
  | lookup _ before last => exact (steps before).trans (takes last)

end NoneLearned

/-- Link has no link address for `address`. -/
def Unresolved6 (link : ArrayLink) (address : U128) : Prop := CacheNodup link ∧ ¬ Resolved6 link address

theorem NoneLearned.unresolved (learns : NoneLearned a b) {address} (lacks : Unresolved6 a address) : Unresolved6 b address :=
  have ⟨distinct, back⟩ := learns lacks.1
  ⟨distinct, lacks.2 ∘ back⟩

/-- **The sending side learns no link address.** -/
theorem noneLearnedKeeper : SendKeeper now (NoneLearned a) where
  advance before := before.trans (.same rfl)
  dfs before ran := by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact before
    | remembered _ _ remember => cases (remember_neighbour_effect Mem _ _ _).mp remember; exact before.trans (.same rfl)
  step _ before step :=
    before.trans fun distinct => NoneLearned.run (step.cache distinct) distinct

end LinkLayerTop
