import LinkLayer.Top.StillAsks6

/-! # What the sending side does to the Neighbor Cache

A step of the sending side writes one entry at most (`CacheStep`). An entry goes on under its address, looked up as before.
Or it goes: its address failed, its last probe had no answer, or no address of the host is left to ask from. Or a new
lookup takes a place (`LookupTakes`). So the sending side learns no link address (`NoneLearned`). An entry that goes while
it is looked up is reported to IP (`gone`), and else only the end of a timer queues a notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c : lm.State} {now : U64} {slot : Nat} {row new other : nd.Neighbour6}

/-- An entry without a link address is looked up, or its lookup failed. -/
theorem looks_of_unresolved (distinct : CacheNodup a)
    (cold : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → row.entry.reach = .Incomplete)
    (member : row ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) (none_ : nd.Nd.resolved lm.mem a.nd row.address = ok none) :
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

/-- The step keeps the Default Router List, and `more` is all it queues for IP. -/
def Queues (a b : lm.State) (more : List OwedUp) : Prop :=
  LinkReady a → b.nd.routers = a.nd.routers ∧ toldUp b = toldUp a ++ more

/-- A change to other parts. -/
theorem Queues.keeps {more : List OwedUp} {changed : List LinkRecord.Part} (queues : Queues a b more)
    (keeps : LinkRecord.Keeps changed b c)
    (apart : ∀ part ∈ [LinkRecord.Part.ndRouters, .owedUp, .owedUpStart, .owedUpLen], part ∉ changed := by decide) :
    Queues a c more := fun ready => by
  rw [keeps.nd_routers (apart _ (by decide)), told_of_keeps keeps fun part here => apart part (.tail _ here)]
  exact queues ready

theorem Queues.refl (a : lm.State) : Queues a a [] := fun _ => ⟨rfl, (List.append_nil _).symm⟩

/-- What IP is told when the entry `row` goes: the lookup of its address was given up, if it was looked up. -/
def gone (row : nd.Neighbour6) : List OwedUp :=
  if row.address ≠ 0#u128 ∧ LooksUp row then [.GivenUp row.address] else []

theorem gone_idle (idle : ¬ LooksUp row) : gone row = [] := ite_eq_right fun looks => idle looks.2

def goneNoSource (row : nd.Neighbour6) : List OwedUp :=
  if row.address ≠ 0#u128 ∧ LooksUp row then [.NoSource row.address] else []

theorem goneNoSource_idle (idle : ¬ LooksUp row) : goneNoSource row = [] := ite_eq_right fun looks => idle looks.2

theorem Queues.given_up (some_ : row.address ≠ 0#u128) (run : discovery.Link.give_up_place lm.mem a row = ok (true, b)) :
    Queues a b (gone row) := by
  cases (give_up_place_effect lm.mem _ _ _ _).mp run with
  | resolving looks live capacity queue =>
    rw [gone, ite_eq_left ⟨some_, looks, live⟩]
    exact fun ready => ⟨congrArg (·.routers) (queue_up_keeps_parts lm.mem queue).nd,
      told_of_queue ready.owed_up_start (up_capacity_places capacity) queue⟩
  | idle not => exact gone_idle not ▸ .refl a

theorem Queues.no_source (some_ : row.address ≠ 0#u128) (run : discovery.Link.no_source_place lm.mem a row = ok (true, b)) :
    Queues a b (goneNoSource row) := by
  cases (no_source_place_effect lm.mem _ _ _ _).mp run with
  | resolving looks live capacity queue =>
    rw [goneNoSource, ite_eq_left ⟨some_, looks, live⟩]
    exact fun ready => ⟨congrArg (·.routers) (queue_up_keeps_parts lm.mem queue).nd,
      told_of_queue ready.owed_up_start (up_capacity_places capacity) queue⟩
  | idle not => exact goneNoSource_idle not ▸ .refl a

/-- The lookup `row` had no answer in time to the last solicitation it may send. -/
def Spent (n : lm.NdState) (now : U64) (row : nd.Neighbour6) : Prop :=
  row.address ≠ 0#u128 ∧ LooksUp row ∧ ranOut n now row = true ∧ ¬ row.sent < nd.MAX_MULTICAST_SOLICIT

/-- The host has no IPv6 address to ask from, and tests none. -/
structure NoneAsks (n : lm.NdState) : Prop where
  source : nd.Nd.assigned_source lm.mem n = ok 0#u128
  untested : nd.Nd.has_tentative lm.mem n = ok false

/-- What becomes of the entry `row` in a step at `now`. -/
inductive RowGoes (a : lm.State) (now : U64) (row new : nd.Neighbour6) (b : lm.State) : Prop
  | stays (named : new.address = row.address) (known : row.entry.reach = .Incomplete ↔ new.entry.reach = .Incomplete)
      (since : new.failed = false → new.since = now)
      (cold : LinkReady a → new.failed = true → row.failed = true ∧ row.want_ns ≠ .Nothing ∨ Spent a.nd now row)
      (turns : new.want_ns ≠ .Nothing → new.failed = false →
        row.failed = false ∧ ranOut a.nd now row = true ∧ new.ns_spaced_from = row.ns_spaced_from)
      (base : new.want_ns ≠ .Nothing → new.failed = false →
        new.sent = 0#u8 ∨
          new.sent = row.sent ∧ new.ns_spaced_from = row.ns_spaced_from ∧ ranOut a.nd now row = true ∧
            (row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe))
      (queues : Queues a b [] ∨ Spent a.nd now row)
  | goes (some_ : row.address ≠ 0#u128) (empty : new = nd.NO_NEIGHBOUR6)
      (why : row.failed = true ∨ ranOut a.nd now row = true ∧ row.entry.reach = .Probe ∧ ¬ row.sent < nd.MAX_UNICAST_SOLICIT ∨
        Unsendable a now row) (queues : Queues a b (gone row) ∨ Queues a b (goneNoSource row))

/-- What a step at `now` does to the Neighbor Cache. It queues nothing else for IP while no test of an address and no
lifetime of a router is over. -/
inductive CacheStep (now : U64) (a b : lm.State) : Prop
  | same (cache : b.nd.cache = a.nd.cache)
      (queues : (Tested a now.val → Queues a b []) ∨ ∃ router ∈ a.nd.routers.val, lifetimeOver now router = true)
  | row {slot : Nat} {row new : nd.Neighbour6} (read : a.nd.cache.val[slot]? = some row)
      (write : b.nd.cache.val = a.nd.cache.val.set slot new) (goes : RowGoes a now row new b)

/-- A step that writes neither the cache nor what is queued for IP. -/
theorem CacheStep.still {changed : List LinkRecord.Part} (keeps : LinkRecord.Keeps changed a b)
    (apart : ∀ part ∈ [LinkRecord.Part.ndCache, .ndRouters, .owedUp, .owedUpStart, .owedUpLen], part ∉ changed := by decide) :
    CacheStep now a b :=
  .same (keeps.nd_cache (apart _ (by decide)))
    (.inl fun _ => (Queues.refl a).keeps keeps fun part here => apart part (.tail _ here))

theorem CacheStep.distinct (step : CacheStep now a b) (before : CacheNodup a) : CacheNodup b := by
  cases step with
  | same cache => unfold CacheNodup; rwa [cache]
  | row read write goes =>
    cases goes with
    | stays named => exact cacheNodup_set_same_addr before read write named
    | goes _ empty => exact cacheNodup_set_zero before (empty ▸ write)

/-- Any number of steps at `now`, from a cache with one entry for an address. They leave the tests of the host's addresses
while none is over. -/
abbrev CacheSteps (now : U64) := Relation.ReflTransGen fun a b : lm.State =>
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

/-- A new lookup of `address` at `now` takes the place `slot` of the Neighbor Cache. -/
structure LookupTakes (now : U64) (a b : lm.State) (address : U128) (slot : Usize) (row new : nd.Neighbour6) : Prop where
  victim : ∃ claim, discovery.Link.claim_of lm.mem a address .Multicast = ok claim ∧ nd.Nd.victim lm.mem a.nd claim = ok slot
  read : a.nd.cache.val[slot.val]? = some row
  write : b.nd.cache.val = a.nd.cache.val.set slot new
  absent : nd.Nd.place lm.mem a.nd address = ok a.nd.cache.to_slice.len
  specified : address ≠ 0#u128
  named : new.address = address
  looks : LooksUp new
  since : new.since = now
  source : nd.Nd.assigned_source lm.mem a.nd ≠ ok 0#u128
  tells : TellsNone a b
  queues : Queues a b (gone row)

theorem LookupTakes.distinct {address : U128} {slot : Usize} (takes : LookupTakes now a b address slot row new)
    (before : CacheNodup a) : CacheNodup b :=
  cacheNodup_set_fresh before takes.write fun _ _ _ _ read =>
    takes.named ▸ absent_of_place takes.specified takes.absent _ (List.mem_of_getElem? read)

/-- What a step of the sending side does to the Neighbor Cache: with a lookup only if `looks`. -/
inductive CacheRun (looks : Prop) (now : U64) (a b : lm.State) : Prop
  | same (cache : b.nd.cache = a.nd.cache) (queues : Queues a b [])
  | steps (steps : CacheSteps now a b)
  | lookup {mid : lm.State} {address : U128} {slot : Usize} {row new : nd.Neighbour6} (asked : looks)
      (before : CacheSteps now a mid) (takes : LookupTakes now mid b address slot row new)

/-- A step for the entry `row` in the place `slot` leaves the cache, or writes that place. -/
private def Writes (a b : lm.State) (now : U64) (slot : Nat) (row : nd.Neighbour6) : Prop :=
  b = a ∨ ∃ new, b.nd.cache.val = a.nd.cache.val.set slot new ∧ RowGoes a now row new b

private theorem Writes.step (writes : Writes a b now slot row) (read : a.nd.cache.val[slot]? = some row) : CacheStep now a b :=
  writes.elim (by rintro rfl; exact .same rfl (.inl fun _ => .refl b)) fun ⟨_, write, goes⟩ => .row read write goes

/-- An entry left there is that of the same address. -/
private theorem Writes.named (writes : Writes a b now slot row) (read : a.nd.cache.val[slot]? = some row)
    (after : b.nd.cache.val[slot]? = some new) (some_ : new ≠ nd.NO_NEIGHBOUR6) : new.address = row.address := by
  rcases writes with rfl | ⟨_, write, goes⟩
  · rw [Option.some.inj (after.symm.trans read)]
  · rw [write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at after
    obtain rfl := Option.some.inj after
    cases goes with
    | stays named => exact named
    | goes _ empty => exact absurd empty some_

/-- A step of the state machine for an entry that no message came for. -/
private theorem of_row (distinct : CacheNodup a) (read : a.nd.cache.val[slot]? = some row) (some_ : row.address ≠ 0#u128)
    (step : RowStep a now slot row b) : Writes a b now slot row := by
  cases step with
  | same is => exact .inl is
  | fails looks out spent run =>
    rcases fail_resolution6_steps distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl some_ run with
      rfl | ⟨_, _, _, _, queue, drop, _, write, pass⟩
    · exact .inl rfl
    have spent : Spent a.nd now row := ⟨some_, looks, out, spent⟩
    rw [(drop_owed_na_to_keeps_parts lm.mem drop).nd.trans (queue_up_keeps_parts lm.mem queue).nd,
      ← (pass_router_keeps_parts lm.mem pass).nd_cache] at write
    exact .inr ⟨_, write, .stays rfl .rfl nofun (fun _ _ => .inr spent) nofun nofun (.inr spent)⟩
  | forgets w idle over =>
    exact .inr ⟨_, w.write, .goes some_ rfl (over.imp_right .inl) (.inl (gone_idle idle ▸ (Queues.refl a).keeps w.kept))⟩
  | restarts w named live since known turns sent =>
    exact .inr ⟨_, w.write, .stays named known (fun _ => since) (fun _ failed => by rw [live] at failed; cases failed)
      (fun wants _ => turns wants) (fun _ _ => sent) (.inl ((Queues.refl a).keeps w.kept))⟩

private theorem neighbour_timer (distinct : CacheNodup a) (read : a.nd.cache.val[slot]? = some row)
    (some_ : row.address ≠ 0#u128) (run : discovery.Link.neighbour_timer lm.mem a now row = ok b) : Writes a b now slot row :=
  of_row distinct read some_ (neighbour_timer_held distinct read some_ run)

private theorem unsendable {place : Usize} (run : discovery.Link.unsendable6 lm.mem a now place = ok b)
    (held : ∀ row, a.nd.cache.val[place.val]? = some row → row ≠ nd.NO_NEIGHBOUR6 → row.address ≠ 0#u128) : CacheStep now a b := by
  obtain ⟨row, read, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact .same rfl (.inl fun _ => .refl a)
  | ends unsendable giveUp forget =>
    obtain ⟨_, -, emptied, keeps⟩ := forget6_fields forget
    rw [(no_source_place_fields giveUp).2.1] at emptied
    have some_ := held row read fun empty => unsendable.wants (by rw [empty, no_neighbour6_eq])
    exact .row read emptied (.goes some_ rfl (.inr (.inr unsendable)) (.inr ((Queues.no_source some_ giveUp).keeps keeps)))

private theorem timers (distinct : CacheNodup a) (run : discovery.Link.timers lm.mem a now = ok b) : CacheSteps now a b := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact .refl
  | @tail timed next _ step before =>
    have there := before.distinct distinct
    cases step with
    | dad inside read tentative run =>
      refine before.tail ⟨there, .same ?_ (.inl fun tested ready => by
        cases dad_waits ready read (tested _ inside _ read tentative) run
        exact Queues.refl _ ready), fun ready tested => dad_waits ready read (tested _ inside _ read tentative) run ▸ .refl _⟩
      cases (dad_timer_effect read).mp run with
      | waits => rfl
      | ends _ owe => exact (queue_up_keeps_parts lm.mem ((owe_up_run lm.mem).mp owe)).nd_cache
    | neighbour read some_ timer run =>
      rcases timer with rfl | ⟨-, timer⟩
      · exact before.after distinct (unsendable run fun _ there _ => Option.some.inj (read.symm.trans there) ▸ some_) (.unsendable6 run)
      · have first := neighbour_timer there read some_ timer
        exact (before.after distinct (first.step read) (.neighbour_timer timer)).after distinct
          (unsendable run fun _ after live => first.named read after live ▸ some_) (.unsendable6 run)
    | router read some_ over _ drop run =>
      rw [elapsed_spec, ok.injEq] at over
      exact before.after distinct (.same ((routers_changed_keeps_parts lm.mem run).nd_cache.trans (by rw [drop_router_frame lm.mem drop]))
        (.inr ⟨_, List.mem_of_getElem? read, by simpa [lifetimeOver, some_] using over⟩))
        ((TellsNone.routers_changed run).after (by rw [drop_router_frame lm.mem drop]; rfl) rfl
          (by rw [drop_router_frame lm.mem drop]; rfl))
    | due due => exact before.after distinct (.still (changed := [.due]) (by frame_same)) (.same rfl rfl)

private theorem due_timers (distinct : CacheNodup a)
    (run : (if now ≥ a.due then discovery.Link.timers lm.mem a now else ok a) = ok b) : CacheSteps now a b := by
  split at run
  · exact timers distinct run
  · exact Library.ok_inj run ▸ .refl

private theorem evicted (step : Apply6Evict lm.mem a true row b) : b.nd.cache = a.nd.cache ∧ Queues a b (gone row) := by
  cases step with
  | keep spare => exact ⟨rfl, show Queues a a (gone row) from by
      rw [gone, ite_eq_right fun some_ => spare ⟨rfl, some_.1⟩]; exact .refl a⟩
  | note _ some_ giveUp note =>
    have noted := (note_ns_evicted_kept note).1
    exact ⟨noted.nd_cache.trans (give_up_told giveUp).1.nd_cache, (Queues.given_up some_ giveUp).keeps noted⟩

/-- A lookup changes nothing, or takes a place. -/
theorem resolve6_now_takes {address : U128} (run : discovery.Link.resolve6_now lm.mem a now address = ok b) :
    b = a ∨ ∃ slot row new, LookupTakes now a b address slot row new := by
  cases (resolve6_now_effect lm.mem _ _ _ _).mp run with
  | stays => exact .inl rfl
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full => exact .inl rfl
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact .inl ((give_up_place_fields giveUp).2.2.2.2.1 rfl)
    | fresh _ claimed victim _ new =>
      obtain ⟨cache, queues⟩ := evicted new.evict
      obtain ⟨_, w, named, entry, live, since⟩ := placed new cache (by simp [apply6Restamp, apply6Moved])
      refine .inr ⟨_, _, _, ⟨_, claimed, victim⟩, cache ▸ w.read, cache ▸ w.write, absent, allowed.wanted.specified, named,
        ⟨entry ▸ rfl, live⟩, since, fun none_ => ?_, .apply6 run, queues.keeps w.kept⟩
      obtain ⟨_, some_, asks⟩ := allowed.source
      exact asks (Library.ok_inj (some_.symm.trans none_))

private theorem resolve6 {looks : Prop} (asked : looks) {address : U128} (distinct : CacheNodup a)
    (run : discovery.Link.resolve6 lm.mem a now address = ok b) : CacheRun looks now a b := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact .same rfl (.refl b)
  have before := due_timers distinct timers
  rcases resolve6_now_takes look with rfl | ⟨_, _, _, takes⟩
  · exact .steps before
  · exact .lookup asked before takes

private theorem sending6 {hop destination : U128} (distinct : CacheNodup a)
    (run : discovery.Link.sending6 lm.mem a now hop destination = ok b) : CacheSteps now a b := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have first : CacheSteps now a s1 := by
    cases dest with
    | @remembered n set =>
      have keeps : LinkRecord.Keeps [.ndDests, .ndDestNext] a { a with nd := n } := by frame_same [set_dest_frame lm.mem set]
      exact .one distinct (.still keeps) (.same (by rw [set_dest_frame lm.mem set]; rfl) rfl
        (by rw [set_dest_frame lm.mem set]; rfl))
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
  | due => exact .same rfl ((Queues.refl a).keeps (changed := [.due]) (by frame_same))
  | timers run => exact .steps (timers distinct run)
  | prune run =>
    rw [prune_owed_eq] at run
    obtain ⟨timed, ran, expire⟩ := Library.bind_ok_inv run
    have keeps := expire_anycast_owed_keeps_parts lm.mem expire
    exact .steps ((due_timers distinct ran).after distinct (.still keeps)
      (.of_keeps (expire_anycast_owed_step_kept expire) keeps))
  | sending6 run => exact .steps (sending6 distinct run)
  | resolve6 run asked => exact resolve6 asked distinct run
  | popOwed run =>
    have keeps := pop_owed_keeps_parts lm.mem run
    exact .same keeps.nd_cache ((Queues.refl a).keeps keeps)
  | dadRefused run =>
    obtain ⟨_, _, _, _, keeps⟩ := dad_refused_row run
    exact .same keeps.nd_cache ((Queues.refl a).keeps keeps)
  | writeNd run =>
    have kept := write_nd_ready_step_kept run
    cases write_nd_ready_steps run with
    | dad run =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
      exact .same rfl ((Queues.refl a).keeps (changed := [.ndOwn, .due]) (by frame_same))
    | ns run first inside =>
      obtain ⟨_, _, _, read, write, keeps⟩ := emit_ns_row run
      refine .steps (.one distinct (.row read write (.stays rfl .rfl (fun _ => rfl) (fun ready failed => .inl ⟨failed, ?_⟩)
        (absurd rfl) (absurd rfl) (.inl ((Queues.refl a).keeps keeps)))) (.of_keeps kept keeps))
      obtain ⟨_, _, asks⟩ := LinkLayerNdWire.ready_ns_spec a a.now ready.own_len
      obtain rfl := Library.ok_inj (first.symm.trans asks.run)
      obtain ⟨-, _, there, -, wants, -⟩ := asks.found (by simpa using inside)
      exact Option.some.inj (there.symm.trans read) ▸ wants
    | rs run =>
      have keeps := emit_rs_keeps_parts run
      exact .same keeps.nd_cache ((Queues.refl a).keeps keeps)
    | none => exact .same rfl (.refl a)

/-- A step that is none of Neighbor Discovery leaves its state, and no step moves the clock. -/
theorem _root_.LinkLayerArp.SendStepIf.quiet_or_nd (step : SendStepIf looks a b) :
    QuietStepIf looks a b ∨ b.nd = a.nd ∧ b.now = a.now := by
  have failed {t : U64} {a b : lm.State} (run : Link.fail_due_arp lm.mem a t = ok b) : b.nd = a.nd ∧ b.now = a.now :=
    have keeps := fail_due_arp_keeps_parts lm.mem run
    ⟨keeps.nd, keeps.now⟩
  cases step with
  | quiet step => exact .inl step
  | resolve4 run => exact .inr ⟨(resolve4_keeps_parts run).nd, (resolve4_keeps_parts run).now⟩
  | failDueArp _ _ run => exact .inr (failed run)
  | requestHeader run =>
    cases (request_header_effect lm.mem _ _ _).mp run with
    | early => exact .inr ⟨rfl, rfl⟩
    | scanned _ run scan =>
      have same := failed run
      rw [scan.frame]
      exact .inr same
  | writeRequest run =>
    obtain ⟨at_, count, -, -, stays, other⟩ := write_request_effect lm.mem run
    by_cases last : at_ = count
    · exact .inr (stays last ▸ ⟨rfl, rfl⟩)
    · exact .inr ⟨(other last).keeps.nd, (other last).keeps.now⟩

/-- Link has a link address for `address`: the entry is not looked up. -/
def Resolved6 (link : lm.State) (address : U128) : Prop :=
  address ≠ 0#u128 ∧ ∃ row ∈ link.nd.cache.val, row.address = address ∧ row.entry.reach ≠ .Incomplete

/-- An address has one entry at `b` if it had one at `a`, and each that has a link address at `b` had one at `a`. -/
def NoneLearned (a b : lm.State) : Prop :=
  CacheNodup a → CacheNodup b ∧ ∀ {address}, Resolved6 b address → Resolved6 a address

namespace NoneLearned

theorem refl (a : lm.State) : NoneLearned a a := fun distinct => ⟨distinct, id⟩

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
      | goes _ empty => exact absurd (named.symm.trans (by rw [empty, no_neighbour6_eq])) some_

private theorem takes {address : U128} {place : Usize} (takes : LookupTakes now a b address place row new) : NoneLearned a b := by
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
def Unresolved6 (link : lm.State) (address : U128) : Prop := CacheNodup link ∧ ¬ Resolved6 link address

theorem NoneLearned.unresolved (learns : NoneLearned a b) {address} (lacks : Unresolved6 a address) : Unresolved6 b address :=
  have ⟨distinct, back⟩ := learns lacks.1
  ⟨distinct, lacks.2 ∘ back⟩

/-- **The sending side learns no link address.** -/
theorem noneLearnedKeeper : SendKeeper now (NoneLearned a) where
  advance before := before.trans (.same rfl)
  dfs before ran := by
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact before
    | remembered _ _ remember => cases (remember_neighbour_effect lm.mem _ _ _).mp remember; exact before.trans (.same rfl)
  step _ before step :=
    before.trans <| step.quiet_or_nd.elim (fun step distinct => NoneLearned.run (step.cache distinct) distinct)
      fun nd => .same (congrArg (·.cache) nd.1)

end LinkLayerTop
