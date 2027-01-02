import LinkLayer.Step.Driven.Notices.TimerRuns
import LinkLayer.Top.PlacesKept

/-! # No lookup ends by its timer while the sending side goes on at one time

`NoneEnds now a b`: from `a` to `b` no lookup of an IPv6 address failed, and Link owes IP only that addresses are
unreachable whose lookup gave up its place, no more than there are default routers. It holds at a link that owes IP nothing
where no timer is over, and each step at `now` keeps it (`NoneEnds.step`, `NoneEnds.takes`): an entry written has its whole
time before it, and only the lookup of a default router takes the place of an entry looked up. Such a place is taken once
for each router. With no address left to ask from no lookup starts, and none that goes on has to ask. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c : lm.State} {now : U64} {slot : Nat} {row new : nd.Neighbour6} {address : U128}

theorem noSource_same (tests : testParts b = testParts a) : noSource b.nd = noSource a.nd := by
  simp only [testParts, Prod.mk.injEq] at tests
  unfold noSource
  rw [tests.2.1, tests.2.2.1]

/-- `address` has an entry whose lookup did not fail. -/
def Lives (n : lm.NdState) (address : U128) : Prop := ∃ row ∈ n.cache.val, row.address = address ∧ row.failed = false

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer

open Classical in
/-- The places that entries looked up may still give up while no timer is over: one for each default router without an
entry, while there is an address to ask from. -/
noncomputable def placesLeft (n : lm.NdState) : Nat :=
  if noSource n = true then 0
  else n.routers.val.countP fun router => decide (router.address ≠ 0#u128 ∧ ¬ Lives n router.address)

theorem placesLeft_le (n : lm.NdState) : placesLeft n ≤ 2 := by
  unfold placesLeft
  split
  · exact Nat.zero_le 2
  · exact List.countP_le_length.trans n.routers.property.le

private theorem countP_drops {α : Type} {p q : α → Bool} {x : α} : ∀ {l : List α}, (∀ y ∈ l, p y = true → q y = true) →
    x ∈ l → p x = false → q x = true → l.countP p < l.countP q
  | y :: l, less, inside, lost, had => by
    have rest := List.countP_mono_left (l := l) (p := p) (q := q) fun z there => less z (.tail _ there)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp inside with rfl | there
    · simp only [lost, had, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := countP_drops (fun z there => less z (.tail _ there)) there lost had
      have := less y (.head _)
      split_ifs <;> first | omega | exact absurd (this ‹_›) ‹_›

/-- What has an entry keeps one. -/
private theorem places_mono (routers : c.nd.routers = b.nd.routers) (source : noSource c.nd = noSource b.nd)
    (lives : noSource b.nd = false → ∀ address, address ≠ 0#u128 → Lives b.nd address → Lives c.nd address) :
    placesLeft c.nd ≤ placesLeft b.nd := by
  simp only [placesLeft, source, routers]
  split
  · exact le_rfl
  · rename_i sourced
    exact List.countP_mono_left fun router _ lacks => by
      simp only [decide_eq_true_eq] at lacks ⊢
      exact ⟨lacks.1, fun lived => lacks.2 (lives (Bool.eq_false_iff.mpr sourced) _ lacks.1 lived)⟩

/-- The other entries stay where one is written. -/
private theorem Lives.set (read : b.nd.cache.val[slot]? = some row) (write : c.nd.cache.val = b.nd.cache.val.set slot new)
    (lived : Lives b.nd address) (stays : row.address = address → row.failed = false → new.address = address ∧ new.failed = false) :
    Lives c.nd address := by
  obtain ⟨other, member, named, live⟩ := lived
  obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
  have there : b.nd.cache.val[j]? = some other := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
  by_cases is : slot = j
  · subst is
    obtain rfl := Option.some.inj (there.symm.trans read)
    exact ⟨new, by rw [write]; exact List.mem_set inside new, stays named live⟩
  · exact ⟨other, List.mem_of_getElem? (i := j) (by rw [write, List.getElem?_set_ne is]; exact there), named, live⟩

/-- From `a` to `b` no lookup of an IPv6 address failed, and at `now` no wait of `b` is over. -/
structure NoneEnds (now : U64) (a b : lm.State) : Prop where
  rows : RowsRest now b
  asks : ∀ row ∈ b.nd.cache.val, ¬ Spent b.nd now row
  sendable : ∀ row ∈ b.nd.cache.val, row.address ≠ 0#u128 → ¬ Unsendable b now row
  lives : ∀ router ∈ b.nd.routers.val, lifetimeOver now router = false
  told : ∀ item ∈ toldUp b, ∃ address, item = .GivenUp address
  few : (toldUp b).length + placesLeft b.nd ≤ 2
  failed : ∀ row ∈ b.nd.cache.val, row.address ≠ 0#u128 → row.failed = true →
    row.want_ns = .Nothing ∧ now.val < row.deadline.val ∧ row ∈ a.nd.cache.val

namespace NoneEnds

private theorem unspent (times : lasts c.nd = lasts b.nd) (spent : Spent c.nd now row) : Spent b.nd now row := by
  rwa [Spent, ranOut_same times] at spent

/-- A step that leaves the cache and queues nothing. -/
theorem same (kept : NoneEnds now a b) (ready : LinkReady b) (cache : c.nd.cache = b.nd.cache) (queues : Queues b c [])
    (tests : lasts c.nd = lasts b.nd ∧ noSource c.nd = noSource b.nd ∧
      (∀ row, Unsendable c now row → Unsendable b now row) ∧
      (nd.Nd.has_tentative lm.mem b.nd = ok false → nd.Nd.has_tentative lm.mem c.nd = ok false)) :
    NoneEnds now a c := by
  obtain ⟨routers, told⟩ := queues ready
  obtain ⟨times, source, uns, unt⟩ := tests
  rw [List.append_nil] at told
  refine ⟨kept.rows.same cache times uns unt, fun row member spent => kept.asks row (cache ▸ member) (unspent times spent),
    fun row member some_ ends => kept.sendable row (cache ▸ member) some_ (uns row ends),
    routers ▸ kept.lives, by rw [told]; exact kept.told, ?_, cache ▸ kept.failed⟩
  rw [told]
  exact (Nat.add_le_add_left (places_mono routers source fun _ _ _ lived => by unfold Lives; rwa [cache]) _).trans kept.few

/-- One entry written. -/
private theorem written (kept : NoneEnds now a b) (rows : RowsRest now c)
    (write : c.nd.cache.val = b.nd.cache.val.set slot new) (tells : TellsNone b c)
    (routers : c.nd.routers = b.nd.routers) {more : List OwedUp} (told : toldUp c = toldUp b ++ more)
    (given_up : ∀ item ∈ more, ∃ address, item = .GivenUp address)
    (few : more.length + placesLeft c.nd ≤ placesLeft b.nd)
    (since : new.address ≠ 0#u128 → new.failed = false → new.since = now)
    (sendable : new.address ≠ 0#u128 → ¬ Unsendable c now new)
    (live : new.address ≠ 0#u128 → new.failed = false) :
    NoneEnds now a c where
  rows := rows
  asks row member spent := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact kept.asks row old (unspent tells.lasts spent)
    · exact Bool.false_ne_true ((rows.anew (since spent.1 spent.2.1.2)).symm.trans spent.2.2.1)
  sendable row member some_ ends := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · have parts := tells.tests
      simp only [testParts, Prod.mk.injEq] at parts
      exact kept.sendable row old some_ (ends.of_same parts.2.1.symm parts.2.2.1.symm parts.2.2.2.1.symm)
    · exact sendable some_ ends
  lives := routers ▸ kept.lives
  told item owed := (List.mem_append.mp (told ▸ owed)).elim (kept.told item) (given_up item)
  few := by
    have := kept.few
    rw [told, List.length_append]
    omega
  failed row member some_ is := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact kept.failed row old some_ is
    · exact absurd ((live some_).symm.trans is) Bool.false_ne_true

private theorem gone_given_up (row : nd.Neighbour6) : ∀ item ∈ gone row, ∃ address, item = .GivenUp address := by
  unfold gone
  split <;> simp

/-- An entry goes on, or goes. -/
theorem step (kept : NoneEnds now a b) (ready : LinkReady b) (tested : Tested b now.val) (step : CacheStep now b c)
    (tells : TellsNone b c) : NoneEnds now a c := by
  have parts := tells.tests
  simp only [testParts, Prod.mk.injEq] at parts
  obtain ⟨-, own, len, retrans, -⟩ := parts
  have source := noSource_same tells.tests
  have rows := (kept.rows.step ready step tells).1
  cases step with
  | same cache queues =>
    rcases queues with queues | ⟨router, inside, over⟩
    · exact kept.same ready cache (queues tested)
        ⟨tells.lasts, source, fun _ e => e.of_same own.symm len.symm retrans.symm,
          fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using h⟩
    · exact absurd over (by simp [kept.lives router inside])
  | @row slot row new read write goes =>
    have member := List.mem_of_getElem? read
    cases goes with
    | stays named known since cold turns base queues =>
      have live (some_ : new.address ≠ 0#u128) : new.failed = false := Bool.eq_false_iff.mpr fun failed =>
        have ⟨failed, wants⟩ := (cold ready failed).resolve_right (kept.asks row member)
        wants (kept.failed row member (named ▸ some_) failed).1
      obtain ⟨routers, told⟩ := queues.resolve_right (kept.asks row member) ready
      refine kept.written rows write tells routers told nofun ?_
        (fun _ => since) (fun some_ ends => ?_) live
      · rw [List.length_nil, Nat.zero_add]
        exact places_mono routers source fun _ _ some_ lived => lived.set read write fun is _ =>
          ⟨named.trans is, live (named.trans is ▸ some_)⟩
      · have live := live some_
        obtain ⟨looked, out, spaced⟩ := turns ends.wants live
        have sendable := kept.sendable row member (named ▸ some_)
        have hrow_wants : row.want_ns ≠ .Nothing := fun rests =>
          Bool.false_ne_true ((kept.rows.idle row member (named ▸ some_) looked rests).symm.trans out)
        have hsrc_b : nd.Nd.assigned_source lm.mem b.nd = ok 0#u128 := by
          simpa only [nd.Nd.assigned_source, nd.Nd.owned, own, len] using ends.source
        have hsp_b : discovery.Link.ns_ready lm.mem b row.ns_spaced_from now = ok true := by
          simpa only [discovery.Link.ns_ready, spaced, retrans] using ends.spaced
        rcases ends.due with untested | ⟨ht, elapsed⟩
        · exact sendable ⟨hrow_wants, hsrc_b, hsp_b,
            .inl (by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using untested)⟩
        · have hwait_pos : 0 < unsendableWaitVal c.nd.retrans_ms.val := by
            unfold unsendableWaitVal
            have := ready.retrans
            have hu : 0 < U64.max := by simp [U64.max, U64.numBits]
            rw [retrans]; omega
          rcases base ends.wants live with h0 | ⟨hsent, hsp, -, -⟩
          · have hbase : unsendableBaseVal new = now.val := by
              unfold unsendableBaseVal; simp [h0, since live]
            omega
          · by_cases hs0 : new.sent = 0#u8
            · have hbase : unsendableBaseVal new = now.val := by
                unfold unsendableBaseVal; simp [hs0, since live]
              omega
            · have hpos_new : 0 < new.sent.val := by
                have : new.sent.val ≠ 0 := fun h => hs0 (UScalar.eq_of_val_eq h); omega
              have hpos_row : 0 < row.sent.val := by rw [← hsent]; exact hpos_new
              cases hnsf : row.ns_spaced_from with
              | Never =>
                have hbase : unsendableBaseVal new = now.val := by
                  unfold unsendableBaseVal; simp [hpos_new, hsp, hnsf, since live]
                omega
              | At t0 =>
                have hbase_eq : unsendableBaseVal row = unsendableBaseVal new := by
                  unfold unsendableBaseVal; simp [hpos_new, hpos_row, hsp, hnsf]
                exact sendable ⟨hrow_wants, hsrc_b, hsp_b,
                  .inr ⟨by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using ht, by
                    rw [hbase_eq, ← retrans]; exact elapsed⟩⟩
    | goes some_ empty why queues =>
      have none_ : new.address = 0#u128 := by rw [empty, no_neighbour6_eq]
      have idle : ¬ LooksUp row := fun looks => by
        rcases why with failed | ⟨_, probe, _⟩ | ends
        · exact Bool.false_ne_true (looks.2.symm.trans failed)
        · exact nomatch looks.1.symm.trans probe
        · exact kept.sendable row member some_ ends
      have ⟨routers, told⟩ : c.nd.routers = b.nd.routers ∧ toldUp c = toldUp b ++ [] := by
        rcases queues with queues | queues
        · obtain ⟨r, t⟩ := queues ready; rw [gone_idle idle] at t; exact ⟨r, t⟩
        · obtain ⟨r, t⟩ := queues ready; rw [goneNoSource_idle idle] at t; exact ⟨r, t⟩
      refine kept.written rows write tells routers told nofun ?_ (absurd none_) (absurd none_) (absurd none_)
      rw [List.length_nil, Nat.zero_add]
      refine places_mono routers source fun _ _ _ lived => lived.set read write fun _ live => ?_
      rcases why with failed | ⟨out, probe, spent⟩ | ends
      · exact absurd (live.symm.trans failed) Bool.false_ne_true
      · exact absurd (kept.rows.probes row member some_ probe out) spent
      · exact absurd ends (kept.sendable row member some_)

/-- A lookup starts. -/
theorem takes {slot : Usize} (kept : NoneEnds now a b) (ready : LinkReady b) (takes : LookupTakes now b c address slot row new) :
    NoneEnds now a c := by
  have source := noSource_same takes.tells.tests
  have sourced : noSource b.nd = false := Bool.eq_false_iff.mpr fun none_ =>
    takes.source ((assigned_source_eq b.nd ready.own_len).trans (congrArg ok (of_decide_eq_true none_)))
  obtain ⟨routers, told⟩ := takes.queues ready
  have some_ : new.address ≠ 0#u128 := takes.named ▸ takes.specified
  have parts := takes.tells.tests
  simp only [testParts, Prod.mk.injEq] at parts
  have rows := kept.rows.set takes.write (takes.distinct kept.rows.distinct) takes.tells.lasts
    (fun _ e => e.of_same parts.2.1.symm parts.2.2.1.symm parts.2.2.2.1.symm)
    (fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, parts.2.1, parts.2.2.1] using h)
    (fun _ _ => takes.looks.1) (fun _ _ => takes.since) (fun _ notInc => absurd takes.looks.1 notInc)
  refine kept.written rows takes.write takes.tells routers told (gone_given_up row) ?_
    (fun _ _ => takes.since) (fun _ ends =>
      takes.source (by simpa only [nd.Nd.assigned_source, nd.Nd.owned, parts.2.1, parts.2.2.1] using ends.source))
    fun _ => takes.looks.2
  obtain ⟨claim, claimed, victim⟩ := takes.victim
  obtain ⟨_, post⟩ := victim_spec b.nd claim
  obtain rfl := Library.ok_inj (post.run.symm.trans victim)
  obtain ⟨old, there, free⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp takes.read).1)
  obtain rfl := Option.some.inj (there.symm.trans takes.read)
  have lives : ∀ router ∈ b.nd.routers.val, router.address ≠ 0#u128 → Lives b.nd router.address → Lives c.nd router.address :=
    fun router inside some_ lived => lived.set takes.read takes.write fun is live => by
      rcases free with none_ | ⟨unlisted | failed, -⟩
      · exact absurd (is.symm.trans none_) some_
      · rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at unlisted
        exact absurd ⟨is ▸ some_, router, inside, is.symm⟩ unlisted
      · rw [failed] at live; cases live
  have mono (router) (inside : router ∈ b.nd.routers.val) (lacks : router.address ≠ 0#u128 ∧ ¬ Lives c.nd router.address) :
      router.address ≠ 0#u128 ∧ ¬ Lives b.nd router.address := lacks.imp_right (mt (lives router inside lacks.1))
  simp only [placesLeft, source, sourced, routers, Bool.false_eq_true, ↓reduceIte]
  unfold gone
  split
  swap
  · rw [List.length_nil, Nat.zero_add]
    exact List.countP_mono_left (by simpa using mono)
  rename_i looks
  have listed : nd.Nd.is_router lm.mem b.nd address = ok true := by
    cases (claim_of_effect lm.mem _ _ _ _).mp claimed with
    | router listed => exact listed
    | peer _ idle => cases idle
    | send =>
      have may := (free.resolve_left looks.1).2
      simp [placeRankValue, mayTake, looks.2.1, looks.2.2] at may
  rw [is_router_spec, ok.injEq, decide_eq_true_eq] at listed
  obtain ⟨-, router, inside, rfl⟩ := listed
  rw [List.length_singleton, Nat.add_comm]
  refine countP_drops (x := router) (by simpa using mono) inside ?_ ?_
  · simpa using fun _ => ⟨new, takes.write ▸ List.mem_set (List.getElem?_eq_some_iff.mp takes.read).1 new, takes.named, takes.looks.2⟩
  · have absent := absent_of_place takes.specified takes.absent
    simp only [decide_eq_true_eq]
    exact ⟨takes.specified, fun ⟨row, member, named, _⟩ => absent row member named⟩

/-- Any number of steps of the cache, while no test of an address is over. -/
theorem steps (kept : NoneEnds now a b) (ready : LinkReady b) (tested : Tested b now.val) (steps : CacheSteps now b c) :
    TellsNone b c ∧ NoneEnds now a c := by
  induction steps with
  | refl => exact ⟨.refl b, kept⟩
  | tail _ last ih =>
    obtain ⟨tells, kept⟩ := ih
    have ready := tells.kept.ready ready
    have tested := tested.same tells.tests
    have tells' := last.2.2 ready tested
    exact ⟨tells.trans tells', kept.step ready tested last.2.1 tells'⟩

/-- A step of the sending side for Neighbor Discovery. -/
theorem quiet (kept : NoneEnds b.now a b) (ready : LinkReady b) (tested : Tested b b.now.val) (step : QuietStep b c)
    (tests : lasts c.nd = lasts b.nd ∧ noSource c.nd = noSource b.nd ∧
      (∀ row, Unsendable c b.now row → Unsendable b b.now row) ∧
      (nd.Nd.has_tentative lm.mem b.nd = ok false → nd.Nd.has_tentative lm.mem c.nd = ok false)) :
    NoneEnds b.now a c := by
  cases step.cache kept.rows.distinct with
  | same cache queues => exact kept.same ready cache queues tests
  | steps steps => exact (kept.steps ready tested steps).2
  | lookup _ before takes =>
    obtain ⟨tells, kept⟩ := kept.steps ready tested before
    exact kept.takes (tells.kept.ready ready) takes

/-- The timers find nothing to do, but where no address is left to ask from. -/
theorem timers_leave (kept : NoneEnds b.now a b) (ready : LinkReady b) (tested : Tested b b.now.val) : TimersLeave b := by
  intro sourced timed run
  split at run
  swap
  · exact ⟨b.due, (Library.ok_inj run).symm⟩
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact ⟨b.due, rfl⟩
  | tail _ step before =>
    obtain ⟨due, rfl⟩ := before
    cases step with
    | dad inside read tentative run => exact ⟨due, dad_waits ready.unread read (tested _ inside _ read tentative) run⟩
    | @neighbour place row _ _ read some_ timer run =>
      have member := List.mem_of_getElem? read
      obtain rfl : _ = { b with due } := timer.elim id fun ⟨⟨idle, over⟩, timer⟩ => by
        have live : row.failed = false := Bool.eq_false_iff.mpr fun failed =>
          absurd over (not_le.mpr (kept.failed row member some_ failed).2.1)
        exact (neighbour_timer_quiet live timer).resolve_right fun ⟨out, _⟩ =>
          Bool.false_ne_true ((kept.rows.idle row member some_ live idle).symm.trans out)
      obtain ⟨_, _, run⟩ := unsendable6_run run
      cases run with
      | stays | full => exact ⟨due, rfl⟩
      | ends unsendable => exact absurd unsendable.source sourced
    | router read some_ over _ _ _ =>
      rw [elapsed_spec, ok.injEq] at over
      have := kept.lives _ (List.mem_of_getElem? read)
      simp [lifetimeOver, some_] at this
      simp at over
      omega
    | due due => exact ⟨due, rfl⟩

/-- It holds at a link that owes IP nothing, once its timers have run. -/
theorem of_settled {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (settled : LinkLayerNdBridge.Settled a) (none_ : a.owed_up_len.val = 0) (room : 0 < a.owed_up.val.length)
    (lasts : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → a.now.val < row.deadline.val) :
    NoneEnds a.now a a := by
  have room : a.owed_up_len.val < a.owed_up.val.length := none_ ▸ room
  have rows := RowsRest.of_settled inv settled room
  exact {
    rows
    asks := fun row member spent => by
      by_cases idle : row.want_ns = .Nothing
      · exact Bool.false_ne_true ((rows.idle row member spent.1 spent.2.1.2 idle).symm.trans spent.2.2.1)
      · exact spent.2.2.2 (by rw [max_multicast_solicit_eq]; exact ((inv.cache_fields row member spent.1).want_ns_sent idle).1)
    sendable := fun row member some_ ends => (settled.neighbors row member some_).goes_on ⟨ends, fun _ _ => room⟩
    lives := fun router member => by
      by_cases some_ : router.address = 0#u128
      · simp [lifetimeOver, some_]
      · have := settled.quiescent.2.2 router member some_
        simp only [lifetimeOver, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact .inr (by omega)
    told := by simp [toldUp, none_, ringElems_zero]
    few := by simpa [toldUp, none_, ringElems_zero] using placesLeft_le a.nd
    failed := fun row member some_ is => ⟨(inv.cache_failed row member some_ is).2.1, lasts row member some_ is, member⟩ }

end NoneEnds

end LinkLayerTop
