import LinkLayer.Top.PlacesKept

/-! # No lookup ends by its timer while the sending side goes on at one time

`NoneEnds now a b`: from `a` to `b` no lookup of an IPv6 address failed, Link owes IP only that addresses are unreachable
whose lookup gave up its place, and only a few. It holds at a link that owes IP nothing where no timer is over, and each
step at `now` keeps it (`NoneEnds.step`, `NoneEnds.takes`): an entry written has its whole time before it, and only the
lookup of a default router takes the place of an entry looked up. Such a place is taken once for each router. With no
address left to ask from, the entries looked up go, and no lookup starts. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b c : ArrayLink} {now : U64} {slot : Nat} {row new : nd.Neighbour6} {address : U128}

theorem noSource_same (tests : testParts b = testParts a) : noSource b.nd = noSource a.nd := by
  simp only [testParts, Prod.mk.injEq] at tests
  unfold noSource
  rw [tests.2.1, tests.2.2.1]

/-- `address` has an entry whose lookup did not fail. -/
def Lives (n : ArrayNd) (address : U128) : Prop := ∃ row ∈ n.cache.val, row.address = address ∧ row.failed = false

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer

open Classical in
/-- The places that entries looked up may still give up while no timer is over: one for each default router without an
entry, or with no address to ask from, their own. -/
noncomputable def placesLeft (n : ArrayNd) : Nat :=
  if noSource n = true then n.cache.val.countP fun row => decide (row.address ≠ 0#u128 ∧ row.entry.reach = .Incomplete)
  else n.routers.val.countP fun router => decide (router.address ≠ 0#u128 ∧ ¬ Lives n router.address)

theorem placesLeft_le (n : ArrayNd) : placesLeft n ≤ 8 := by
  have cache : n.cache.val.length = 8 := n.cache.property
  have routers : n.routers.val.length = 2 := n.routers.property
  unfold placesLeft
  split
  · exact List.countP_le_length.trans cache.le
  · exact List.countP_le_length.trans (by omega)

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

/-- With an address to ask from: what has an entry keeps one. -/
private theorem places_mono (routers : c.nd.routers = b.nd.routers) (sourced : noSource b.nd = false)
    (source : noSource c.nd = noSource b.nd)
    (lives : ∀ address, address ≠ 0#u128 → Lives b.nd address → Lives c.nd address) : placesLeft c.nd ≤ placesLeft b.nd := by
  simp only [placesLeft, source, sourced, routers, Bool.false_eq_true, ↓reduceIte]
  exact List.countP_mono_left fun router _ lacks => by
    simp only [decide_eq_true_eq] at lacks ⊢
    exact ⟨lacks.1, fun lived => lacks.2 (lives _ lacks.1 lived)⟩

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
    exact ⟨new, write ▸ List.mem_set inside new, stays named live⟩
  · exact ⟨other, List.mem_of_getElem? (write ▸ (List.getElem?_set_ne is).trans there), named, live⟩

/-- From `a` to `b` no lookup of an IPv6 address failed, and at `now` no wait of `b` is over. -/
structure NoneEnds (now : U64) (a b : ArrayLink) : Prop where
  rows : RowsRest now b
  asks : ∀ row ∈ b.nd.cache.val, ¬ Spent b.nd now row
  lives : ∀ router ∈ b.nd.routers.val, lifetimeOver now router = false
  told : ∀ item ∈ toldUp b, ∃ address, item = .Unreachable address
  few : (toldUp b).length + placesLeft b.nd ≤ 8
  failed : ∀ row ∈ b.nd.cache.val, row.address ≠ 0#u128 → row.failed = true →
    ∃ old ∈ a.nd.cache.val, old.address = row.address ∧ old.failed = true

namespace NoneEnds

private theorem unspent (retrans : c.nd.retrans_ms = b.nd.retrans_ms) (spent : Spent c.nd now row) : Spent b.nd now row := by
  obtain ⟨some_, looks, out, last⟩ := spent
  exact ⟨some_, looks, by simpa only [ranOut, lasts, looks.1, retrans] using out, last⟩

/-- A step that leaves the cache and queues nothing. -/
theorem same (kept : NoneEnds now a b) (ready : LinkReady b) (cache : c.nd.cache = b.nd.cache) (queues : Queues b c [])
    (tests : c.nd.retrans_ms = b.nd.retrans_ms ∧ noSource c.nd = noSource b.nd) : NoneEnds now a c := by
  obtain ⟨routers, told⟩ := queues ready
  rw [List.append_nil] at told
  refine ⟨kept.rows.same cache tests.1, ?_, routers ▸ kept.lives, told ▸ kept.told, ?_, cache ▸ kept.failed⟩
  · exact fun row member spent => kept.asks row (cache ▸ member) (unspent tests.1 spent)
  · have places : placesLeft c.nd ≤ placesLeft b.nd := by
      cases sourced : noSource b.nd with
      | true => simp only [placesLeft, tests.2, sourced, cache, ↓reduceIte, le_refl]
      | false => exact places_mono routers sourced tests.2 fun _ _ lived => by unfold Lives; rwa [cache]
    rw [told]
    exact (Nat.add_le_add_left places _).trans kept.few

/-- One entry written. -/
private theorem written (kept : NoneEnds now a b) (rows : RowsRest now c)
    (write : c.nd.cache.val = b.nd.cache.val.set slot new) (retrans : c.nd.retrans_ms = b.nd.retrans_ms)
    (routers : c.nd.routers = b.nd.routers) {more : List OwedUp} (told : toldUp c = toldUp b ++ more)
    (unreachable : ∀ item ∈ more, ∃ address, item = .Unreachable address)
    (few : more.length + placesLeft c.nd ≤ placesLeft b.nd)
    (asks : ¬ Spent c.nd now new)
    (failed : new.address ≠ 0#u128 → new.failed = true → ∃ old ∈ b.nd.cache.val, old.address = new.address ∧ old.failed = true) :
    NoneEnds now a c where
  rows := rows
  asks row member spent := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact kept.asks row old (unspent retrans spent)
    · exact asks spent
  lives := routers ▸ kept.lives
  told item owed := (List.mem_append.mp (told ▸ owed)).elim (kept.told item) (unreachable item)
  few := by
    have := kept.few
    rw [told, List.length_append]
    omega
  failed row member some_ is := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact kept.failed row old some_ is
    · obtain ⟨old, there, named, was⟩ := failed some_ is
      exact named ▸ kept.failed old there (named ▸ some_) was

private theorem gone_unreachable (row : nd.Neighbour6) : ∀ item ∈ gone row, ∃ address, item = .Unreachable address := by
  unfold gone
  split <;> simp

/-- An entry goes on, or goes. -/
theorem step (kept : NoneEnds now a b) (ready : LinkReady b) (tested : Tested b now.val) (step : CacheStep now b c)
    (tells : TellsNone b c) : NoneEnds now a c := by
  have source := noSource_same tells.tests
  have retrans : c.nd.retrans_ms = b.nd.retrans_ms := by
    have := tells.tests; simp only [testParts, Prod.mk.injEq] at this; exact this.2.2.2.1
  have rows := (kept.rows.step ready step retrans).1
  cases step with
  | same cache queues =>
    rcases queues with queues | ⟨router, inside, over⟩
    · exact kept.same ready cache (queues tested) ⟨retrans, source⟩
    · exact absurd over (by simp [kept.lives router inside])
  | @row slot row new read write goes =>
    have member := List.mem_of_getElem? read
    have count := countP_set_slot (fun row => decide (row.address ≠ 0#u128 ∧ row.entry.reach = .Incomplete)) _ slot row new read
    cases goes with
    | stays named known since cold queues =>
      have asks := kept.asks row member
      obtain ⟨routers, told⟩ := queues.resolve_right asks ready
      refine kept.written rows write retrans routers told nofun ?_ (fun ⟨_, looks, out, _⟩ => ?_)
        fun some_ failed => ⟨row, member, named.symm, (cold failed).resolve_right asks⟩
      · rw [List.length_nil, Nat.zero_add]
        cases sourced : noSource b.nd with
        | true =>
          simp only [placesLeft, source, sourced, ↓reduceIte, write]
          simp only [named, known] at count
          omega
        | false =>
          exact places_mono routers sourced source fun _ _ lived => lived.set read write fun is live =>
            ⟨named.trans is, Bool.eq_false_iff.mpr fun failed =>
              ((cold failed).resolve_right asks).symm.trans live |> Bool.noConfusion⟩
      · have wait := ready.retrans
        simp only [ranOut, lasts, looks.1, since looks.2, retrans, Option.any_some, decide_eq_true_eq] at out
        omega
    | goes some_ empty why queues =>
      have none_ : new.address = 0#u128 := by rw [empty, no_neighbour6_eq]
      obtain ⟨routers, told⟩ := queues ready
      refine kept.written rows write retrans routers told (gone_unreachable row) ?_ (absurd none_ ·.1) (absurd none_)
      cases sourced : noSource b.nd with
      | true =>
        simp only [placesLeft, source, sourced, ↓reduceIte, write]
        simp only [none_, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte] at count
        unfold gone
        split_ifs at count ⊢ <;> simp_all [LooksUp] <;> omega
      | false =>
        have failed : row.failed = true := by
          rcases why with failed | ⟨out, probe, spent⟩ | none_
          · exact failed
          · exact absurd (kept.rows.probes row member some_ probe out) spent
          · exact absurd ((assigned_source_eq b.nd ready.own_len).symm.trans none_.source) (by simpa [noSource] using sourced)
        rw [gone_idle fun looks => absurd (failed.symm.trans looks.2) nofun, List.length_nil, Nat.zero_add]
        exact places_mono routers sourced source fun _ _ lived => lived.set read write fun _ live => by rw [failed] at live; cases live

/-- A lookup starts. -/
theorem takes {slot : Usize} (kept : NoneEnds now a b) (ready : LinkReady b) (takes : LookupTakes now b c address slot row new) :
    NoneEnds now a c := by
  have source := noSource_same takes.tells.tests
  have retrans : c.nd.retrans_ms = b.nd.retrans_ms := by
    have := takes.tells.tests; simp only [testParts, Prod.mk.injEq] at this; exact this.2.2.2.1
  have sourced : noSource b.nd = false := Bool.eq_false_iff.mpr fun none_ =>
    takes.source ((assigned_source_eq b.nd ready.own_len).trans (congrArg ok (of_decide_eq_true none_)))
  obtain ⟨routers, told⟩ := takes.queues ready
  have reach := takes.looks.1
  have some_ : new.address ≠ 0#u128 := takes.named ▸ takes.specified
  have rows := kept.rows.set takes.write (takes.distinct kept.rows.distinct) retrans (fun _ _ => reach)
    (fun _ probe => by rw [reach] at probe; cases probe) ready.retrans
  refine kept.written rows takes.write retrans routers told (gone_unreachable row) ?_ (fun ⟨_, looks, out, _⟩ => ?_)
    fun _ failed => by rw [takes.looks.2] at failed; cases failed
  swap
  · have wait := ready.retrans
    simp only [ranOut, lasts, reach, takes.since, retrans, Option.any_some, decide_eq_true_eq] at out
    omega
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
  have listed : nd.Nd.is_router Mem b.nd address = ok true := by
    cases (claim_of_effect Mem _ _ _ _).mp claimed with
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
    (tests : c.nd.retrans_ms = b.nd.retrans_ms ∧ noSource c.nd = noSource b.nd) : NoneEnds b.now a c := by
  cases step.cache kept.rows.distinct with
  | same cache queues => exact kept.same ready cache queues tests
  | steps steps => exact (kept.steps ready tested steps).2
  | lookup _ before takes =>
    obtain ⟨tells, kept⟩ := kept.steps ready tested before
    exact kept.takes (tells.kept.ready ready) takes

/-- It holds at a link that owes IP nothing, before its timer. -/
theorem of_early {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (early : now.val < a.due.val) (none_ : a.owed_up_len.val = 0) : NoneEnds now a a where
  rows := .of_early inv early
  asks row member := fun ⟨some_, looks, out, spent⟩ => by
    have fields := inv.cache_fields row member some_
    have idle : row.want_ns = .Nothing := by_contra fun owes => spent
      (by rw [max_multicast_solicit_eq]; exact (fields.want_ns_sent owes).1)
    have due := early.trans_le (inv.due_bound.2.2.1 row member some_).1
    rw [fields.deadline_eq looks.2] at due
    simp only [cacheDeadline, looks.1, idle] at due
    simp only [ranOut, lasts, looks.1, Option.any_some, decide_eq_true_eq] at out
    exact absurd (due.trans_le (activeAt_le _)) (by omega)
  lives router member := by
    by_cases some_ : router.address = 0#u128
    · simp [lifetimeOver, some_]
    have due := early.trans_le (inv.due_bound.2.2.2 router member some_)
    rw [(inv.routers_fields router member some_).2] at due
    have over := due.trans_le (activeAt_le _)
    simp only [lifetimeOver, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inr (by omega)
  told := by simp [toldUp, none_, ringElems_zero]
  few := by simpa [toldUp, none_, ringElems_zero] using placesLeft_le a.nd
  failed row member _ is := ⟨row, member, rfl, is⟩

end NoneEnds

end LinkLayerTop
