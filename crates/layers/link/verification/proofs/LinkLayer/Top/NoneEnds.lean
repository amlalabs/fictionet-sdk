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

/-- The lookup `row` goes on at `now`: its time runs, or it has a solicitation to send. -/
structure GoesOn (b : lm.State) (now : U64) (row : nd.Neighbour6) : Prop where
  runs : row.want_ns = .Nothing → ranOut b.nd now row = false
  sendable : ¬ Unsendable b now row

theorem GoesOn.of_same (on : GoesOn b now row) (looks : LooksUp row) (retrans : c.nd.retrans_ms = b.nd.retrans_ms)
    (unsendable : Unsendable c now row → Unsendable b now row) : GoesOn c now row where
  runs none_ := by simpa only [ranOut, lasts, looks.1, retrans] using on.runs none_
  sendable ends := on.sendable (unsendable ends)

/-- From `a` to `b` no lookup of an IPv6 address failed, and at `now` no wait of `b` is over. -/
structure NoneEnds (now : U64) (a b : lm.State) : Prop where
  rows : RowsRest now b
  asks : ∀ row ∈ b.nd.cache.val, ¬ Spent b.nd now row
  waits : ∀ row ∈ b.nd.cache.val, row.address ≠ 0#u128 → LooksUp row → GoesOn b now row
  lives : ∀ router ∈ b.nd.routers.val, lifetimeOver now router = false
  told : ∀ item ∈ toldUp b, ∃ address, item = .GivenUp address
  few : (toldUp b).length + placesLeft b.nd ≤ 2
  failed : ∀ row ∈ b.nd.cache.val, row.address ≠ 0#u128 → row.failed = true →
    ∃ old ∈ a.nd.cache.val, old.address = row.address ∧ old.failed = true

namespace NoneEnds

private theorem unspent (retrans : c.nd.retrans_ms = b.nd.retrans_ms) (spent : Spent c.nd now row) : Spent b.nd now row := by
  obtain ⟨some_, looks, out, last⟩ := spent
  exact ⟨some_, looks, by simpa only [ranOut, lasts, looks.1, retrans] using out, last⟩

/-- A step that leaves the cache and queues nothing. -/
theorem same (kept : NoneEnds now a b) (ready : LinkReady b) (cache : c.nd.cache = b.nd.cache) (queues : Queues b c [])
    (tests : c.nd.retrans_ms = b.nd.retrans_ms ∧ noSource c.nd = noSource b.nd ∧
      (∀ row, Unsendable c now row → Unsendable b now row) ∧
      (nd.Nd.has_tentative lm.mem b.nd = ok false → nd.Nd.has_tentative lm.mem c.nd = ok false)) :
    NoneEnds now a c := by
  obtain ⟨routers, told⟩ := queues ready
  obtain ⟨retrans, source, uns, unt⟩ := tests
  rw [List.append_nil] at told
  refine ⟨kept.rows.same cache retrans uns unt, fun row member spent => kept.asks row (cache ▸ member) (unspent retrans spent),
    fun row member some_ looks => (kept.waits row (cache ▸ member) some_ looks).of_same looks retrans (uns row),
    routers ▸ kept.lives, by rw [told]; exact kept.told, ?_, cache ▸ kept.failed⟩
  rw [told]
  exact (Nat.add_le_add_left (places_mono routers source fun _ _ _ lived => by unfold Lives; rwa [cache]) _).trans kept.few

private theorem retrans_same (tells : TellsNone b c) : c.nd.retrans_ms = b.nd.retrans_ms := by
  have := tells.tests
  simp only [testParts, Prod.mk.injEq] at this
  exact this.2.2.2.1

/-- The time of a lookup that starts now runs. -/
private theorem runs_anew (ready : LinkReady b) (tells : TellsNone b c) (since : new.failed = false → new.since = now)
    (looks : LooksUp new) : ranOut c.nd now new = false := by
  have wait := ready.retrans
  simp only [ranOut, lasts, looks.1, since looks.2, retrans_same tells, Option.any_some, decide_eq_false_iff_not]
  omega

/-- One entry written. -/
private theorem written (kept : NoneEnds now a b) (rows : RowsRest now c)
    (write : c.nd.cache.val = b.nd.cache.val.set slot new) (tells : TellsNone b c)
    (routers : c.nd.routers = b.nd.routers) {more : List OwedUp} (told : toldUp c = toldUp b ++ more)
    (given_up : ∀ item ∈ more, ∃ address, item = .GivenUp address)
    (few : more.length + placesLeft c.nd ≤ placesLeft b.nd)
    (on : new.address ≠ 0#u128 → LooksUp new → ranOut c.nd now new = false ∧ ¬ Unsendable c now new)
    (failed : new.address ≠ 0#u128 → new.failed = true → ∃ old ∈ b.nd.cache.val, old.address = new.address ∧ old.failed = true) :
    NoneEnds now a c where
  rows := rows
  asks row member spent := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact kept.asks row old (unspent (retrans_same tells) spent)
    · exact Bool.false_ne_true ((on spent.1 spent.2.1).1.symm.trans spent.2.2.1)
  waits row member some_ looks := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact (kept.waits row old some_ looks).of_same looks (retrans_same tells) (fun e => by
        have parts := tells.tests; simp only [testParts, Prod.mk.injEq] at parts
        exact e.of_same parts.2.1.symm parts.2.2.1.symm parts.2.2.2.1.symm)
    · exact ⟨fun _ => (on some_ looks).1, (on some_ looks).2⟩
  lives := routers ▸ kept.lives
  told item owed := (List.mem_append.mp (told ▸ owed)).elim (kept.told item) (given_up item)
  few := by
    have := kept.few
    rw [told, List.length_append]
    omega
  failed row member some_ is := by
    rcases List.mem_or_eq_of_mem_set (write ▸ member) with old | rfl
    · exact kept.failed row old some_ is
    · obtain ⟨old, there, named, was⟩ := failed some_ is
      exact named ▸ kept.failed old there (named ▸ some_) was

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
        ⟨retrans, source, fun _ e => e.of_same own.symm len.symm retrans.symm,
          fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using h⟩
    · exact absurd over (by simp [kept.lives router inside])
  | @row slot row new read write goes =>
    have member := List.mem_of_getElem? read
    cases goes with
    | stays named known since cold turns base queues =>
      have cold failed := (cold failed).resolve_right (kept.asks row member)
      obtain ⟨routers, told⟩ := queues.resolve_right (kept.asks row member) ready
      refine kept.written rows write tells routers told nofun ?_
        (fun some_ looks => ⟨runs_anew ready tells since looks, fun ends => ?_⟩)
        fun _ failed => ⟨row, member, named.symm, cold failed⟩
      · rw [List.length_nil, Nat.zero_add]
        exact places_mono routers source fun _ _ _ lived => lived.set read write fun is live =>
          ⟨named.trans is, Bool.eq_false_iff.mpr fun failed => Bool.false_ne_true (live.symm.trans (cold failed))⟩
      · obtain ⟨looked, out, spaced⟩ := turns ends.wants looks.2 (known.mpr looks.1)
        have on := kept.waits row member (named ▸ some_) looked
        have hrow_wants : row.want_ns ≠ .Nothing := fun rests => Bool.false_ne_true ((on.runs rests).symm.trans out)
        have hsrc_b : nd.Nd.assigned_source lm.mem b.nd = ok 0#u128 := by
          simpa only [nd.Nd.assigned_source, nd.Nd.owned, own, len] using ends.source
        have hsp_b : discovery.Link.ns_ready lm.mem b row.ns_spaced_from now = ok true := by
          simpa only [discovery.Link.ns_ready, spaced, retrans] using ends.spaced
        rcases ends.due with untested | ⟨ht, elapsed⟩
        · exact on.sendable ⟨hrow_wants, hsrc_b, hsp_b,
            .inl (by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using untested)⟩
        · have hwait_pos : 0 < unsendableWaitVal c.nd.retrans_ms.val := by
            unfold unsendableWaitVal
            have := ready.retrans
            have hu : 0 < U64.max := by simp [U64.max, U64.numBits]
            rw [retrans]; omega
          rcases base ends.wants looks.2 with h0 | ⟨hsent, hsp, -, -⟩
          · have hbase : unsendableBaseVal new = now.val := by
              unfold unsendableBaseVal; simp [h0, since looks.2]
            omega
          · by_cases hs0 : new.sent = 0#u8
            · have hbase : unsendableBaseVal new = now.val := by
                unfold unsendableBaseVal; simp [hs0, since looks.2]
              omega
            · have hpos_new : 0 < new.sent.val := by
                have : new.sent.val ≠ 0 := fun h => hs0 (UScalar.eq_of_val_eq h); omega
              have hpos_row : 0 < row.sent.val := by rw [← hsent]; exact hpos_new
              cases hnsf : row.ns_spaced_from with
              | Never =>
                have hbase : unsendableBaseVal new = now.val := by
                  unfold unsendableBaseVal; simp [hpos_new, hsp, hnsf, since looks.2]
                omega
              | At t0 =>
                have hbase_eq : unsendableBaseVal row = unsendableBaseVal new := by
                  unfold unsendableBaseVal; simp [hpos_new, hpos_row, hsp, hnsf]
                exact on.sendable ⟨hrow_wants, hsrc_b, hsp_b,
                  .inr ⟨by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using ht, by
                    rw [hbase_eq, ← retrans]; exact elapsed⟩⟩
    | goes some_ empty why queues =>
      have none_ : new.address = 0#u128 := by rw [empty, no_neighbour6_eq]
      have idle : ¬ LooksUp row := fun looks => by
        rcases why with failed | ⟨_, probe, _⟩ | ends
        · exact Bool.false_ne_true (looks.2.symm.trans failed)
        · exact nomatch looks.1.symm.trans probe
        · exact (kept.waits row member some_ looks).sendable ends
      have ⟨routers, told⟩ : c.nd.routers = b.nd.routers ∧ toldUp c = toldUp b ++ [] := by
        rcases queues with queues | queues
        · obtain ⟨r, t⟩ := queues ready; rw [gone_idle idle] at t; exact ⟨r, t⟩
        · obtain ⟨r, t⟩ := queues ready; rw [goneNoSource_idle idle] at t; exact ⟨r, t⟩
      refine kept.written rows write tells routers told nofun ?_ (absurd none_) (absurd none_)
      rw [List.length_nil, Nat.zero_add]
      refine places_mono routers source fun sourced _ _ lived => lived.set read write fun _ live => ?_
      rcases why with failed | ⟨out, probe, spent⟩ | ends
      · exact absurd (live.symm.trans failed) Bool.false_ne_true
      · exact absurd (kept.rows.probes row member some_ probe out) spent
      · exact absurd (Library.ok_inj ((assigned_source_eq b.nd ready.own_len).symm.trans ends.source))
          (of_decide_eq_false sourced)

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
  have rows := kept.rows.set takes.write (takes.distinct kept.rows.distinct) parts.2.2.2.1
    (fun _ e => e.of_same parts.2.1.symm parts.2.2.1.symm parts.2.2.2.1.symm)
    (fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, parts.2.1, parts.2.2.1] using h)
    (fun _ _ => takes.looks.1) (fun _ probe => nomatch takes.looks.1.symm.trans probe)
    (fun _ notInc => absurd takes.looks.1 notInc) ready.retrans
  refine kept.written rows takes.write takes.tells routers told (gone_given_up row) ?_
    (fun _ looks => ⟨runs_anew ready takes.tells (fun _ => takes.since) looks, fun ends =>
      takes.source (by simpa only [nd.Nd.assigned_source, nd.Nd.owned, parts.2.1, parts.2.2.1] using ends.source)⟩)
    fun _ failed => absurd (takes.looks.2.symm.trans failed) Bool.false_ne_true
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
    (tests : c.nd.retrans_ms = b.nd.retrans_ms ∧ noSource c.nd = noSource b.nd ∧
      (∀ row, Unsendable c b.now row → Unsendable b b.now row) ∧
      (nd.Nd.has_tentative lm.mem b.nd = ok false → nd.Nd.has_tentative lm.mem c.nd = ok false)) :
    NoneEnds b.now a c := by
  cases step.cache kept.rows.distinct with
  | same cache queues => exact kept.same ready cache queues tests
  | steps steps => exact (kept.steps ready tested steps).2
  | lookup _ before takes =>
    obtain ⟨tells, kept⟩ := kept.steps ready tested before
    exact kept.takes (tells.kept.ready ready) takes

/-- Before Link's timer the time of a lookup that has nothing to send runs. -/
private theorem runs_early {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (early : now.val < a.due.val) (member : row ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) (looks : LooksUp row)
    (idle : row.want_ns = .Nothing) : ranOut a.nd now row = false := by
  have due := early.trans_le (inv.due_bound.2.2.1 row member some_).1
  rw [(inv.cache_fields row member some_).deadline_eq looks.2] at due
  simp only [cacheDeadline, looks.1, idle] at due
  simp only [ranOut, lasts, looks.1, Option.any_some, decide_eq_false_iff_not, not_le]
  exact due.trans_le (activeAt_le _)

/-- It holds at a link that owes IP nothing, where no lookup is over and no router's lifetime is. -/
private theorem of_rest {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (none_ : a.owed_up_len.val = 0) (rows : RowsRest now a)
    (waits : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → LooksUp row → GoesOn a now row)
    (lives : ∀ router ∈ a.nd.routers.val, router.address ≠ 0#u128 → now.val < router.since.val + router.lifetime_ms.val) :
    NoneEnds now a a where
  rows := rows
  asks row member spent := by
    have fields := inv.cache_fields row member spent.1
    have idle : row.want_ns = .Nothing := by_contra fun owes => spent.2.2.2
      (by rw [max_multicast_solicit_eq]; exact (fields.want_ns_sent owes).1)
    exact Bool.false_ne_true (((waits row member spent.1 spent.2.1).runs idle).symm.trans spent.2.2.1)
  waits := waits
  lives router member := by
    by_cases some_ : router.address = 0#u128
    · simp [lifetimeOver, some_]
    · simp only [lifetimeOver, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr (not_le.mpr (lives router member some_))
  told := by simp [toldUp, none_, ringElems_zero]
  few := by simpa [toldUp, none_, ringElems_zero] using placesLeft_le a.nd
  failed row member _ is := ⟨row, member, rfl, is⟩

/-- It holds at a link that owes IP nothing, before its timer. -/
theorem of_early {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (early : now.val < a.due.val) (none_ : a.owed_up_len.val = 0) : NoneEnds now a a :=
  .of_rest inv none_ (.of_early inv early)
    (fun row member some_ looks => ⟨runs_early inv early member some_ looks, not_unsendable_of_early inv early member some_⟩)
    fun router member some_ => by
      have due := early.trans_le (inv.due_bound.2.2.2 router member some_)
      rw [(inv.routers_fields router member some_).2] at due
      exact due.trans_le (activeAt_le _)

/-- It holds after the timers ran, at a link that owes IP nothing. -/
theorem of_timers {c : _root_.Link.Calls.Config} {s : lm.State} {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (post : LinkLayerNdBridge.TimersQuiescentFullPost c s q a es q') (none_ : a.owed_up_len.val = 0) (rows : RowsRest a.now a) :
    NoneEnds a.now a a := by
  have room : a.owed_up_len.val < a.owed_up.val.length := none_ ▸ Nat.zero_lt_of_lt post.inv.owed_up_start_lt
  refine .of_rest post.inv none_ rows (fun row member some_ looks => ⟨fun idle => ?_, fun ends =>
    post.goes_on row member some_ ⟨ends, fun _ _ => room⟩⟩) post.quiescent.2.2
  have runs := (post.quiescent.2.1 row member some_ looks.2 idle).2.2 (.inl ⟨looks.1, .inr room⟩)
  simpa only [ranOut, lasts, looks.1, Option.any_some, decide_eq_false_iff_not, not_le] using runs

end NoneEnds

end LinkLayerTop
