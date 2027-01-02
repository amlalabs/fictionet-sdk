import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Effect.Discovery.Sending6
import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Lemmas.Nd.Owned
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Step.Driven.Notices.Lookup
import LinkLayer.Step.Driven.Notices.Neighbour
import LinkLayer.Step.Driven.Notices.OwnRow
import LinkLayer.Top.TestsRest

/-! # Link still asks for an IPv6 hop

`WaitsUntil6 link address t`: a frame to `address` that Link refused is one it would refuse again up to `t`. The entry of
`address` is looked up, or no address of the host is assigned to ask from, or no entry of the Neighbor Cache gives its
place to a lookup, or Link has queued for IP that `address` is unreachable. The timers and the sends keep it
(`waitsUntil6Keeper`): up to `t` no test of an address and no wait of another entry ends. Once the clock is past `t`,
nothing is said. `StillAsks6` is what is left of it where Link may owe IP any notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U128} {now t : U64} {slot : Nat} {old row : nd.Neighbour6}

/-- The entry of `address` is looked up. -/
def RowOpen6 (link : lm.State) (address : U128) : Prop :=
  address ≠ 0#u128 ∧ ∃ row ∈ link.nd.cache.val, LooksUp row ∧ row.address = address

/-- Up to `t`, `row` keeps its place from a lookup of `address`: it is looked up itself, or a router of the list, and no
wait of its for an answer runs out before its last solicitation. -/
structure KeepsPlace (n : lm.NdState) (t : U64) (address : U128) (row : nd.Neighbour6) : Prop where
  specified : row.address ≠ 0#u128
  other : row.address ≠ address
  live : row.failed = false
  keeps : row.entry.reach = .Incomplete ∨ Listed n row.address
  lookup : row.entry.reach = .Incomplete → ranOut n t row = false ∨ row.sent < nd.MAX_MULTICAST_SOLICIT
  probe : row.entry.reach = .Probe → ranOut n t row = false ∨ row.sent < nd.MAX_UNICAST_SOLICIT

/-- Up to `t` every entry of the Neighbor Cache keeps its place from a lookup of `address`, and no router leaves the list.
A wait for an answer that starts now is longer. -/
structure NoPlace6 (link : lm.State) (t : U64) (address : U128) : Prop where
  rows : ∀ row ∈ link.nd.cache.val, KeepsPlace link.nd t address row
  unlisted : ¬ Listed link.nd address
  routers : ∀ router ∈ link.nd.routers.val, lifetimeOver t router = false
  soon : t.val < link.now.val + link.nd.retrans_ms.val
  width : link.nd.own_len.val ≤ 4
  source : noSource link.nd = false
  used : ∀ o ∈ link.nd.own.val.take link.nd.own_len.val, o.address ≠ 0#u128

theorem NoPlace6.kept (none_ : NoPlace6 a t address) (clock : a.now.val ≤ b.now.val) (routers : b.nd.routers = a.nd.routers)
    (retrans : b.nd.retrans_ms = a.nd.retrans_ms) (own : b.nd.own_len = a.nd.own_len)
    (rows : ∀ row ∈ b.nd.cache.val, row ∈ a.nd.cache.val ∨ KeepsPlace a.nd t address row)
    (source : noSource b.nd = false)
    (used : ∀ o ∈ b.nd.own.val.take b.nd.own_len.val, o.address ≠ 0#u128) :
    NoPlace6 b t address := by
  have listed x : Listed b.nd x ↔ Listed a.nd x := by unfold Listed; rw [routers]
  refine ⟨fun row member => ?_, (listed _).not.mpr none_.unlisted, routers ▸ none_.routers, ?_, own ▸ none_.width,
    source, used⟩
  · have row := (rows row member).elim (none_.rows row) id
    exact { row with
      keeps := row.keeps.imp_right (listed _).mpr
      lookup := fun is => (row.lookup is).imp_left fun runs => by simpa only [ranOut, lasts, is, retrans] using runs
      probe := fun is => (row.probe is).imp_left fun runs => by simpa only [ranOut, lasts, is, retrans] using runs }
  · rw [retrans]; exact none_.soon.trans_le (Nat.add_le_add_right clock _)

/-- An entry whose timer starts anew keeps its place. -/
theorem NoPlace6.restarted (none_ : NoPlace6 a t address) (read : a.nd.cache.val[slot]? = some old)
    (named : row.address = old.address) (live : row.failed = false) (since : row.since = a.now)
    (known : old.entry.reach = .Incomplete ↔ row.entry.reach = .Incomplete) : KeepsPlace a.nd t address row := by
  have before := none_.rows old (List.mem_of_getElem? read)
  have := none_.soon
  exact ⟨named ▸ before.specified, named ▸ before.other, live, named ▸ before.keeps.imp_left known.mp,
    fun is => .inl (by simp [ranOut, lasts, is, since, this]), fun is => .inl (by simp [ranOut, lasts, is, since, this])⟩

private theorem ranOut_later {n : lm.NdState} (le : now.val ≤ t.val) (out : ranOut n now row = true) : ranOut n t row = true := by
  unfold ranOut at *
  cases time : lasts n row.entry.reach with
  | none => simp [time] at out
  | some => simp only [time, Option.any_some, decide_eq_true_eq] at *; omega

/-- Up to `t` no address of the host is assigned to ask from: the tests that run end later, and so does one that starts. -/
structure NoSource6 (link : lm.State) (t : U64) : Prop where
  source : noSource link.nd = true
  tested : Tested link t.val
  soon : ∀ i < link.nd.own_len.val, ∀ own, link.nd.own.val[i]? = some own → own.state = .Tentative →
    t.val < link.now.val + link.nd.retrans_ms.val

theorem NoSource6.same (none_ : NoSource6 a t) (tests : testParts b = testParts a) : NoSource6 b t := by
  simp only [testParts, Prod.mk.injEq] at tests
  obtain ⟨clock, rows, count, retrans, -⟩ := tests
  refine ⟨?_, ?_, ?_⟩
  · unfold noSource; rw [rows, count]; exact none_.source
  · unfold Tested; rw [rows, count, retrans]; exact none_.tested
  · rw [rows, count, retrans, clock]; exact none_.soon

/-- An address has one entry, and up to `t` Link has no answer for a frame to `address`, or has queued for IP that there is
none. -/
structure WaitsUntil6 (link : lm.State) (address : U128) (t : U64) : Prop where
  distinct : CacheNodup link
  ready : LinkReady link
  waits : link.now.val ≤ t.val →
    FailureOwed link address ∨ RowOpen6 link address ∨ NoSource6 link t ∨ NoPlace6 link t address

/-- Link waits, and its clock is at `now`. -/
structure WaitsAt (now : U64) (link : lm.State) (address : U128) (t : U64) : Prop where
  distinct : CacheNodup link
  ready : LinkReady link
  clock : link.now = now
  waits : now.val ≤ t.val →
    FailureOwed link address ∨ RowOpen6 link address ∨ NoSource6 link t ∨ NoPlace6 link t address

theorem WaitsAt.until (held : WaitsAt now a address t) : WaitsUntil6 a address t :=
  ⟨held.distinct, held.ready, held.clock ▸ held.waits⟩

theorem WaitsUntil6.at_ (held : WaitsUntil6 a address t) : WaitsAt a.now a address t :=
  ⟨held.distinct, held.ready, rfl, held.waits⟩

namespace WaitsAt

/-- A step that leaves the entries. -/
theorem kept (held : WaitsAt now a address t) (tells : TellsNone a b) (cache : b.nd.cache = a.nd.cache)
    (place : now.val ≤ t.val → NoPlace6 a t address → NoPlace6 b t address) : WaitsAt now b address t where
  distinct := by unfold CacheNodup; rw [cache]; exact held.distinct
  ready := tells.kept.ready held.ready
  clock := tells.kept.clock.trans held.clock
  waits le := by
    unfold RowOpen6
    rw [cache]
    exact (held.waits le).imp (tells.failure held.ready) (.imp_right (.imp (·.same tells.tests) (place le)))

/-- One that leaves the routers too. -/
theorem unread (held : WaitsAt now a address t) (tells : TellsNone a b) (cache : b.nd.cache = a.nd.cache)
    (routers : b.nd.routers = a.nd.routers) : WaitsAt now b address t := by
  have tests := tells.tests
  simp only [testParts, Prod.mk.injEq] at tests
  exact held.kept tells cache fun _ none_ => none_.kept tests.1.symm.le routers tests.2.2.2.1 tests.2.2.1
    (fun _ => .inl ∘ (cache ▸ ·))
    (by unfold noSource; rw [tests.2.1, tests.2.2.1]; exact none_.source)
    (by rw [tests.2.1, tests.2.2.1]; exact none_.used)

/-- A step that leaves Neighbor Discovery, and what is queued. -/
theorem of_nd (held : WaitsAt now a address t) (nd : b.nd = a.nd) (ready : LinkReady b) (clock : b.now = a.now)
    (told : ∀ item ∈ toldUp a, item ∈ toldUp b) : WaitsAt now b address t where
  distinct := by unfold CacheNodup; rw [nd]; exact held.distinct
  ready := ready
  clock := clock.trans held.clock
  waits le := by
    unfold RowOpen6
    rw [nd]
    exact (held.waits le).imp (.mono told) (.imp_right (.imp (·.same (by simp only [testParts, nd, clock]))
      (fun none_ => none_.kept clock.symm.le (by rw [nd]) (by rw [nd]) (by rw [nd])
        (fun _ => .inl ∘ (nd ▸ ·)) (by rw [nd]; exact none_.source) (by rw [nd]; exact none_.used))))

/-- A step of ARP writes neither. -/
theorem of_arp (held : WaitsAt now a address t) (nd : b.nd = a.nd := by exact rfl)
    (parts : readyParts b = readyParts a := by exact rfl) (clock : b.now = a.now := by exact rfl)
    (queue : b.owed_up = a.owed_up := by exact rfl) : WaitsAt now b address t :=
  held.of_nd nd (held.ready.unread parts) clock fun _ told => by
    simp only [readyParts, Prod.mk.injEq, tablePlaces] at parts
    simpa only [toldUp, queue, parts] using told

theorem of_arp_keeps {changed : List LinkRecord.Part} (held : WaitsAt now a address t)
    (keeps : LinkRecord.Keeps changed a b) (nd : b.nd = a.nd)
    (places : tablePlaces b = tablePlaces a := by exact rfl)
    (apart : ∀ part ∈ [LinkRecord.Part.now, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .upwardNotices],
      part ∉ changed := by decide) : WaitsAt now b address t :=
  held.of_arp nd (by simp only [readyParts, nd, keeps.owed_start (apart _ (by decide)), keeps.owed_len (apart _ (by decide)),
      keeps.owed_up_start (apart _ (by decide)), keeps.owed_up_len (apart _ (by decide)),
      keeps.upward_notices (apart _ (by decide)), places])
    (keeps.now (apart _ (by decide))) (keeps.owed_up (apart _ (by decide)))

/-- One that writes no part that is read. -/
theorem unread_keeps {changed : List LinkRecord.Part} (held : WaitsAt now a address t) (kept : StepKept a b)
    (keeps : LinkRecord.Keeps changed a b)
    (apart : ∀ part ∈ [LinkRecord.Part.ndCache, .ndRouters, .now, .ndOwn, .ndOwnLen, .ndRetransMs, .ndDadTransmits, .ndLinkMtu,
      .ndReachableMs, .owedUp, .owedUpStart, .owedUpLen], part ∉ changed := by decide) : WaitsAt now b address t :=
  held.unread (.of_keeps kept keeps fun part here => apart part (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here)))
    (keeps.nd_cache (apart _ (by decide))) (keeps.nd_routers (apart _ (by decide)))

/-- One address of the host written, that is assigned only if it was, and whose test ends later. -/
theorem own_written {i : Nat} {own new : nd.Own} (held : WaitsAt now a address t) (kept : StepKept a b)
    (keeps : LinkRecord.Keeps [.ndOwn, .due] a b) (read : a.nd.own.val[i]? = some own)
    (write : b.nd.own.val = a.nd.own.val.set i new) (state : new.state = own.state) (named : new.address = own.address)
    (anycast : new.anycast = own.anycast)
    (test : t.val < a.now.val + a.nd.retrans_ms.val → (own.dad.sent.val = 1 → t.val < own.last.val + a.nd.retrans_ms.val) →
      new.dad.sent.val = 1 → t.val < new.last.val + a.nd.retrans_ms.val) : WaitsAt now b address t where
  distinct := by unfold CacheNodup; rw [keeps.nd_cache]; exact held.distinct
  ready := kept.ready held.ready
  clock := keeps.now.trans held.clock
  waits le := by
    unfold RowOpen6
    rw [keeps.nd_cache]
    refine (held.waits le).imp (.mono fun _ told => by rwa [told_of_keeps keeps]) (.imp_right (.imp (fun none_ => ?_)
      (fun none_ => none_.kept keeps.now.symm.le keeps.nd_routers keeps.nd_retrans_ms keeps.nd_own_len
        (fun _ => .inl ∘ (keeps.nd_cache ▸ ·))
        (own_row_source read write state named anycast keeps ▸ none_.source)
        (fun o ho => by
          rw [keeps.nd_own_len, write, List.take_set] at ho
          rcases List.mem_or_eq_of_mem_set ho with hm | rfl
          · exact none_.used o hm
          · by_cases hi : i < a.nd.own_len.val
            · exact named ▸ none_.used own (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact read))
            · rw [List.set_eq_of_length_le (by simp; omega)] at ho
              exact none_.used o ho))))
    have rows {j row} (there : b.nd.own.val[j]? = some row) :
        i = j ∧ row = new ∨ a.nd.own.val[j]? = some row := by
      rw [write] at there
      by_cases this : i = j
      · subst this
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at there
        exact .inl ⟨rfl, there.symm⟩
      · exact .inr ((List.getElem?_set_ne this).symm.trans there)
    refine ⟨own_row_source read write state named anycast keeps ▸ none_.source, fun j inside row there tentative => ?_,
      fun j inside row there tentative => ?_⟩ <;> rw [keeps.nd_own_len] at inside <;> rw [keeps.nd_retrans_ms]
    · rcases rows there with ⟨rfl, rfl⟩ | there
      · rw [state] at tentative
        exact test (none_.soon _ inside _ read tentative) (none_.tested _ inside _ read tentative)
      · exact none_.tested _ inside _ there tentative
    · rw [keeps.now]
      rcases rows there with ⟨rfl, rfl⟩ | there
      · exact none_.soon _ inside _ read (state ▸ tentative)
      · exact none_.soon _ inside _ there tentative

/-- One entry written: one that is looked up still is, for its address, or its failure is queued. -/
theorem written (held : WaitsAt now a address t) (tells : TellsNone a b) (read : a.nd.cache.val[slot]? = some old)
    (write : b.nd.cache.val = a.nd.cache.val.set slot row) (routers : b.nd.routers = a.nd.routers) (distinct : CacheNodup b)
    (goes_on : old.address ≠ 0#u128 → LooksUp old → FailureOwed b old.address ∨ LooksUp row ∧ row.address = old.address)
    (place : now.val ≤ t.val → NoPlace6 a t address → NoSource6 a t ∨ KeepsPlace a.nd t address row) :
    WaitsAt now b address t := by
  refine ⟨distinct, tells.kept.ready held.ready, tells.kept.clock.trans held.clock, fun le => ?_⟩
  rcases held.waits le with owed | ⟨some_, other, member, looks, named⟩ | none_ | none_
  · exact .inl (tells.failure held.ready owed)
  · obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
    have there : a.nd.cache.val[j]? = some other := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
    by_cases this : slot = j
    · subst this
      obtain rfl := Option.some.inj (there.symm.trans read)
      exact (goes_on (named ▸ some_) looks).imp (named ▸ ·) fun ⟨looks, same⟩ =>
        .inl ⟨some_, row, by rw [write]; exact List.mem_set inside row, looks, same.trans named⟩
    · exact .inr (.inl ⟨some_, other, List.mem_of_getElem? (by rw [write]; exact (List.getElem?_set_ne this).trans there), looks, named⟩)
  · exact .inr (.inr (.inl (none_.same tells.tests)))
  · refine .inr (.inr ((place le none_).imp (·.same tells.tests) fun keeps => ?_))
    have tests := tells.tests
    simp only [testParts, Prod.mk.injEq] at tests
    refine none_.kept tests.1.symm.le routers tests.2.2.2.1 tests.2.2.1 (fun x member => ?_)
      (by unfold noSource; rw [tests.2.1, tests.2.2.1]; exact none_.source)
      (by rw [tests.2.1, tests.2.2.1]; exact none_.used)
    rw [write] at member
    exact (List.mem_or_eq_of_mem_set member).imp_right (by rintro rfl; exact keeps)

/-- A step of the state machine for an entry that no message came for. -/
theorem row_step (held : WaitsAt now a address t) (tells : TellsNone a b) (read : a.nd.cache.val[slot]? = some row)
    (some_ : row.address ≠ 0#u128) (step : RowStep a now slot row b) : WaitsAt now b address t := by
  cases step with
  | same is => exact is ▸ held
  | fails looks out spent run =>
    rcases FailureOwed.of_failed held.ready run with rfl | owed
    · exact held
    rcases fail_resolution6_steps held.distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl some_ run with
      rfl | ⟨s1, s2, mid, deadline, queue, drop, marked, write, pass⟩
    · exact held
    have same : s2.nd = a.nd := (drop_owed_na_to_keeps_parts lm.mem drop).nd.trans (queue_up_keeps_parts lm.mem queue).nd
    rw [same, ← (pass_router_keeps_parts lm.mem pass).nd_cache] at write
    refine held.written tells read write
      (((pass_router_keeps_parts lm.mem pass).nd_routers.trans marked.nd_routers).trans (congrArg (·.routers) same))
      (cacheNodup_set_same_addr held.distinct read write rfl) (fun _ _ => .inl owed) fun le none_ => ?_
    exact absurd (((none_.rows row (List.mem_of_getElem? read)).lookup looks.1).resolve_right spent)
      (by simp [ranOut_later le out])
  | forgets w idle over =>
    refine held.written tells w.read w.write w.kept.nd_routers (cacheNodup_set_zero held.distinct w.write)
      (fun _ looks => absurd looks idle) fun le none_ => ?_
    have row := none_.rows row (List.mem_of_getElem? read)
    obtain ⟨out, probes, spent⟩ := over.resolve_left (by simp [row.live])
    exact absurd ((row.probe probes).resolve_right spent) (by simp [ranOut_later le out])
  | restarts w named live since known _ _ =>
    exact held.written tells w.read w.write w.kept.nd_routers
      (cacheNodup_set_same_addr held.distinct w.read w.write named) (fun _ looks => .inr ⟨⟨known.mp looks.1, live⟩, named⟩)
      fun _ none_ => .inr (none_.restarted read named live (since.trans held.clock.symm) known)

theorem neighbour_timer (held : WaitsAt now a address t) (read : a.nd.cache.val[slot]? = some row)
    (some_ : row.address ≠ 0#u128) (run : discovery.Link.neighbour_timer lm.mem a now row = ok b) :
    WaitsAt now b address t :=
  held.row_step (TellsNone.neighbour_timer run) read some_ (neighbour_timer_held held.distinct read some_ run)

private theorem sourceIn_set_ne_zero {l : List nd.Own} {k : Nat} {old new : nd.Own}
    (read : l[k]? = some old) (unassigned : isAssigned old = false) (named : new.address = old.address)
    (used : ∀ o ∈ l, o.address ≠ 0#u128) (has : sourceIn l ≠ 0#u128) :
    sourceIn (l.set k new) ≠ 0#u128 := by
  induction l generalizing k with
  | nil => cases read
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at read
      subst read
      simp only [List.set_cons_zero, sourceIn, List.find?_cons] at has ⊢
      rw [unassigned] at has
      cases isAssigned new
      · exact has
      · simpa [named] using used x (List.mem_cons_self ..)
    | succ k =>
      simp only [List.getElem?_cons_succ] at read
      simp only [List.set_cons_succ, sourceIn, List.find?_cons] at has ⊢
      cases hix : isAssigned x
      · rw [hix] at has
        exact ih read (fun o ho => used o (List.mem_cons_of_mem _ ho)) has
      · rw [hix] at has
        exact has

/-- A lookup that no address can ask for ends with its notice. -/
theorem unsendable {place : Usize} (held : WaitsAt now a address t)
    (run : discovery.Link.unsendable6 lm.mem a now place = ok b) : WaitsAt now b address t := by
  have tells := TellsNone.unsendable6 run
  obtain ⟨row, read, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact held
  | @ends told _ unsendable giveUp forget =>
    have same : told.nd = a.nd := (no_source_place_fields giveUp).2.1
    obtain ⟨_, -, emptied, kept⟩ := forget6_fields forget
    rw [same] at emptied
    refine held.written tells read emptied (kept.nd_routers.trans (congrArg (·.routers) same))
      (cacheNodup_set_zero held.distinct emptied) (fun _ looks => .inl ?_) fun _ none_ => by
        have hns : noSource a.nd = true :=
          decide_eq_true (Library.ok_inj ((assigned_source_eq a.nd none_.width).symm.trans unsendable.source))
        exact absurd (hns.symm.trans none_.source) (by decide)
    exact (TellsNone.forget6 forget).failure ((TellsNone.no_source_place giveUp).kept.ready held.ready)
      (.of_no_source held.ready looks giveUp)

theorem timers (held : WaitsAt now a address t) (run : discovery.Link.timers lm.mem a now = ok b) : WaitsAt now b address t := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact held
  | @tail timed next _ step before =>
    cases step with
    | @dad at_ own _ inside read tentative run =>
      have ready := (dad_timer_step_kept run).ready before.ready
      cases (dad_timer_effect read).mp run with
      | waits => exact before
      | ends test owe =>
        have queue := (owe_up_run lm.mem).mp owe
        have qkeeps := queue_up_keeps_parts lm.mem queue
        have kept : LinkRecord.Keeps _ timed next := .trans (cs₁ := [.ndOwn, .ndGeneration, .due]) (by frame_same) qkeeps
        have own_write : next.nd.own.val = timed.nd.own.val.set at_.val (assignedRow own) := by
          rw [qkeeps.nd_own]; simp [assignOwn, Std.Array.set]
        refine ⟨by unfold CacheNodup; rw [kept.nd_cache]; exact before.distinct, ready, kept.now.trans before.clock,
          fun le => ?_⟩
        unfold RowOpen6
        rw [kept.nd_cache]
        refine (before.waits le).imp (show FailureOwed (assignOwn _ _ _) _ → FailureOwed next _ from .mono fun _ =>
          told_stays (a := assignOwn _ _ _) before.ready.owed_up_start (before.ready.enough_places.notices) queue) (.imp_right (.imp (fun none_ => ?_)
          (fun none_ => none_.kept kept.now.symm.le kept.nd_routers kept.nd_retrans_ms kept.nd_own_len
            (fun _ => .inl ∘ (kept.nd_cache ▸ ·))
            (by
              unfold noSource
              rw [kept.nd_own_len, own_write, List.take_set, decide_eq_false_iff_not]
              exact sourceIn_set_ne_zero (old := own) (by rw [List.getElem?_take_of_lt inside]; exact read)
                (by simp [isAssigned, tentative]) rfl none_.used (of_decide_eq_false none_.source))
            (fun o ho => by
              rw [kept.nd_own_len, own_write, List.take_set] at ho
              rcases List.mem_or_eq_of_mem_set ho with hm | rfl
              · exact none_.used o hm
              · exact none_.used own (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt inside]; exact read))))))
        obtain ⟨_, ran, over⟩ := LinkNdHostRfc.dad_done_once timed.nd.retrans_ms _ now _
        rw [before.ready.dad_transmits] at test
        obtain ⟨sent, past⟩ := over.mp (Library.ok_inj (ran.symm.trans test))
        have := none_.tested _ inside _ read tentative sent
        omega
    | neighbour read some_ timer run =>
      rcases timer with rfl | ⟨-, timer⟩
      · exact before.unsendable run
      · exact (before.neighbour_timer read some_ timer).unsendable run
    | @router _ router _ _ _ read some_ over _ drop run =>
      have tells : TellsNone timed next :=
        (TellsNone.routers_changed run).after (by rw [drop_router_frame lm.mem drop]; rfl) rfl
          (by rw [drop_router_frame lm.mem drop]; rfl)
      have keeps := routers_changed_keeps_parts lm.mem run
      refine before.kept tells (keeps.nd_cache.trans (by rw [drop_router_frame lm.mem drop])) fun le none_ => ?_
      rw [elapsed_spec, ok.injEq, decide_eq_true_eq] at over
      have := none_.routers router (List.mem_of_getElem? read)
      simp only [lifetimeOver] at this
      grind
    | due => exact before.unread (.same rfl rfl) rfl rfl

theorem due_timers (held : WaitsAt now a address t)
    (run : (if now ≥ a.due then discovery.Link.timers lm.mem a now else ok a) = ok b) : WaitsAt now b address t := by
  split at run
  · exact held.timers run
  · exact Library.ok_inj run ▸ held

variable {s2 : lm.State} {other : U128} {en : nd.Entry} {actions : nd.Actions} {place : Usize}
  {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {same : Bool} {since deadline : U64} {sent : U8} {spaced : When}

/-- The entry whose place a new lookup takes: its failure is queued if it was looked up. -/
private theorem evicted (ready : LinkReady a) (step : Apply6Evict lm.mem a true before s2) :
    s2.nd.cache = a.nd.cache ∧ s2.nd.routers = a.nd.routers ∧
      (before.address ≠ 0#u128 → LooksUp before → FailureOwed s2 before.address) := by
  cases step with
  | keep spare => exact ⟨rfl, rfl, fun lives => absurd ⟨rfl, lives⟩ spare⟩
  | note _ _ giveUp note =>
    have kept := (give_up_told giveUp).1
    have spaced := (note_ns_evicted_kept note).1
    exact ⟨spaced.nd_cache.trans kept.nd_cache, spaced.nd_routers.trans kept.nd_routers,
      fun _ looks => .mono (fun _ told => by rwa [told_of_keeps spaced]) (.of_given_up ready looks giveUp)⟩

/-- A new lookup goes on. -/
theorem opened (clock : a.now = now) (distinct : CacheNodup a) (ready : LinkReady a) (some_ : other ≠ 0#u128)
    (absent : ∀ row ∈ a.nd.cache.val, row.address ≠ other) (looks : en.reach = .Incomplete)
    (step : Apply6Place lm.mem a now other en actions .No true place sl before s2 same since deadline sent
      spaced b) : WaitsAt now b other t ∧ RowOpen6 b other := by
  have tells := (TellsNone.evicted step.evict).trans (.placed step)
  obtain ⟨cache, -⟩ := evicted ready step.evict
  obtain ⟨new, w, named, entry, live, -⟩ := LinkDriven.placed step cache (by simp [apply6Restamp, apply6Moved])
  have write := cache ▸ w.write
  have row : RowOpen6 b other :=
    ⟨some_, new, w.write ▸ List.mem_set (List.getElem?_eq_some_iff.mp w.read).1 new, ⟨entry ▸ looks, live⟩, named⟩
  exact ⟨⟨cacheNodup_set_fresh distinct write fun _ _ _ row read => named ▸ absent row (List.mem_of_getElem? read),
    tells.kept.ready ready, tells.kept.clock.trans clock, fun _ => .inr (.inl row)⟩, row⟩

/-- A new lookup that takes the place of another leaves the notice of that one. Only the lookup of a router takes the place
of another lookup. -/
theorem fresh {claim : nd.Claim} (held : WaitsAt now a address t) (some_ : other ≠ 0#u128)
    (claimed : discovery.Link.claim_of lm.mem a other .Multicast = ok claim)
    (victim : nd.Nd.victim lm.mem a.nd claim = ok place) (absent : ∀ row ∈ a.nd.cache.val, row.address ≠ other)
    (looks : en.reach = .Incomplete)
    (step : Apply6Place lm.mem a now other en actions .No true place sl before s2 same since deadline sent
      spaced b) : WaitsAt now b address t := by
  have tells := (TellsNone.evicted step.evict).trans (.placed step)
  obtain ⟨cache, routers, told⟩ := evicted held.ready step.evict
  obtain ⟨new, w, named, entry, live, began⟩ := LinkDriven.placed step cache (by simp [apply6Restamp, apply6Moved])
  have read := cache ▸ w.read
  have write := cache ▸ w.write
  refine held.written tells read write (w.kept.nd_routers.trans routers) (cacheNodup_set_fresh held.distinct write
    fun _ _ _ row read => named ▸ absent row (List.mem_of_getElem? read))
    (fun lives looks => .inl ((TellsNone.placed step).failure ((TellsNone.evicted step.evict).kept.ready held.ready)
      (told lives looks))) fun _ none_ => .inr ?_
  obtain ⟨lives, -, alive, keeps, -, -⟩ := none_.rows before (List.mem_of_getElem? read)
  obtain ⟨_, post⟩ := victim_spec a.nd claim
  obtain rfl := Library.ok_inj (post.run.symm.trans victim)
  obtain ⟨_, read', free⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
  obtain rfl := Option.some.inj (read'.symm.trans read)
  obtain ⟨unlisted, takes⟩ := free.resolve_left lives
  have unlisted := unlisted.resolve_right (by simp [alive])
  cases (claim_of_effect lm.mem _ _ _ _).mp claimed with
  | peer _ idle => cases idle
  | send =>
    rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at unlisted
    simp [mayTake, placeRankValue, alive, keeps.resolve_right unlisted] at takes
  | router listed =>
    rw [is_router_spec, ok.injEq, decide_eq_true_eq] at listed
    have := none_.soon
    exact ⟨named ▸ some_, named ▸ fun is => none_.unlisted (is ▸ listed), live, .inl (entry ▸ looks),
      fun _ => .inl (by simp [ranOut, lasts, entry, looks, began, ← held.clock, this]),
      fun probes => nomatch (entry ▸ looks).symm.trans probes⟩

theorem resolve6 {other : U128} (held : WaitsAt now a address t)
    (run : discovery.Link.resolve6 lm.mem a now other = ok b) : WaitsAt now b address t := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact held
  have held := held.due_timers timers
  cases (resolve6_now_effect lm.mem _ _ _ _).mp look with
  | stays => exact held
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full => exact held
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact (give_up_place_fields giveUp).2.2.2.2.1 rfl ▸ held
    | fresh _ claimed victim _ new =>
      exact held.fresh allowed.wanted.specified claimed victim (absent_of_place allowed.wanted.specified absent) rfl new

theorem sending6 {hop destination : U128} (held : WaitsAt now a address t)
    (run : discovery.Link.sending6 lm.mem a now hop destination = ok b) : WaitsAt now b address t := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have held : WaitsAt now s1 address t := by
    cases dest with
    | remembered set =>
      rw [set_dest_frame lm.mem set]
      exact held.unread (.same rfl rfl) rfl rfl
    | passed => exact held
  cases steps with
  | unheld => exact held
  | @held at_ row used s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd hop
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row', read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    obtain ⟨held, named⟩ : WaitsAt now s2 address t ∧ (used.entry.reach = .Stale → used.address = row'.address) := by
      cases timer with
      | passed => exact ⟨held, fun _ => by rw [Option.some.inj (reread.symm.trans read)]⟩
      | reachable reachable _ run =>
        refine ⟨held.neighbour_timer read live run, fun stale => ?_⟩
        cases neighbour_timer_held held.distinct read live run with
        | same is =>
          subst is
          rw [Option.some.inj (reread.symm.trans read)]
        | fails looks => exact absurd looks.1 (by simp [reachable])
        | forgets w =>
          rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at reread
          rw [← Option.some.inj reread, no_neighbour6_eq] at stale
          cases stale
        | restarts w named =>
          rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at reread
          rw [← Option.some.inj reread, named]
    cases use with
    | passed => exact held
    | stale state step run =>
      rw [← named state] at live run
      exact held.row_step (.apply6 run) reread live (apply6_held held.distinct reread live (stale_quiet state step) run)

theorem prune_owed (held : WaitsAt now a address t) (run : discovery.Link.prune_owed lm.mem a now = ok b) :
    WaitsAt now b address t := by
  rw [prune_owed_eq] at run
  obtain ⟨timed, timers, expire⟩ := Library.bind_ok_inv run
  exact (held.due_timers timers).unread_keeps (expire_anycast_owed_step_kept expire) (expire_anycast_owed_keeps_parts lm.mem expire)

theorem write_nd_ready {out out' : Slice U8} {sent : Bool} (held : WaitsAt now a address t)
    (run : discovery.Link.write_nd_ready lm.mem a now out = ok (sent, b, out')) : WaitsAt now b address t := by
  have kept := write_nd_ready_step_kept run
  cases write_nd_ready_steps run with
  | dad run =>
    obtain ⟨_, _, _, _, _, index, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
    obtain ⟨_, read, write⟩ := array_index_mut_bounds _ _ _ _ index
    exact held.own_written kept (by frame_same) read (write _) rfl rfl rfl fun soon _ _ => held.clock ▸ soon
  | ns run =>
    obtain ⟨_, _, _, read, write, keeps⟩ := emit_ns_row run
    exact held.written (.of_keeps kept keeps) read write keeps.nd_routers (cacheNodup_set_same_addr held.distinct read write rfl)
      (fun _ looks => .inr ⟨looks, rfl⟩) fun _ none_ => .inr (none_.restarted read rfl
        (none_.rows _ (List.mem_of_getElem? read)).live held.clock.symm .rfl)
  | rs run => exact held.unread_keeps kept (emit_rs_keeps_parts run)
  | none => exact held

theorem quiet_step (held : WaitsAt a.now a address t) (step : QuietStep a b) : WaitsAt a.now b address t := by
  cases step with
  | due => exact held.unread (.same rfl rfl) rfl rfl
  | timers run => exact held.timers run
  | prune run => exact held.prune_owed run
  | sending6 run => exact held.sending6 run
  | resolve6 run => exact held.resolve6 run
  | writeNd run => exact held.write_nd_ready run
  | popOwed run => exact held.unread_keeps (pop_owed_step_kept run) (pop_owed_keeps_parts lm.mem run)
  | dadRefused run =>
    obtain ⟨_, _, read, write, keeps⟩ := dad_refused_row run
    exact held.own_written (dad_refused_step_kept run) keeps read write rfl rfl rfl fun _ => id

theorem fail_due_arp {passed : U64} (held : WaitsAt now a address t) (run : Link.fail_due_arp lm.mem a passed = ok b) :
    WaitsAt now b address t :=
  fail_due_arp_preserves (P := (WaitsAt now · address t))
    (fun {_ _ _ _ _ places} held queue =>
      have few := up_capacity_places places
      have keeps := queue_up_keeps_parts lm.mem queue
      held.of_nd keeps.nd ((queue_up_step_kept queue fun _ => few).ready held.ready) keeps.now fun _ =>
        told_stays held.ready.owed_up_start few queue)
    (fun held _ _ write => held.of_arp (parts := by simp only [readyParts, row_written_places write _])) held run

end WaitsAt

/-- Every step of the sending side keeps it. -/
theorem waitsUntil6Keeper : SendKeeper (lm := lm) now (WaitsUntil6 · address t) where
  advance {s} held :=
    have on := le_advancedNow s.now now
    ⟨held.distinct, held.ready.unread, fun le => (held.waits (on.trans le)).imp id (.imp id (.imp
      (fun none_ => ⟨none_.source, none_.tested, fun i inside own read tentative =>
        (none_.soon i inside own read tentative).trans_le (Nat.add_le_add_right on _)⟩)
      (fun none_ => none_.kept on rfl rfl rfl (fun _ => .inl) none_.source none_.used)))⟩
  dfs {a _ _ _} held ran := by
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact held
    | remembered _ _ remember =>
      cases (remember_neighbour_effect lm.mem _ _ _).mp remember
      exact WaitsAt.until (.of_arp held.at_)
  step {a _} _ held step := by
    have held := held.at_
    cases step with
    | quiet step => exact (held.quiet_step step).until
    | resolve4 run =>
      rcases resolve4_due_split run with rfl | ⟨s1, due, keeps⟩
      · exact held.until
      · cases due with
        | skip => exact (held.of_arp_keeps keeps keeps.nd (resolve4_places run)).until
        | fail _ r =>
          exact ((held.fail_due_arp r).of_arp_keeps keeps keeps.nd
            ((resolve4_places run).trans (fail_due_arp_places r).symm)).until
    | requestHeader run =>
      cases (request_header_effect lm.mem _ _ _).mp run with
      | early _ => exact held.until
      | scanned _ failed scan =>
        rw [scan.frame]
        exact WaitsAt.until (.of_arp (held.fail_due_arp failed))
    | writeRequest run =>
      obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect lm.mem run
      by_cases last : at_ = count
      · exact same last ▸ held.until
      · exact (held.of_arp_keeps (other last).keeps (other last).keeps.nd (write_request_places run)).until
    | failDueArp _ _ run => exact (held.fail_due_arp run).until

/-- No step of the sending side takes a notice from the queue. -/
theorem noticeKeeper : SendKeeper (lm := lm) now fun s => 0 < s.owed_up_len.val where
  advance := id
  dfs owed ran := by
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact owed
    | remembered _ _ remember => cases (remember_neighbour_effect lm.mem _ _ _).mp remember; exact owed
  step {a _} _ owed step := by
    have failed {b : lm.State} {now : U64} : Link.fail_due_arp lm.mem a now = ok b → 0 < b.owed_up_len.val :=
      fail_due_arp_preserves (P := fun s => 0 < s.owed_up_len.val)
        (fun {_ _ _ _ _ places} owed queue =>
          owed.trans_le (queue_up_step_kept queue fun _ => up_capacity_places places).notices)
        (fun owed _ _ _ => owed) owed
    cases step with
    | quiet step => exact owed.trans_le step.kept.notices
    | resolve4 run => exact owed.trans_le (resolve4_owed_up_len_le run)
    | requestHeader run =>
      cases (request_header_effect lm.mem _ _ _).mp run with
      | early => exact owed
      | scanned _ ran scan => have := failed ran; rw [scan.frame]; exact this
    | writeRequest run =>
      obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect lm.mem run
      by_cases last : at_ = count
      · exact same last ▸ owed
      · exact (other last).keeps.owed_up_len ▸ owed
    | failDueArp _ _ run => exact failed run

/-- Link owes IP a notice, or a frame to `address` that it refused is one it would refuse again up to `t`. -/
def StillAsks6 (link : lm.State) (address : U128) (t : U64) : Prop :=
  0 < link.owed_up_len.val ∨ WaitsUntil6 link address t

theorem stillAsks6Keeper : SendKeeper (lm := lm) now (StillAsks6 · address t) where
  advance := .imp noticeKeeper.advance waitsUntil6Keeper.advance
  dfs asks ran := asks.imp (noticeKeeper (now := now).dfs · ran) (waitsUntil6Keeper (now := now).dfs · ran)
  step reached asks step := asks.imp (noticeKeeper.step reached · step) (waitsUntil6Keeper.step reached · step)

end LinkLayerTop
