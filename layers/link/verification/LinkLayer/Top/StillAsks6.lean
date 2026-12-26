import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Effect.Discovery.Sending6
import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Lemmas.Nd.Owned
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Step.Driven.Notices.Lookup
import LinkLayer.Step.Driven.Notices.Neighbour
import LinkLayer.Step.Driven.Notices.OwnRow
import LinkLayer.Top.LookupOwed

/-! # Link still asks for an IPv6 hop

`StillAsks6 link address t`: a frame to `address` that Link refused is one it would refuse again up to `t`. The entry of
`address` is looked up, or no address of the host is assigned to ask from, or Link owes IP a notice, or no entry of the
Neighbor Cache gives its place to a lookup up to `t`. The timers and the sends keep it (`stillAsks6Keeper`): a lookup ends,
and an address is assigned, only with a notice queued. Once the clock is past `t`, nothing is said of the places: an entry's
timer may have run out. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {address : U128} {now t : U64} {slot : Nat} {old row : nd.Neighbour6} 

/-- The entry of `address` is looked up. -/
def RowOpen6 (link : ArrayLink) (address : U128) : Prop :=
  address ≠ 0#u128 ∧ ∃ row ∈ link.nd.cache.val, LooksUp row ∧ row.address = address

/-- Up to `t`, `row` keeps its place from a lookup of `address`: it is looked up itself, or a router of the list, and no
wait of its for an answer runs out. -/
def KeepsPlace (n : ArrayNd) (t : U64) (address : U128) (row : nd.Neighbour6) : Prop :=
  row.address ≠ 0#u128 ∧ row.address ≠ address ∧ row.failed = false ∧
    (row.entry.reach = .Incomplete ∨ Listed n row.address) ∧
    (row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe → ranOut n t row = false)

/-- Up to `t` every entry of the Neighbor Cache keeps its place from a lookup of `address`, and no router leaves the list.
A wait for an answer that starts now is longer. -/
structure NoPlace6 (link : ArrayLink) (t : U64) (address : U128) : Prop where
  rows : ∀ row ∈ link.nd.cache.val, KeepsPlace link.nd t address row
  unlisted : ¬ Listed link.nd address
  routers : ∀ router ∈ link.nd.routers.val, lifetimeOver t router = false
  soon : t.val < link.now.val + link.nd.retrans_ms.val
  width : link.nd.own_len.val ≤ 4

theorem NoPlace6.kept (none_ : NoPlace6 a t address) (clock : a.now.val ≤ b.now.val) (routers : b.nd.routers = a.nd.routers)
    (retrans : b.nd.retrans_ms = a.nd.retrans_ms) (own : b.nd.own_len = a.nd.own_len)
    (rows : ∀ row ∈ b.nd.cache.val, row ∈ a.nd.cache.val ∨ KeepsPlace a.nd t address row) : NoPlace6 b t address := by
  have listed x : Listed b.nd x ↔ Listed a.nd x := by unfold Listed; rw [routers]
  refine ⟨fun row member => ?_, (listed _).not.mpr none_.unlisted, routers ▸ none_.routers, ?_, own ▸ none_.width⟩
  · obtain ⟨some_, other, live, keeps, runs⟩ := (rows row member).elim (none_.rows row) id
    refine ⟨some_, other, live, keeps.imp_right (listed _).mpr, fun waits => ?_⟩
    have := runs waits
    rcases waits with is | is <;> simpa only [ranOut, lasts, is, retrans] using this
  · rw [retrans]; exact none_.soon.trans_le (Nat.add_le_add_right clock _)

/-- An entry whose timer starts anew keeps its place. -/
theorem NoPlace6.restarted (none_ : NoPlace6 a t address) (w : RowWritten a b slot old row)
    (named : row.address = old.address) (live : row.failed = false) (since : row.since = a.now)
    (known : old.entry.reach = .Incomplete ↔ row.entry.reach = .Incomplete) : NoPlace6 b t address := by
  obtain ⟨some_, other, -, keeps, -⟩ := none_.rows old (List.mem_of_getElem? w.read)
  refine none_.kept w.kept.now.symm.le w.kept.nd_routers w.kept.nd_retrans_ms w.kept.nd_own_len fun x member => ?_
  rw [w.write] at member
  refine (List.mem_or_eq_of_mem_set member).imp_right ?_
  rintro rfl
  refine ⟨named ▸ some_, named ▸ other, live, named ▸ keeps.imp_left known.mp, fun waits => ?_⟩
  have := none_.soon
  rcases waits with is | is <;> simp [ranOut, lasts, is, since, this]

/-- An address has one entry, Link has a place for a notice, and the lookup of `address` goes on, or waits for an address
to ask from, or for a place, or Link owes IP a notice. -/
structure StillAsks6 (link : ArrayLink) (address : U128) (t : U64) : Prop where
  distinct : CacheNodup link
  places : 0 < link.upward_notices.val
  owed : 0 < link.owed_up_len.val ∨ RowOpen6 link address ∨ noSource link.nd = true ∨
    (link.now.val ≤ t.val → NoPlace6 link t address)

/-- A call that leaves the IPv6 state and the clock, and takes no notice. -/
theorem StillAsks6.same (asks : StillAsks6 a address t) (nd : b.nd = a.nd) (clock : b.now = a.now)
    (places : b.upward_notices = a.upward_notices) (notices : a.owed_up_len.val ≤ b.owed_up_len.val) :
    StillAsks6 b address t where
  distinct := by unfold CacheNodup; rw [nd]; exact asks.distinct
  places := places ▸ asks.places
  owed := by
    unfold RowOpen6
    rw [nd, clock]
    exact asks.owed.imp (·.trans_le notices) (.imp_right (.imp_right fun lacks le =>
      (lacks le).kept (clock ▸ le_rfl) (nd ▸ rfl) (nd ▸ rfl) (nd ▸ rfl) fun _ => .inl ∘ (nd ▸ ·)))

/-- Link asks, and its clock is at `now`. -/
structure AsksAt (now : U64) (link : ArrayLink) (address : U128) (t : U64) : Prop extends StillAsks6 link address t where
  clock : link.now = now

namespace AsksAt

/-- A step that leaves the entries and the host's addresses, and takes no notice. -/
theorem kept {changed : List LinkRecord.Part} (asks : AsksAt now a address t) (kept : LinkRecord.Keeps changed a b)
    (notices : a.owed_up_len.val ≤ b.owed_up_len.val)
    (place : a.now.val ≤ t.val → NoPlace6 a t address → NoPlace6 b t address)
    (apart : ∀ part ∈ [LinkRecord.Part.ndCache, .ndOwn, .ndOwnLen, .upwardNotices, .now], part ∉ changed := by decide) :
    AsksAt now b address t where
  distinct := by unfold CacheNodup; rw [kept.nd_cache (apart _ (by decide))]; exact asks.distinct
  places := by rw [kept.upward_notices (apart _ (by decide))]; exact asks.places
  clock := (kept.now (apart _ (by decide))).trans asks.clock
  owed := by
    unfold RowOpen6 noSource
    rw [kept.nd_cache (apart _ (by decide)), kept.nd_own (apart _ (by decide)), kept.nd_own_len (apart _ (by decide)),
      kept.now (apart _ (by decide))]
    exact asks.owed.imp (·.trans_le notices) (.imp_right (.imp_right fun lacks le => place le (lacks le)))

/-- One that leaves the routers and the times too. -/
theorem unread {changed : List LinkRecord.Part} (asks : AsksAt now a address t) (kept : LinkRecord.Keeps changed a b)
    (notices : a.owed_up_len.val ≤ b.owed_up_len.val)
    (apart : ∀ part ∈ [LinkRecord.Part.ndCache, .ndOwn, .ndOwnLen, .upwardNotices, .now, .ndRouters, .ndRetransMs],
      part ∉ changed := by decide) : AsksAt now b address t :=
  asks.kept kept notices (fun _ none_ => none_.kept (kept.now (apart _ (by decide))).symm.le
    (kept.nd_routers (apart _ (by decide))) (kept.nd_retrans_ms (apart _ (by decide))) (kept.nd_own_len (apart _ (by decide)))
    fun _ => .inl ∘ (kept.nd_cache (apart _ (by decide)) ▸ ·)) fun part member => apart part (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢; tauto)

/-- One address of the host written, that is assigned only if it was. -/
theorem own_written {i : Nat} {own new : nd.Own} (asks : AsksAt now a address t) (kept : LinkRecord.Keeps [.ndOwn, .due] a b)
    (read : a.nd.own.val[i]? = some own) (write : b.nd.own.val = a.nd.own.val.set i new) (state : new.state = own.state)
    (named : new.address = own.address) : AsksAt now b address t where
  distinct := by unfold CacheNodup; rw [kept.nd_cache]; exact asks.distinct
  places := kept.upward_notices ▸ asks.places
  clock := kept.now.trans asks.clock
  owed := by
    unfold RowOpen6
    rw [kept.owed_up_len, kept.nd_cache, own_row_source read write state named kept, kept.now]
    exact asks.owed.imp_right (.imp_right (.imp_right fun lacks le => (lacks le).kept kept.now.symm.le kept.nd_routers
      kept.nd_retrans_ms kept.nd_own_len fun _ => .inl ∘ (kept.nd_cache ▸ ·)))

/-- One entry written: one that is looked up still is, for its address, or its notice is queued. -/
theorem written (asks : AsksAt now a address t) (w : RowWritten a b slot old row) (distinct : CacheNodup b)
    (goes_on : old.address ≠ 0#u128 → LooksUp old →
      0 < a.owed_up_len.val ∨ LooksUp row ∧ row.address = old.address)
    (place : a.now.val ≤ t.val → NoPlace6 a t address →
      0 < a.owed_up_len.val ∨ noSource a.nd = true ∨ NoPlace6 b t address) : AsksAt now b address t := by
  refine ⟨⟨distinct, w.kept.upward_notices ▸ asks.places, ?_⟩, w.kept.now.trans asks.clock⟩
  have source : noSource b.nd = noSource a.nd := by unfold noSource; rw [w.kept.nd_own, w.kept.nd_own_len]
  rw [w.kept.owed_up_len, source]
  rcases asks.owed with owed | ⟨some_, other, member, looks, named⟩ | none_ | lacks
  · exact .inl owed
  · obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
    have there : a.nd.cache.val[j]? = some other := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
    by_cases this : slot = j
    · subst this
      obtain rfl := Option.some.inj (there.symm.trans w.read)
      exact (goes_on (named ▸ some_) looks).imp_right fun ⟨looks, same⟩ =>
        .inl ⟨some_, row, w.write ▸ List.mem_set inside row, looks, same.trans named⟩
    · exact .inr (.inl ⟨some_, other, List.mem_of_getElem? (w.write ▸ (List.getElem?_set_ne this).trans there), looks, named⟩)
  · exact .inr (.inr (.inl none_))
  · by_cases now_ : a.now.val ≤ t.val
    · exact (place now_ (lacks now_)).imp_right fun rest => .inr (rest.imp_right fun none_ _ => none_)
    · exact .inr (.inr (.inr fun le => absurd (w.kept.now ▸ le) now_))

/-- A step of the state machine for an entry that no message came for. -/
theorem row_step (asks : AsksAt now a address t) (read : a.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (step : RowStep a now slot row b) : AsksAt now b address t := by
  cases step with
  | same is => exact is ▸ asks
  | fails _ _ run =>
    rcases fail_resolution6_steps asks.distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl held run with
      rfl | ⟨s1, s2, mid, deadline, queue, drop, marked, write, pass⟩
    · exact asks
    have cache : s2.nd.cache = a.nd.cache := by
      rw [(drop_owed_na_to_keeps_parts Mem drop).nd, (queue_up_keeps_parts Mem queue).nd]
    have kept := (((queue_up_keeps_parts Mem queue).trans (drop_owed_na_to_keeps_parts Mem drop)).trans marked).trans
      (pass_router_keeps_parts Mem pass)
    refine ⟨⟨cacheNodup_set_same_addr (rep := failedRow row deadline) asks.distinct read ?_ rfl,
      kept.upward_notices ▸ asks.places, .inl ?_⟩, kept.now.trans asks.clock⟩
    · rw [(pass_router_keeps_parts Mem pass).nd_cache, write, cache]
    · have first := (drop_owed_na_to_step_kept drop).notices
      have last := (pass_router_step_kept pass).notices
      rw [marked.owed_up_len] at last
      cases (queue_up_effect Mem _ _ _ _ _).mp queue with
      | queued _ _ _ _ _ _ count => simp only at first; omega
  | forgets w idle over =>
    refine asks.written w (cacheNodup_set_zero asks.distinct w.write) (fun _ looks => absurd looks idle) fun le none_ => ?_
    obtain ⟨-, -, live, -, runs⟩ := none_.rows row (List.mem_of_getElem? read)
    obtain ⟨out, probes⟩ := over.resolve_left (by simp [live])
    have := runs (.inr probes)
    rw [asks.clock] at le
    simp only [ranOut, lasts, probes, Option.any_some, decide_eq_true_eq, decide_eq_false_iff_not] at *
    omega
  | restarts w named live since known =>
    exact asks.written w (cacheNodup_set_same_addr asks.distinct w.read w.write named)
      (fun _ looks => .inr ⟨⟨known.mp looks.1, live⟩, named⟩)
      fun _ none_ => .inr (.inr (none_.restarted w named live (since.trans asks.clock.symm) known))

theorem neighbour_timer (asks : AsksAt now a address t) (read : a.nd.cache.val[slot]? = some row)
    (held : row.address ≠ 0#u128)
    (run : discovery.Link.neighbour_timer Mem a now row = ok b) : AsksAt now b address t := by
  rcases neighbour_timer_quiet run with rfl | ⟨_, _, quiet, run⟩
  · exact asks
  · exact asks.row_step read held (apply6_held asks.distinct read held quiet run)

/-- A lookup that no address can ask for ends with its notice. -/
theorem unsendable {place : Usize} (asks : AsksAt now a address t)
    (run : discovery.Link.unsendable6 Mem a now place = ok b) : AsksAt now b address t := by
  obtain ⟨row, read, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact asks
  | ends unsendable giveUp forget =>
    obtain ⟨-, same, -, -, -, count⟩ := give_up_place_fields giveUp
    obtain ⟨_, read', emptied, kept⟩ := forget6_fields forget
    obtain rfl := Option.some.inj ((same ▸ read').symm.trans read)
    have told := asks.unread (give_up_told giveUp).1 ((Nat.le_add_right _ _).trans_eq (count rfl).symm)
    refine told.written ⟨read', emptied, kept.mono⟩ (cacheNodup_set_zero told.distinct emptied)
      (fun _ looks => .inl (by rw [count rfl, looks.1, looks.2]; exact Nat.succ_pos _)) fun _ none_ => .inr (.inl ?_)
    have source := (assigned_source_eq a.nd (same ▸ none_.width)).symm.trans unsendable.source
    rw [same]
    exact decide_eq_true (Library.ok_inj source)

theorem timers (asks : AsksAt now a address t) (run : discovery.Link.timers Mem a now = ok b) : AsksAt now b address t := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact asks
  | @tail timed next _ step before =>
    cases step with
    | dad _ read _ run =>
      cases (dad_timer_effect read).mp run with
      | waits => exact before
      | ends _ owe =>
        have queue := (owe_up_run Mem).mp owe
        have kept : LinkRecord.Keeps _ timed next := .trans (cs₁ := [.ndOwn, .ndGeneration, .due]) (by frame_same)
          (queue_up_keeps_parts Mem queue)
        refine ⟨⟨by unfold CacheNodup; rw [kept.nd_cache]; exact before.distinct, kept.upward_notices ▸ before.places,
          .inl ?_⟩, kept.now.trans before.clock⟩
        have places := before.places
        cases (queue_up_effect Mem _ _ _ _ _).mp queue with
        | full full => exact places.trans_le full
        | queued _ _ _ _ _ _ count => simp only; omega
    | neighbour read held timer run =>
      rcases timer with rfl | timer
      · exact before.unsendable run
      · exact (before.neighbour_timer read held timer).unsendable run
    | @router _ router _ _ _ read held over _ drop run =>
      have kept : LinkRecord.Keeps _ timed next := .trans (cs₁ := [.ndRouters, .ndDests])
        (by frame_same [drop_router_frame Mem drop]) (routers_changed_keeps_parts Mem run)
      refine before.kept kept (routers_changed_step_kept run).notices fun le none_ => ?_
      rw [elapsed_spec, ok.injEq, decide_eq_true_eq] at over
      have := none_.routers router (List.mem_of_getElem? read)
      have := before.clock
      simp only [lifetimeOver] at *
      grind
    | due => exact before.unread (changed := [.due]) (by frame_same) (Nat.le_refl _)

theorem due_timers (asks : AsksAt now a address t)
    (run : (if now ≥ a.due then discovery.Link.timers Mem a now else ok a) = ok b) : AsksAt now b address t := by
  split at run
  · exact asks.timers run
  · exact Library.ok_inj run ▸ asks

/-- The entry whose place a new lookup takes: a notice is queued if it was looked up. -/
private theorem evicted {s2 : ArrayLink} {before : nd.Neighbour6} (step : Apply6Evict Mem a true before s2) :
    LinkRecord.Keeps [.owedUp, .owedUpLen, .ndNsUnheld] a s2 ∧ a.owed_up_len.val ≤ s2.owed_up_len.val ∧
      (before.address ≠ 0#u128 → LooksUp before → 0 < s2.owed_up_len.val) := by
  cases step with
  | keep spare => exact ⟨.refl _ _, Nat.le_refl _, fun lives => absurd ⟨rfl, lives⟩ spare⟩
  | note _ _ giveUp note =>
    obtain ⟨-, -, -, -, -, count⟩ := give_up_place_fields giveUp
    have spaced := (note_ns_evicted_kept note).1
    rw [spaced.owed_up_len, count rfl]
    exact ⟨(give_up_told giveUp).1.trans spaced, Nat.le_add_right _ _,
      fun _ looks => by rw [looks.1, looks.2]; exact Nat.succ_pos _⟩

variable {s2 : ArrayLink} {other : U128} {en : nd.Entry} {actions : nd.Actions} {place : Usize}
  {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {same : Bool} {since deadline : U64} {sent : U8} {spaced : When}

/-- A new lookup goes on. -/
theorem opened (clock : a.now = now) (distinct : CacheNodup a) (places : 0 < a.upward_notices.val) (some_ : other ≠ 0#u128)
    (absent : ∀ row ∈ a.nd.cache.val, row.address ≠ other) (looks : en.reach = .Incomplete)
    (step : Apply6Place Mem a now other en actions .No true place sl before s2 same since deadline sent
      spaced b) : AsksAt now b other t := by
  obtain ⟨kept, -⟩ := evicted step.evict
  obtain ⟨new, w, named, entry, live, -⟩ := placed step kept.nd_cache (by simp [apply6Restamp, apply6Moved])
  refine ⟨⟨cacheNodup_set_fresh (s := s2) (by unfold CacheNodup; rw [kept.nd_cache]; exact distinct) w.write fun _ _ _ row read =>
      named ▸ absent row (kept.nd_cache ▸ List.mem_of_getElem? read), ?_,
    .inr (.inl ⟨some_, new, w.write ▸ List.mem_set (List.getElem?_eq_some_iff.mp w.read).1 new, ⟨entry ▸ looks, live⟩, named⟩)⟩,
    (w.kept.now.trans kept.now).trans clock⟩
  rw [w.kept.upward_notices, kept.upward_notices]
  exact places

/-- A new lookup that takes the place of another leaves the notice of that one. -/
theorem fresh {claim : nd.Claim} (asks : AsksAt now a address t) (victim : nd.Nd.victim Mem a.nd claim = ok place)
    (absent : ∀ row ∈ a.nd.cache.val, row.address ≠ other)
    (step : Apply6Place Mem a now other en actions .No true place sl before s2 same since deadline sent
      spaced b) : AsksAt now b address t := by
  obtain ⟨kept, longer, told⟩ := evicted step.evict
  obtain ⟨new, w, named, -⟩ := placed step kept.nd_cache (by simp [apply6Restamp, apply6Moved])
  have after := asks.unread kept longer
  refine after.written w (cacheNodup_set_fresh after.distinct w.write fun _ _ _ row read =>
    named ▸ absent row (kept.nd_cache ▸ List.mem_of_getElem? read)) (fun lives looks => .inl (told lives looks)) fun _ none_ => ?_
  obtain ⟨lives, -, live, keeps, -⟩ := none_.rows before (List.mem_of_getElem? w.read)
  obtain ⟨_, post⟩ := victim_spec a.nd claim
  obtain rfl := Library.ok_inj (post.run.symm.trans victim)
  have read := kept.nd_cache ▸ w.read
  obtain ⟨_, read', free⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
  obtain rfl := Option.some.inj (read'.symm.trans read)
  have unlisted := ((free.resolve_left lives).1.resolve_right (by simp [live]))
  rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at unlisted
  exact .inl (told lives ⟨keeps.resolve_right (by unfold Listed; rw [kept.nd_routers]; exact unlisted), live⟩)

theorem resolve6 {other : U128} (asks : AsksAt now a address t)
    (run : discovery.Link.resolve6 Mem a now other = ok b) : AsksAt now b address t := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact asks
  have asks := asks.due_timers timers
  cases (resolve6_now_effect Mem _ _ _ _).mp look with
  | stays => exact asks
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full => exact asks
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact (give_up_place_fields giveUp).2.2.2.2.1 rfl ▸ asks
    | fresh _ _ victim _ new => exact asks.fresh victim (absent_of_place allowed.wanted.specified absent) new

theorem sending6 {hop destination : U128} (asks : AsksAt now a address t)
    (run : discovery.Link.sending6 Mem a now hop destination = ok b) : AsksAt now b address t := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have asks : AsksAt now s1 address t := by
    cases dest with
    | remembered set =>
      exact asks.unread (changed := [.ndDests, .ndDestNext]) (by frame_same [set_dest_frame Mem set]) (Nat.le_refl _)
    | passed => exact asks
  cases steps with
  | unheld => exact asks
  | @held at_ row used s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd hop
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row', read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    obtain ⟨asks, named⟩ : AsksAt now s2 address t ∧ (used.entry.reach = .Stale → used.address = row'.address) := by
      cases timer with
      | passed => exact ⟨asks, fun _ => by rw [Option.some.inj (reread.symm.trans read)]⟩
      | reachable reachable _ run =>
        refine ⟨asks.neighbour_timer read live run, fun stale => ?_⟩
        rcases neighbour_timer_quiet run with rfl | ⟨_, _, quiet, run⟩
        · rw [Option.some.inj (reread.symm.trans read)]
        · cases apply6_held asks.distinct read live quiet run with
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
    | passed => exact asks
    | stale state step run =>
      rw [← named state] at live run
      exact asks.row_step reread live (apply6_held asks.distinct reread live (stale_quiet state step) run)

theorem prune_owed (asks : AsksAt now a address t) (run : discovery.Link.prune_owed Mem a now = ok b) :
    AsksAt now b address t := by
  rw [prune_owed_eq] at run
  obtain ⟨timed, timers, expire⟩ := Library.bind_ok_inv run
  have kept := expire_anycast_owed_keeps_parts Mem expire
  exact (asks.due_timers timers).unread kept kept.owed_up_len.symm.le

theorem write_nd_ready {out out' : Slice U8} {sent : Bool} (asks : AsksAt now a address t)
    (run : discovery.Link.write_nd_ready Mem a now out = ok (sent, b, out')) : AsksAt now b address t := by
  cases write_nd_ready_steps run with
  | dad run =>
    obtain ⟨_, _, _, _, _, index, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
    obtain ⟨_, read, write⟩ := slice_index_mut_ok_bounds _ _ _ _ index
    exact asks.own_written (by frame_same) read (write _) rfl rfl
  | ns run =>
    obtain ⟨_, _, _, read, write, kept⟩ := emit_ns_row run
    have w : RowWritten a b _ _ _ := ⟨read, write, kept.mono⟩
    exact asks.written w (cacheNodup_set_same_addr asks.distinct read write rfl) (fun _ looks => .inr ⟨looks, rfl⟩)
      fun _ none_ => .inr (.inr (none_.restarted w rfl (none_.rows _ (List.mem_of_getElem? read)).2.2.1 asks.clock.symm .rfl))
  | rs run =>
    have kept := emit_rs_keeps_parts run
    exact asks.unread kept kept.owed_up_len.symm.le
  | none => exact asks

theorem quiet_step (asks : AsksAt a.now a address t) (step : QuietStep a b) : AsksAt a.now b address t := by
  cases step with
  | due => exact asks.unread (changed := [.due]) (by frame_same) (Nat.le_refl _)
  | timers run => exact asks.timers run
  | prune run => exact asks.prune_owed run
  | sending6 run => exact asks.sending6 run
  | resolve6 run => exact asks.resolve6 run
  | writeNd run => exact asks.write_nd_ready run
  | popOwed run =>
    have kept := pop_owed_keeps_parts Mem run
    exact asks.unread kept kept.owed_up_len.symm.le
  | dadRefused run =>
    obtain ⟨_, _, read, write, kept⟩ := dad_refused_row run
    exact asks.own_written kept read write rfl rfl

theorem fail_due_arp {passed : U64} (asks : AsksAt now a address t) (run : Link.fail_due_arp Mem a passed = ok b) :
    AsksAt now b address t :=
  fail_due_arp_preserves (P := (AsksAt now · address t))
    (fun asks queue => asks.unread (queue_up_keeps_parts Mem queue) (by
      cases (queue_up_effect Mem _ _ _ _ _).mp queue with
      | full => exact Nat.le_refl _
      | queued _ _ _ _ _ _ count => simp only; omega))
    (fun asks _ _ _ => asks.unread (changed := [.neighbours]) (by frame_same) (Nat.le_refl _)) asks run

end AsksAt

/-- Every step of the sending side keeps it. -/
theorem stillAsks6Keeper : SendKeeper now (StillAsks6 · address t) where
  advance {s} asks := { asks with
    owed := asks.owed.imp_right (.imp_right (.imp_right fun lacks le =>
      have on := le_advancedNow s.now now
      (lacks (on.trans le)).kept on rfl rfl rfl fun _ => .inl)) }
  dfs {a _ _ _} asks ran := by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact asks
    | remembered _ _ remember =>
      cases (remember_neighbour_effect Mem _ _ _).mp remember
      exact asks.same rfl rfl rfl (Nat.le_refl _)
  step {a _} _ asks step := by
    have asks : AsksAt a.now a address t := ⟨asks, rfl⟩
    cases step with
    | quiet step => exact (asks.quiet_step step).toStillAsks6
    | resolve4 run => exact (asks.unread (resolve4_keeps_parts run) (resolve4_keeps_parts run).owed_up_len.symm.le).toStillAsks6
    | requestHeader run =>
      cases (request_header_effect Mem _ _ _).mp run with
      | early _ => exact asks.toStillAsks6
      | scanned _ failed scan =>
        exact (asks.fail_due_arp failed).toStillAsks6.same (by rw [scan.frame]) (by rw [scan.frame]) (by rw [scan.frame])
          (by rw [scan.frame])
    | writeRequest run =>
      obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect Mem run
      by_cases last : at_ = count
      · exact same last ▸ asks.toStillAsks6
      · exact (asks.unread (other last).keeps (other last).keeps.owed_up_len.symm.le).toStillAsks6
    | failDueArp _ run => exact (asks.fail_due_arp run).toStillAsks6

end LinkLayerTop
