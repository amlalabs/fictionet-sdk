import DnsEngine.Lemmas.Resolver.Story.Lookups
import DnsEngine.Lemmas.Resolver.Story.Now
import DnsEngine.Record.Resolver.Book

/-! # All lookups after one step -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run run' : List Event} {e : Event}
  {held held' : Usize → Option Held} {out : Option Nat} {x x' : Held} {h a : Nat}
  {request : Request} {now : U64}

theorem Stands.known (stands : Stands set opened run h a request x) :
    run[a]? = some (.asked h request) ∧ Live run h a run.length := by
  obtain ⟨path, -, ⟨ps, going⟩ | ⟨why, done⟩⟩ := stands
  · exact ⟨going.known.asked, going.known.live⟩
  · exact ⟨done.known.asked, done.known.live⟩

theorem Stands.kept (stands : Stands set opened run h a request x) :
    ∃ path, Kept set run h a request path :=
  stands.imp fun _ => And.left

/-- An event that is not about the lookup leaves it as it is. -/
theorem Stands.other (stands : Stands set opened run h a request x) (other : Other h e)
    (time : timeAt run run.length = opened + now.val)
    (goes : GoesOn (run ++ [e]) run.length →
      x.row.state = .Live ∧ now.val < x.row.deadline.val)
    (unheard : x.row.state = .Live → ∀ flight ∈ x.attempts, Unheard x.row.question e flight)
    (later : timeAt run run.length ≤ timeAt (run ++ [e]) (run ++ [e]).length) :
    Stands set opened (run ++ [e]) h a request x := by
  obtain ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩ := stands
  · obtain ⟨kept, going⟩ := going.other kept other (fun on over => by
      have := (going.bounds.over time).1 over
      have := (goes on).2
      omega) (unheard going.state)
    exact ⟨path, kept, .inl ⟨ps, going⟩⟩
  · obtain ⟨path, kept, done⟩ := done.other kept other (fun on => by
      rw [done.state] at goes
      exact nomatch (goes on).1) later
    exact ⟨path, kept, .inr ⟨why, done⟩⟩

/-- What the tables make of the lookup leaves its story. -/
def Stays (set : Settings) (opened : Nat) (run : List Event) (x x' : Held) : Prop :=
  x'.row.handle = x.row.handle ∧ (x'.row.state = .Free ↔ x.row.state = .Free) ∧
  ∀ h a request, Stands set opened run h a request x → Stands set opened run h a request x'

theorem Stays.refl (x : Held) : Stays set opened run x x := ⟨rfl, .rfl, fun _ _ _ => id⟩

theorem Held.Later.stays (later : x.Later x') : Stays set opened run x x' := by
  obtain ⟨next, more, rfl⟩ := id later
  refine ⟨rfl, .rfl, fun h a request => ?_⟩
  rintro ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩
  · exact ⟨path, kept, .inl ⟨ps, going.later later⟩⟩
  · exact ⟨path, kept, .inr ⟨why, done.state, done.known, done.last, done.cause⟩⟩

theorem Held.Aged.stays (time : timeAt run run.length = opened + now.val)
    (aged : x.Aged now x') : Stays set opened run x x' := by
  have over : x' = x ∨ x.row.state = .Live ∧ ∃ why, x' = x.become (.Ended why) := by
    obtain ⟨over, is_, rfl⟩ := id aged
    cases over with
    | none => exact .inl rfl
    | some why =>
      refine .inr ⟨?_, why, rfl⟩
      cases state : x.row.state <;> simp [lookup.over, state] at is_ ⊢
  refine ⟨?_, ?_, fun h a request => ?_⟩
  · rcases over with rfl | ⟨-, why, rfl⟩ <;> rfl
  · rcases over with rfl | ⟨live, why, rfl⟩
    · rfl
    · simp [Held.become, live]
  · rintro ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩
    · exact ⟨path, kept, (going.aged time aged).imp (⟨_, ·⟩) id⟩
    · obtain rfl | ⟨live, -⟩ := over
      · exact ⟨path, kept, .inr ⟨why, done⟩⟩
      · cases done.state.symm.trans live

theorem Held.Forgot.stays {key : U64} (time : timeAt run run.length = opened + now.val)
    (closed : run[run.length - 1]? = some (.closed key.val)) (forgot : x.Forgot now x' key) :
    Stays set opened run x x' := by
  obtain ⟨count, next, is_, -⟩ := id forgot
  refine ⟨by rw [is_], by rw [is_], fun h a request => ?_⟩
  rintro ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩
  · exact ⟨path, kept, .inl (going.forgot closed forgot time)⟩
  · exact ⟨path, kept, .inr ⟨why, by rw [is_]; exact done.state, done.known, done.last,
      done.cause⟩⟩

variable (set opened run run' out) in
/-- What a step makes of the lookup in one slot: it stays, or its end is still to come. -/
inductive Turn (x x' : Held) : Prop
  | free (was : x.row.state = .Free) (is_ : x'.row.state = .Free)
  | stays (was : x.row.state ≠ .Free) (is_ : x'.row.state ≠ .Free)
      (handle : x'.row.handle = x.row.handle)
      (story : ∀ a request, Stands set opened run x.row.handle.val a request x →
        Stands set opened run' x.row.handle.val a request x')
  | leaves (was : x.row.state ≠ .Free) (is_ : x'.row.state = .Free)
      (out : out = some x.row.handle.val)
      (kept : ∀ a request, Stands set opened run x.row.handle.val a request x →
        ∃ path, Kept set run' x.row.handle.val a request path)

theorem EachSlot.refl {Changed : Held → Held → Prop} (refl : ∀ x, Changed x x) :
    EachSlot held held Changed := fun slot => by
  cases held slot with
  | none => rfl
  | some x => exact ⟨x, rfl, refl x⟩

theorem EachSlot.back {Changed : Held → Held → Prop} (each : EachSlot held held' Changed)
    {slot : Usize} (at_ : held' slot = some x') : ∃ x, held slot = some x ∧ Changed x x' := by
  have here := each slot
  cases was : held slot with
  | none => simp only [was, at_] at here; cases here
  | some x =>
    simp only [was, at_, Option.some.injEq] at here
    obtain ⟨_, rfl, changed⟩ := here
    exact ⟨x, rfl, changed⟩

theorem EachSlot.at {Changed : Held → Held → Prop} (each : EachSlot held held' Changed)
    {slot : Usize} (at_ : held slot = some x) : ∃ x', held' slot = some x' ∧ Changed x x' := by
  simpa only [at_] using each slot

theorem EachSlot.imp {One Two : Held → Held → Prop} (each : EachSlot held held' One)
    (imp : ∀ slot x x', held slot = some x → One x x' → Two x x') : EachSlot held held' Two :=
  fun slot => by
    have here := each slot
    cases was : held slot with
    | none => simpa only [was] using here
    | some x =>
      simp only [was] at here
      exact here.imp fun x' both => ⟨both.1, imp slot x x' was both.2⟩

/-- Only one slot changes. -/
theorem EachSlot.only {Changed : Held → Held → Prop} {slot : Usize} (was : held slot = some x)
    (alone : held' slot = some x' ∧ ∀ other, other ≠ slot → held' other = held other)
    (here : Changed x x') (others : ∀ other y, other ≠ slot → held other = some y → Changed y y) :
    EachSlot held held' Changed := fun other => by
  by_cases same : other = slot
  · subst same
    simp only [was]
    exact ⟨x', alone.1, here⟩
  · cases at_ : held other with
    | none => exact (alone.2 other same).trans at_
    | some y => exact ⟨y, (alone.2 other same).trans at_, others other y same at_⟩

/-- The lookup has no query that it did not have. -/
def Fewer (x x' : Held) : Prop :=
  x'.row.state = .Live → x'.attempts = [] ∨
    x.row.state = .Live ∧ x'.attempts.Sublist x.attempts

theorem Fewer.refl (x : Held) : Fewer x x := fun live => .inr ⟨live, .refl _⟩

/-- Queries leave, and none comes. -/
theorem Ways.fewer (ways : Ways held) (each : EachSlot held held' Fewer) : Ways held' where
  own slot x' at_ live := by
    obtain ⟨x, was, fewer⟩ := each.back at_
    rcases fewer live with none_ | ⟨live, sub⟩
    · rw [none_]; exact .nil
    · exact (ways.own slot x was live).sublist sub
  others slot slot' x' y' apart at_ at' live live' one mem two mem' := by
    obtain ⟨x, was, fewer⟩ := each.back at_
    obtain ⟨y, was', fewer'⟩ := each.back at'
    rcases fewer live with none_ | ⟨live, sub⟩
    · simp [none_] at mem
    rcases fewer' live' with none_ | ⟨live', sub'⟩
    · simp [none_] at mem'
    exact ways.others slot slot' x y apart was was' live live' one (sub.subset mem) two
      (sub'.subset mem')

/-- One lookup sent a query that no other one is like. -/
theorem Ways.sent (ways : Ways held) {slot : Usize} (was : held slot = some x)
    (live : x.row.state = .Live)
    (alone : held' slot = some x' ∧ ∀ other, other ≠ slot → held' other = held other)
    {flight : lookup.Attempt} (more : x'.attempts = x.attempts ++ [flight])
    (new : ∀ other y, held other = some y → y.row.state = .Live → ∀ one ∈ y.attempts,
      Differ one flight) : Ways held' := by
  have back : ∀ other y', held' other = some y' → y'.row.state = .Live → ∃ y,
      held other = some y ∧ y.row.state = .Live ∧
        (y' = y ∧ other ≠ slot ∨ other = slot ∧ y'.attempts = y.attempts ++ [flight]) :=
    fun other y' at_ live' => by
      by_cases same : other = slot
      · subst same
        cases at_.symm.trans alone.1
        exact ⟨x, was, live, .inr ⟨rfl, more⟩⟩
      · exact ⟨y', (alone.2 other same).symm.trans at_, live', .inl ⟨rfl, same⟩⟩
  have flip : ∀ {one two}, Differ one two → Differ two one :=
    fun differ same => (differ same.symm).symm
  constructor
  · intro other y' at_ live'
    obtain ⟨y, at_, live', ⟨rfl, -⟩ | ⟨-, more⟩⟩ := back other y' at_ live'
    · exact ways.own other _ at_ live'
    · rw [more]
      exact List.pairwise_append.2 ⟨ways.own other y at_ live', List.pairwise_singleton _ _,
        fun one mem two mem' => by
          cases List.mem_singleton.1 mem'
          exact new other y at_ live' one mem⟩
  · intro one two y' z' apart at_ at' live₁ live₂ a mem b mem'
    obtain ⟨y, at_, live₁, which⟩ := back one y' at_ live₁
    obtain ⟨z, at', live₂, which'⟩ := back two z' at' live₂
    rcases which with ⟨rfl, -⟩ | ⟨rfl, more⟩ <;> rcases which' with ⟨rfl, -⟩ | ⟨same, more'⟩
    · exact ways.others one two _ _ apart at_ at' live₁ live₂ a mem b mem'
    · rw [more'] at mem'
      rcases List.mem_append.1 mem' with old | new'
      · exact ways.others one two _ _ apart at_ at' live₁ live₂ a mem b old
      · cases List.mem_singleton.1 new'
        exact new one _ at_ live₁ a mem
    · rw [more] at mem
      rcases List.mem_append.1 mem with old | new'
      · exact ways.others one two _ _ apart at_ at' live₁ live₂ a old b mem'
      · cases List.mem_singleton.1 new'
        exact flip (new two _ at' live₂ b mem')
    · exact absurd same.symm apart

/-- The book after a step, in which no lookup is asked for or told its end. -/
theorem Book.next (book : Book set opened run held none) (lookups : LookupsOk set run')
    (known : ∀ a h request, run'[a]? = some (.asked h request) → Live run' h a run'.length →
      run[a]? = some (.asked h request) ∧ Live run h a run.length)
    (each : EachSlot held held' (Turn set opened run run' out)) (ways : Ways held')
    (left : ∀ h, out = some h → ∃ slot x x', held slot = some x ∧ x.row.state ≠ .Free ∧
      x.row.handle.val = h ∧ held' slot = some x' ∧ x'.row.state = .Free) :
    Book set opened run' held' out := by
  have back : ∀ slot x', held' slot = some x' → x'.row.state ≠ .Free → ∃ x, held slot = some x ∧
      x.row.state ≠ .Free ∧ x'.row.handle = x.row.handle ∧
      ∀ a request, Stands set opened run x.row.handle.val a request x →
        Stands set opened run' x.row.handle.val a request x' := fun slot x' at_ used => by
    obtain ⟨x, was, turn⟩ := each.back at_
    cases turn with
    | free _ is_ => exact absurd is_ used
    | leaves _ is_ => exact absurd is_ used
    | stays used _ handle story => exact ⟨x, was, used, handle, story⟩
  refine ⟨lookups, fun slot x' at_ used => ?_, fun a h request asked live => ?_,
    fun slot slot' x' y' at_ at' used used' same => ?_, fun slot x' at_ used is_ => ?_, ways⟩
  · obtain ⟨x, was, used, handle, story⟩ := back slot x' at_ used
    obtain ⟨a, request, stands⟩ := book.stories slot x was used
    exact ⟨a, request, by rw [handle]; exact story a request stands⟩
  · obtain ⟨asked, live⟩ := known a h request asked live
    obtain ⟨slot, x, was, used, rfl⟩ := (book.known a h request asked live).resolve_left nofun
    obtain ⟨x', at_, turn⟩ := each.at was
    cases turn with
    | free free => exact absurd free used
    | leaves _ _ is_ => exact .inl is_
    | stays _ used handle => exact .inr ⟨slot, x', at_, used, by rw [handle]⟩
  · obtain ⟨x, was, used, handle, -⟩ := back slot x' at_ used
    obtain ⟨y, was', used', handle', -⟩ := back slot' y' at' used'
    exact book.apart slot slot' x y was was' used used' (handle ▸ handle' ▸ same)
  · obtain ⟨x, was, used', handle, -⟩ := back slot x' at_ used
    obtain ⟨slot', y, y', was', used'', same, at', free⟩ := left _ is_
    obtain rfl := book.apart slot slot' x y was was' used' used''
      (UScalar.eq_of_val_eq (by rw [same, handle]))
    cases at_.symm.trans at'
    exact used free

/-- The book after a change of the tables alone. -/
theorem Book.tables (book : Book set opened run held none)
    (each : EachSlot held held' (Turn set opened run run out)) (ways : Ways held')
    (left : ∀ h, out = some h → ∃ slot x x', held slot = some x ∧ x.row.state ≠ .Free ∧
      x.row.handle.val = h ∧ held' slot = some x' ∧ x'.row.state = .Free) :
    Book set opened run held' out :=
  book.next book.lookups (fun _ _ _ asked live => ⟨asked, live⟩) each ways left

/-- The book after an event that neither starts nor ends a lookup. -/
theorem Book.snoc (book : Book set opened run held none) (asks : ∀ h request, e ≠ .asked h request)
    (frees : ∀ h, ¬ Frees h e) (mine : ∀ h route s, e = .sent h route s →
      ∃ slot x, held slot = some x ∧ x.row.state ≠ .Free ∧ x.row.handle.val = h)
    (each : EachSlot held held' (Turn set opened run (run ++ [e]) out)) (ways : Ways held')
    (left : ∀ h, out = some h → ∃ slot x x', held slot = some x ∧ x.row.state ≠ .Free ∧
      x.row.handle.val = h ∧ held' slot = some x' ∧ x'.row.state = .Free) :
    Book set opened (run ++ [e]) held' out := by
  refine book.next (book.lookups.snoc (fun a h request asked live => ?_)
    (fun h request is_ => absurd is_ (asks h request)) fun h event => ?_)
    (fun a h request asked live => ?_) each ways left
  · obtain ⟨slot, x, was, used, rfl⟩ := (book.known a h request asked live).resolve_left nofun
    obtain ⟨a', request', stands⟩ := book.stories slot x was used
    obtain rfl := book.lookups.one asked stands.known.1 live stands.known.2
    cases asked.symm.trans stands.known.1
    obtain ⟨x', -, turn⟩ := each.at was
    cases turn with
    | free free => exact absurd free used
    | leaves _ _ _ kept => exact (kept a request stands).elim fun _ kept => kept.ok
    | stays _ _ _ story => exact (story a request stands).kept.elim fun _ kept => kept.ok
  · rcases event with ⟨route, s, is_⟩ | ⟨used, result, is_⟩
    · obtain ⟨slot, x, was, used, rfl⟩ := mine h route s is_
      obtain ⟨a, request, stands⟩ := book.stories slot x was used
      exact ⟨a, request, stands.known⟩
    · exact absurd (.inr ⟨used, result, is_⟩) (frees h)
  · rcases snoc_at asked with ⟨inside, asked⟩ | ⟨-, is_⟩
    · exact ⟨asked, (Same.append run [e]).symm.live le_rfl (live.shorter inside (by simp))⟩
    · exact absurd is_ (asks h request)

/-- A lookup that keeps its story, whatever it is now. -/
theorem Turn.of (stays : Stays set opened run' x x')
    (story : x.row.state ≠ .Free → ∀ h a request, Stands set opened run h a request x →
      Stands set opened run' h a request x) : Turn set opened run run' out x x' := by
  by_cases free : x.row.state = .Free
  · exact .free free (stays.2.1.2 free)
  · exact .stays free (mt stays.2.1.1 free) stays.1 fun a request stands =>
      stays.2.2 _ a request (story free _ a request stands)

variable (e held) in
/-- The event `e` is no answer to a query in flight, and it comes in time for every lookup. -/
structure Passes (now : U64) : Prop where
  goes : GoesOn (run ++ [e]) run.length → ∀ slot x, held slot = some x → x.row.state ≠ .Free →
    x.row.state = .Live ∧ now.val < x.row.deadline.val
  unheard : ∀ slot x, held slot = some x → x.row.state = .Live → ∀ flight ∈ x.attempts,
    Unheard x.row.question e flight
  later : timeAt run run.length ≤ timeAt (run ++ [e]) (run ++ [e]).length

theorem Passes.stands (passes : Passes (run := run) (e := e) (held := held) now)
    (time : timeAt run run.length = opened + now.val) {slot : Usize} (at_ : held slot = some x)
    (used : x.row.state ≠ .Free) (other : Other h e) (stands : Stands set opened run h a request x) :
    Stands set opened (run ++ [e]) h a request x :=
  stands.other other time (fun goes => passes.goes goes slot x at_ used)
    (passes.unheard slot x at_) passes.later

/-- An event that is about no lookup. -/
theorem Book.passes (book : Book set opened run held none) (others : ∀ h, Other h e)
    (asks : ∀ h request, e ≠ .asked h request)
    (passes : Passes (run := run) (e := e) (held := held) now)
    (time : timeAt run run.length = opened + now.val)
    (each : EachSlot held held' (Stays set opened (run ++ [e]))) (ways : Ways held') :
    Book set opened (run ++ [e]) held' none :=
  book.snoc asks (fun h => (others h).frees) (fun h _ _ is_ => absurd is_ ((others h).sent _ _))
    (each.imp fun _ _ _ at_ stays => .of stays fun used h _ _ =>
      passes.stands time at_ used (others h)) ways nofun

/-- An event that is about the lookup at `slot`. -/
theorem Book.acts (book : Book set opened run held none) {slot : Usize} (at_ : held slot = some x)
    (used : x.row.state ≠ .Free)
    (alone : held' slot = some x' ∧ ∀ other, other ≠ slot → held' other = held other)
    (frees : ∀ h, ¬ Frees h e) (asks : ∀ h request, e ≠ .asked h request)
    (mine : ∀ h route s, e = .sent h route s → h = x.row.handle.val)
    (turn : Turn set opened run (run ++ [e]) out x x')
    (others : ∀ other y, held other = some y → y.row.state ≠ .Free → other ≠ slot →
      y.row.handle.val ≠ x.row.handle.val → ∀ a request,
        Stands set opened run y.row.handle.val a request y →
          Stands set opened (run ++ [e]) y.row.handle.val a request y) (ways : Ways held')
    (left : ∀ h, out = some h → h = x.row.handle.val ∧ x'.row.state = .Free) :
    Book set opened (run ++ [e]) held' out := by
  refine book.snoc asks frees (fun h route s is_ => ⟨slot, x, at_, used, (mine h route s is_).symm⟩)
    (.only at_ alone turn fun other y apart at' => ?_) ways fun h is_ => ?_
  · by_cases free : y.row.state = .Free
    · exact .free free free
    · refine .stays free free rfl (others other y at' free apart fun same => apart ?_)
      exact book.apart other slot y x at' at_ free used (UScalar.eq_of_val_eq same)
  · obtain ⟨rfl, free⟩ := left h is_
    exact ⟨slot, x, x', at_, used, rfl, alone.1, free⟩

/-- The lookup at `slot` leaves the tables. Its end is still to come. -/
theorem Book.leaves (book : Book set opened run held none) {slot : Usize}
    (at_ : held slot = some x) (used : x.row.state ≠ .Free)
    (alone : held' slot = some (x.become .Free) ∧
      ∀ other, other ≠ slot → held' other = held other) :
    Book set opened run held' (some x.row.handle.val) :=
  book.tables (.only at_ alone (.leaves used rfl rfl fun _ _ => Stands.kept)
      fun _ _ _ _ => .of (.refl _) fun _ _ _ _ => id)
    (book.ways.fewer (.only at_ alone (fun live => by cases live) fun _ y _ _ => .refl y))
    fun _ is_ => ⟨slot, x, _, at_, used, Option.some.inj is_, alone.1, rfl⟩

/-- The end of the lookup that left. -/
theorem Book.ends (book : Book set opened run held (some h)) (frees : Frees h e)
    (time : timeAt run run.length = opened + now.val) (asked : run[a]? = some (.asked h request))
    (live : Live run h a run.length) (ok : LookupOk set (run ++ [e]) h a request) :
    Book set opened (run ++ [e]) held none := by
  have shape : e = .cancelled h ∨ ∃ used result, e = .ended h used result := frees
  have others : ∀ h', h' ≠ h → Other h' e := fun h' apart => by
    rcases shape with rfl | ⟨used, result, rfl⟩ <;> constructor <;>
      simp [Frees, Ne.symm apart]
  have asks : ∀ h request, e ≠ .asked h request := by
    rcases shape with rfl | ⟨used, result, rfl⟩ <;> simp
  have passes : Passes (run := run) (e := e) (held := held) now := by
    rcases shape with rfl | ⟨used, result, rfl⟩ <;>
      exact ⟨fun goes => by simp [GoesOn] at goes, fun _ _ _ _ _ _ _ _ _ _ got => (nomatch got),
        by simp [timeAt_snoc]⟩
  have there : ∀ slot x, held slot = some x → x.row.state ≠ .Free → ∀ a request,
      Stands set opened run x.row.handle.val a request x →
        Stands set opened (run ++ [e]) x.row.handle.val a request x :=
    fun slot x at_ used a request => passes.stands time at_ used
      (others _ fun same => book.away slot x at_ used (by rw [same]))
  have known : ∀ a h' request, run[a]? = some (.asked h' request) → Live run h' a run.length →
      h' ≠ h → ∃ slot x, held slot = some x ∧ x.row.state ≠ .Free ∧ x.row.handle.val = h' :=
    fun a h' request asked live apart => (book.known a h' request asked live).resolve_left
      fun same => apart (Option.some.inj same).symm
  constructor
  · refine book.lookups.snoc (fun a' h' request' asked' live' => ?_)
      (fun h request is_ => absurd is_ (asks h request)) fun h' event => ?_
    · by_cases same : h' = h
      · subst same
        obtain rfl := book.lookups.one asked asked' live live'
        cases asked.symm.trans asked'
        exact ok
      · obtain ⟨slot, x, at_, used, rfl⟩ := known a' h' request' asked' live' same
        obtain ⟨b, request'', stands⟩ := book.stories slot x at_ used
        obtain rfl := book.lookups.one asked' stands.known.1 live' stands.known.2
        cases asked'.symm.trans stands.known.1
        exact (there slot x at_ used _ _ stands).kept.elim fun _ kept => kept.ok
    · obtain rfl : h' = h := by
        rcases shape with rfl | ⟨_, _, rfl⟩ <;> rcases event with ⟨_, _, is_⟩ | ⟨_, _, is_⟩ <;>
          cases is_
        rfl
      exact ⟨a, request, asked, live⟩
  · exact fun slot x at_ used => (book.stories slot x at_ used).imp fun a =>
      .imp fun request => there slot x at_ used a request
  · intro a' h' request' asked' live'
    rcases snoc_at asked' with ⟨inside, asked'⟩ | ⟨-, is_⟩
    · refine .inr (known a' h' request' asked' ((Same.append run [e]).symm.live le_rfl
        (live'.shorter inside (by simp))) ?_)
      rintro rfl
      exact live'.2 run.length e inside (by simp) (by simp) frees
    · exact absurd is_ (asks _ _)
  · exact book.apart
  · exact fun _ _ _ _ => nofun
  · exact book.ways

/-- A lookup is asked for, and gets the slot. -/
theorem Book.asks (book : Book set opened run held none) {slot : Usize} (at_ : held slot = some x)
    (free : x.row.state = .Free)
    (alone : held' slot = some x' ∧ ∀ other, other ≠ slot → held' other = held other)
    (used : x'.row.state ≠ .Free) (none_ : x'.attempts = [])
    (new : ∀ other y, held other = some y → y.row.state ≠ .Free → y.row.handle ≠ x'.row.handle)
    (time : timeAt run run.length = opened + now.val)
    (stands : Stands set opened (run ++ [.asked x'.row.handle.val request]) x'.row.handle.val
      run.length request x') :
    Book set opened (run ++ [.asked x'.row.handle.val request]) held' none := by
  have passes : Passes (run := run) (e := .asked x'.row.handle.val request) (held := held) now :=
    ⟨fun goes => by simp [GoesOn] at goes, fun _ _ _ _ _ _ _ _ _ _ got => (nomatch got),
      by simp [timeAt_snoc]⟩
  have back : ∀ other y, held' other = some y → y.row.state ≠ .Free → other = slot ∧ y = x' ∨
      other ≠ slot ∧ held other = some y := fun other y at' _ => by
    by_cases same : other = slot
    · subst same; exact .inl ⟨rfl, Option.some.inj (at'.symm.trans alone.1)⟩
    · exact .inr ⟨same, (alone.2 other same).symm.trans at'⟩
  have there : ∀ other y, held other = some y → y.row.state ≠ .Free → ∀ a request',
      Stands set opened run y.row.handle.val a request' y →
        Stands set opened (run ++ [.asked x'.row.handle.val request]) y.row.handle.val a request'
          y :=
    fun other y at' used a request' => passes.stands time at' used
      ⟨by simp, by simp, by simp, by simp [Frees]⟩
  constructor
  · refine book.lookups.snoc (fun a h request' asked live => ?_) (fun h request' is_ => ?_) (by simp)
    · obtain ⟨other, y, at', used, rfl⟩ := (book.known a h request' asked live).resolve_left nofun
      obtain ⟨b, request'', stands⟩ := book.stories other y at' used
      obtain rfl := book.lookups.one asked stands.known.1 live stands.known.2
      cases asked.symm.trans stands.known.1
      exact (there other y at' used _ _ stands).kept.elim fun _ kept => kept.ok
    · cases is_
      refine ⟨stands.kept.elim fun _ kept => kept.ok, fun a request' asked live => ?_⟩
      obtain ⟨other, y, at', used, same⟩ := (book.known a _ request' asked live).resolve_left nofun
      exact new other y at' used (UScalar.eq_of_val_eq same)
  · intro other y at' used
    rcases back other y at' used with ⟨rfl, rfl⟩ | ⟨-, at'⟩
    · exact ⟨_, _, stands⟩
    · exact (book.stories other y at' used).imp fun a => .imp fun _ => there other y at' used a _
  · intro a h request' asked live
    rcases snoc_at asked with ⟨inside, asked⟩ | ⟨-, is_⟩
    · obtain ⟨other, y, at', used, same⟩ := (book.known a h request' asked
        ((Same.append run _).symm.live le_rfl (live.shorter inside (by simp)))).resolve_left nofun
      refine .inr ⟨other, y, (alone.2 other ?_).trans at', used, same⟩
      rintro rfl
      cases at_.symm.trans at'
      exact used free
    · cases is_
      exact .inr ⟨slot, x', alone.1, used, rfl⟩
  · intro one two y z at₁ at₂ used₁ used₂ same
    rcases back one y at₁ used₁ with ⟨rfl, rfl⟩ | ⟨-, at₁⟩ <;>
      rcases back two z at₂ used₂ with ⟨rfl, rfl⟩ | ⟨-, at₂⟩
    · rfl
    · exact absurd same.symm (new two z at₂ used₂)
    · exact absurd same (new one y at₁ used₁)
    · exact book.apart one two y z at₁ at₂ used₁ used₂ same
  · exact fun _ _ _ _ => nofun
  · exact book.ways.fewer (.only at_ alone (fun _ => .inl none_) fun _ y _ _ => .refl y)

end DnsResolver
