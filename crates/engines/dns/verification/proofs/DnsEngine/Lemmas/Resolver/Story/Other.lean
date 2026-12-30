import DnsEngine.Lemmas.Resolver.Story.Quiet

/-! # An event that is not about the lookup

A clock, a draw, a reply to another query, a connection, or an event of another lookup
leaves the story of a lookup as it is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x : Held} {e : Event} {ps : List Nat}

/-- The event `e` is not about the lookup with the handle `h`. -/
structure Other (h : Nat) (e : Event) : Prop where
  sent : ∀ route s, e ≠ .sent h route s
  connect : ∀ server, e ≠ .connect h server
  reduced : e ≠ .reduced h
  frees : ¬ Frees h e

/-- The resolver goes on with the event `e` only when the lookup asked at `a` is not over. -/
def InTime (set : Settings) (run : List Event) (a : Nat) (request : Request) (e : Event) :
    Prop :=
  GoesOn (run ++ [e]) run.length → ¬ TimeOver set run a request run.length

theorem InTime.snoc (inTime : InTime set run a request e) (young : a < run.length)
    (goes : GoesOn (run ++ [e]) run.length) :
    ¬ TimeOver set (run ++ [e]) a request run.length := fun over =>
  inTime goes ((Same.append run [e]).symm.timeOver le_rfl young.le over)

theorem Other.place (other : Other h e) (inTime : InTime set run a request e)
    (young : a < run.length) : PlaceOk set (run ++ [e]) h a request path run.length := by
  have at_ : (run ++ [e])[run.length]? = some e := by simp
  constructor
  · intro route s sent
    exact absurd (Option.some.inj (at_.symm.trans sent)) (other.sent route s)
  · refine ⟨inTime.snoc young, fun spends => ?_⟩
    rcases spends with ⟨route, s, sent⟩ | ⟨server, connect⟩
    · exact absurd (Option.some.inj (at_.symm.trans sent)) (other.sent route s)
    · exact absurd (Option.some.inj (at_.symm.trans connect)) (other.connect server)
  · intro result ended
    exact absurd (.inr ⟨_, _, Option.some.inj (at_.symm.trans ended)⟩) other.frees
  · intro r result ended
    exact absurd (.inr ⟨_, _, Option.some.inj (at_.symm.trans ended)⟩) other.frees

theorem Other.spends (other : Other h e) : ¬ Spends (run ++ [e]) h a run.length := by
  rintro ⟨-, ⟨route, s, at_⟩ | ⟨server, at_⟩ | at_⟩ <;>
    have is_ := Option.some.inj ((show (run ++ [e])[run.length]? = some e by simp).symm.trans at_)
  exacts [other.sent route s is_, other.connect server is_, other.reduced is_]

/-- With no reply to go on from, the path stays. -/
theorem Kept.stays (kept : Kept set run h a request path) (known : Known run h a request path)
    (other : Other h e) (inTime : InTime set run a request e)
    (stays : ∀ p r t, Usable set (run ++ [e]) h a request p run.length r →
      LeadsTo request.question (path.name request.question run.length) r t →
      ¬ OneCanonical request.question (path.name request.question run.length) r) :
    Kept set (run ++ [e]) h a request path := by
  simpa using kept.snoc (next := []) (fun _ => {
    steps := by simp
    follows := fun p r t use leads one => absurd one (stays p r t use leads)
    avoids := fun route s sent => absurd sent (other.sent route s)
    place := other.place inTime known.young }) fun _ => rfl

/-- The lookup uses the new event, a reply that leads on. -/
theorem Kept.onward (kept : Kept set run h a request path) (known : Known run h a request path)
    (other : Other h e) (inTime : InTime set run a request e) {r : Dns.Message} {t : Dns.Name}
    (use : Uses (run ++ [e]) h a path run.length r)
    (leads : LeadsTo request.question (path.name request.question run.length) r t) :
    Kept set (run ++ [e]) h a request (path ++ [⟨run.length, r, t⟩]) ∧
      Known (run ++ [e]) h a request (path ++ [⟨run.length, r, t⟩]) := by
  refine ⟨kept.snoc (fun _ => {
    steps := by
      simp only [List.mem_singleton, forall_eq, true_and]
      exact ⟨use, leads⟩
    follows := by simp
    avoids := fun route s sent => absurd sent (other.sent route s)
    place := other.place inTime known.young }) (fun dead => absurd known.live dead),
    (known.snoc other.frees).asked, (known.snoc other.frees).live,
    fun step mem => ?_, fun step mem => ?_⟩ <;>
  rcases List.mem_append.1 mem with mem | mem
  · exact known.after step mem
  · simp at mem; simp [mem, known.young]
  · have := known.old step mem; simp; omega
  · simp at mem; simp [mem]

theorem LastHere.snoc (known : Known run h a request path) (last : LastHere run h a request path)
    (quiet : ∀ route s, e ≠ .sent h route s) : LastHere (run ++ [e]) h a request path := by
  have same := Same.append run [e]
  have low : run.length ≤ (run ++ [e]).length := by simp
  intro p route s after sent none_
  rw [snoc_length] at none_
  rw [known.since]
  rcases snoc_at sent with ⟨-, sent⟩ | ⟨-, is_⟩
  · exact (last p route s after sent none_.before).imp_right (.imp
      (fun moved => (same.moved le_rfl moved).mono low)
      fun lost => (same.lost le_rfl lost).mono low)
  · exact absurd is_ (quiet route s)

/-- A lookup that goes on, after an event that is not about it. -/
theorem Going.other (kept : Kept set run h a request path)
    (going : Going set opened run h a request path x ps) (other : Other h e)
    (inTime : InTime set run a request e)
    (unheard : ∀ flight ∈ x.attempts, Unheard x.row.question e flight) :
    Kept set (run ++ [e]) h a request path ∧
      Going set opened (run ++ [e]) h a request path x ps := by
  have known := going.known
  have none_ : ∀ p r, ¬ Usable set (run ++ [e]) h a request p run.length r :=
    fun p r use => going.flying.unusable unheard use
  refine ⟨?_, going.state, known.snoc other.frees, going.asking.snoc known, going.bounds.snoc known,
    going.flying.snoc known other.sent unheard, going.working.snoc other.spends,
    going.serving.snoc (fun s mem => ⟨s, mem, rfl, id, .inl⟩) fun p r use => (none_ p r use).elim,
    going.counted.snoc known fun s mem => ⟨s, mem, rfl, rfl, rfl⟩,
    going.next.snoc other.sent le_rfl, going.tcp.trans (known.overTcp ?_).symm,
    going.pending.snoc (fun server is_ => absurd is_ (other.connect server)) fun _ => .inl⟩
  · exact kept.stays known other inTime fun p r _ use => (none_ p r use).elim
  · intro udp p host server s r after first cut
    rcases first.snoc with ⟨low, -⟩ | ⟨-, sent, -, -, ⟨octets, is_, answers⟩, none_⟩
    · omega
    rcases going.flying.clear (by simpa [← going.tcp] using udp) p _ s after sent with
      mem | ⟨j, r', -, before, -, ⟨octets', at_, answers'⟩, -⟩ | refused
    · obtain ⟨flight, mem, -, -, ⟨s', by_, sent', -⟩, -⟩ := pairs_mem going.flying.flights mem
      rw [sent'] at sent
      injection Option.some.inj sent with _ way same
      subst same
      rw [← way] at is_ answers
      exact absurd answers (unheard flight mem _ r octets by_ is_)
    · exact absurd answers' (none_ j r' octets' before at_)
    · exact refused

theorem TimeOver.snoc (young : a < run.length)
    (later : timeAt run run.length ≤ timeAt (run ++ [e]) (run ++ [e]).length)
    (over : TimeOver set run a request run.length) :
    TimeOver set (run ++ [e]) a request (run ++ [e]).length := by
  have start := (Same.append run [e]).timeAt young.le
  unfold TimeOver at over ⊢
  rw [start]
  omega

theorem Lapsed.snoc (young : a < run.length)
    (later : timeAt run run.length ≤ timeAt (run ++ [e]) (run ++ [e]).length)
    (quiet : ∀ route s, e ≠ .sent h route s) (lapsed : Lapsed set run h a request) :
    Lapsed set (run ++ [e]) h a request := by
  have same := Same.append run [e]
  have low : run.length ≤ (run ++ [e]).length := by simp
  refine lapsed.imp (.snoc young later) (.imp ?_ (.imp ?_ (.imp ?_ ?_)))
  · rintro ⟨p, j, route, s, r, before, last, first, cause⟩
    exact ⟨p, j, route, s, r, by omega, by rw [snoc_length]; exact last.snoc quiet,
      same.firstReply before first, cause⟩
  · exact fun failed server mem => (same.failed le_rfl (failed server mem)).mono low
  · intro waited p route s after before sent last
    rw [snoc_length] at last
    rcases snoc_at sent with ⟨inside, sent⟩ | ⟨-, is_⟩
    · rw [same.timeAt inside.le]
      refine (waited p route s after inside sent last.before).imp (by omega) (.imp ?_ ?_)
      · exact fun moved => (same.moved le_rfl moved).mono low
      · exact fun lost => (same.lost le_rfl lost).mono low
    · exact absurd is_ (quiet route s)
  · exact fun many => (Same.many (fun k low => same.costs low) many).mono low le_rfl

/-- A lookup that has ended, after an event that is not about it. A reply that it had to take
while it went on may still lead it to a new name. -/
theorem Done.other {why : Failure} (kept : Kept set run h a request path)
    (done : Done set run h a request path x why) (other : Other h e)
    (inTime : InTime set run a request e)
    (later : timeAt run run.length ≤ timeAt (run ++ [e]) (run ++ [e]).length) :
    ∃ path, Kept set (run ++ [e]) h a request path ∧
      Done set (run ++ [e]) h a request path x why := by
  have known := done.known
  have same := Same.append run [e]
  have low : run.length ≤ (run ++ [e]).length := by simp
  by_cases leads : ∃ p r target, Usable set (run ++ [e]) h a request p run.length r ∧
      LeadsTo request.question (path.name request.question run.length) r target ∧
      OneCanonical request.question (path.name request.question run.length) r
  · obtain ⟨p, r, target, use, leads, one⟩ := leads
    obtain ⟨route, s, first, found, -⟩ := use.reply
    obtain ⟨-, sent, after, before, -, -⟩ | ⟨low, -⟩ := first.snoc.symm
    swap; · omega
    have quiet : NoQuery run h p run.length := same.symm.noQuery le_rfl use.last
    have since : path.since a run.length < p := by
      rcases done.last p route s after sent quiet with since | moved | lost
      · exact since
      · exact absurd (same.moved le_rfl moved) use.alone
      · exact absurd (same.lost le_rfl lost) found
    have lapsed := done.cause.resolve_right
      fun ⟨_, r', p', j, route', s', _, before', _, first', well, quiet', _⟩ => by
        have sooner : p < j := by
          by_contra late
          obtain ⟨-, -, -, ⟨octets, got, -⟩, -⟩ := first'
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 late) with late | rfl
          · exact quiet' p route s late before sent
          · rw [got] at sent; cases sent
        exact use.alone ⟨j, p', route', s', r', sooner, before', same.firstReply before' first',
          .inr well⟩
    obtain ⟨kept', known'⟩ := kept.onward known other inTime
      ⟨use.live, use.whole, p, route, s, since, first⟩ leads
    refine ⟨_, kept', done.state, known', ?_, ?_⟩
    · intro p' route' s' after' sent' last
      rw [snoc_length] at last
      rcases snoc_at sent' with ⟨inside, sent'⟩ | ⟨-, is_⟩
      · right; left
        obtain rfl : p' = p := by
          rcases Nat.lt_trichotomy p' p with low | same | high
          · exact absurd sent (last.before p route s low before)
          · exact same
          · exact absurd sent' (quiet p' route' s' high inside)
        exact ⟨run.length, p', route, s, r, before, by simp, first, .inl rfl⟩
      · exact absurd is_ (other.sent route' s')
    · exact .inl ⟨lapsed.1, lapsed.2.snoc known.young later other.sent⟩
  · refine ⟨path, kept.stays known other inTime
        fun p r t use way one => leads ⟨p, r, t, use, way, one⟩,
      done.state, known.snoc other.frees, done.last.snoc known other.sent, ?_⟩
    refine done.cause.imp (.imp_right (.snoc known.young later other.sent)) (.imp_right ?_)
    rintro ⟨r, p, j, route, s, after, before, use, first, well, quiet, tells⟩
    refine ⟨r, p, j, route, s, by rwa [known.since], by omega, same.uses before use,
      same.firstReply before first, well, by rw [snoc_length]; exact quiet.snoc other.sent, ?_⟩
    unfold Means at tells ⊢
    rwa [known.name]

end DnsResolver
