import DnsEngine.Lemmas.Resolver.Story.Other

/-! # What the resolver does to a lookup without an event of its own -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x x' : Held} {ps : List Nat} {now : U64}

theorem Going.last (going : Going set opened run h a request path x ps) :
    LastHere run h a request path := fun p route s after sent _ => by
  refine (going.flying.gone p route s after sent).imp_left fun mem => ?_
  obtain ⟨_, -, flies⟩ := pairs_mem going.flying.flights mem
  exact flies.1

/-- A lookup that goes on ends for a cause of its own. -/
theorem Going.lapse (going : Going set opened run h a request path x ps) {why : Failure}
    (own : ¬ FromReply why) (lapsed : Lapsed set run h a request) :
    Done set run h a request path (x.become (.Ended why)) why :=
  ⟨rfl, going.known, going.last, .inl ⟨own, lapsed⟩⟩

/-- The time of a lookup is over when its row says so. -/
theorem Bounds.over (bounds : Bounds set opened run a request x)
    (time : timeAt run run.length = opened + now.val) :
    TimeOver set run a request run.length ↔ x.row.deadline.val ≤ now.val := by
  have := bounds.start
  have := bounds.deadline
  unfold TimeOver
  omega

/-- The last query of a lookup that is due had its wait. -/
theorem WaitsTo.waited {next : Nat} (waits : WaitsTo set run h a request (opened + next))
    (time : timeAt run run.length = opened + now.val) (due : next ≤ now.val) :
    Waited set run h a request.question run.length := fun p route s after _ sent last =>
  (waits p route s after sent last).imp_left (by omega)

/-- The clock came to `now`. -/
theorem Going.aged (going : Going set opened run h a request path x ps)
    (time : timeAt run run.length = opened + now.val) (aged : x.Aged now x') :
    Going set opened run h a request path x' ps ∨
      ∃ why, Done set run h a request path x' why := by
  obtain ⟨over, is_, rfl⟩ := aged
  obtain ⟨over', is', timeout, exhausted, goes, -⟩ := over_rfc x.row now going.state
  cases DnsEffect.Lib.ok_inj (is_.symm.trans is')
  by_cases late : x.row.deadline.val ≤ now.val
  · obtain rfl := timeout.2 late
    exact .inr ⟨_, going.lapse (by simp [FromReply]) (.inl ((going.bounds.over time).2 late))⟩
  by_cases spent : x.row.remaining.val = 0 ∧ x.row.next.val ≤ now.val
  · obtain rfl := exhausted.2 ⟨Nat.lt_of_not_le late, spent⟩
    refine .inr ⟨_, going.lapse (by simp [FromReply]) (.inr (.inr (.inr
      ⟨going.next.waited time spent.2, ?_⟩)))⟩
    simpa [spent.1] using going.working.costs
  · obtain rfl := goes.2 ⟨Nat.lt_of_not_le late, spent⟩
    exact .inl going

/-- A lookup that only waits longer. -/
theorem Going.later (going : Going set opened run h a request path x ps) (later : x.Later x') :
    Going set opened run h a request path x' ps := by
  obtain ⟨next, more, -, rfl⟩ := later
  exact { going with
    bounds := ⟨going.bounds.start, going.bounds.deadline, going.bounds.tcpFirst,
      going.bounds.needs, going.bounds.edns⟩
    flying := ⟨going.flying.order, going.flying.flights, going.flying.gone, going.flying.ways,
      going.flying.offers, going.flying.clear, going.flying.plain⟩
    serving := ⟨going.serving.servers, going.serving.removed⟩
    next := fun p route s after sent last =>
      (going.next p route s after sent last).imp_left fun wait => by simp; omega }

theorem on_connection {key : U64} {flight : lookup.Attempt} :
    onConnection key flight = true ↔ wayOf flight.route = .tcp key.val := by
  unfold onConnection wayOf
  split <;> rename_i route <;> simp [route, UScalar.eq_equiv]

/-- The connection `key` is lost, as the last event says, and the queries on it. -/
theorem Going.forgot {key : U64} (going : Going set opened run h a request path x ps)
    (closed : run[run.length - 1]? = some (.closed key.val)) (forgot : x.Forgot now x' key)
    (time : timeAt run run.length = opened + now.val) :
    ∃ ps, Going set opened run h a request path x' ps := by
  obtain ⟨count, next, rfl, next_⟩ := forgot
  obtain ⟨ps', sub, flights, rest⟩ :=
    pairs_filter going.flying.flights fun flight => !onConnection key flight
  have lost : ∀ p s, run[p]? = some (.sent h (.tcp key.val) s) →
      Lost run (.tcp key.val) p run.length := fun p s sent => by
    have inside := (List.getElem?_eq_some_iff.1 sent).1
    refine ⟨key.val, run.length - 1, rfl, ?_, by omega, closed⟩
    by_contra far
    obtain rfl : p = run.length - 1 := by omega
    rw [closed] at sent; cases sent
  have gone : ∀ p ∈ ps, p ∈ ps' ∨ ∃ s, run[p]? = some (.sent h (.tcp key.val) s) := fun p mem => by
    refine (rest p mem).imp_right fun ⟨flight, _, ⟨_, _, ⟨s, _, sent, _⟩, _⟩, on⟩ => ?_
    exact ⟨s, on_connection.1 (by simpa using on) ▸ sent⟩
  have fate : ∀ p route s, a < p → run[p]? = some (.sent h route s) → p ∈ ps' ∨
      Moved run h a request.question p run.length ∨ Lost run route p run.length := by
    intro p route s after sent
    rcases going.flying.gone p route s after sent with mem | fate
    · refine (gone p mem).imp_right fun ⟨s', sent'⟩ => .inr ?_
      rw [sent'] at sent
      cases sent
      exact lost p _ sent'
    · exact .inr fate
  refine ⟨ps', { going with
    bounds := ⟨going.bounds.start, going.bounds.deadline, going.bounds.tcpFirst,
      going.bounds.needs, going.bounds.edns⟩
    flying := ⟨going.flying.order.sublist sub, flights, fate,
      fun flight mem => going.flying.ways flight (List.mem_filter.1 mem).1,
      fun flight mem => going.flying.offers flight (List.mem_filter.1 mem).1,
      fun udp p route s after sent => ?_, going.flying.plain⟩
    serving := ⟨going.serving.servers, going.serving.removed⟩
    next := fun p route s after sent last => ?_ }⟩
  · rcases going.flying.clear udp p route s after sent with mem | rest
    · refine .inl ((rest p mem).resolve_right fun ⟨flight, mem, _, on⟩ => ?_)
      have over := (going.flying.ways flight mem).1
        (way_tcp.1 ⟨_, on_connection.1 (by simpa using on)⟩)
      exact absurd (udp.symm.trans over) nofun
    · exact .inr rest
  · split at next_ <;> subst next_
    · rename_i on
      rcases fate p route s after sent with mem | fate
      · obtain ⟨flight, at_, on⟩ : ∃ f, x.attempts.getLast? = some f ∧ onConnection key f = true :=
          by simpa [Option.any_eq_true] using on
        obtain ⟨q, last', _, _, ⟨s', _, sent', _⟩, _⟩ := pairs_last going.flying.flights at_
        rw [on_connection.1 on] at sent'
        have upto : p ≤ q := by
          rcases List.eq_nil_or_concat ps with rfl | ⟨front, end_, rfl⟩
          · simp at last'
          · obtain rfl : end_ = q := by simpa using last'
            have order := going.flying.order
            rw [List.concat_eq_append] at sub order
            rcases List.mem_append.1 (sub.subset mem) with mem | mem
            · exact ((List.pairwise_append.1 order).2.2 p mem _ (by simp)).le
            · simp at mem; omega
        rcases Nat.lt_or_eq_of_le upto with before | rfl
        · exact absurd sent' (last q _ s' before (List.getElem?_eq_some_iff.1 sent').1)
        · rw [sent'] at sent
          cases sent
          exact .inr (.inr (lost p _ sent'))
      · exact .inr fate
    · exact going.next p route s after sent last

end DnsResolver
