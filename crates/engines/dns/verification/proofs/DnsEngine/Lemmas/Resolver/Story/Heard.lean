import DnsEngine.Lemmas.Resolver.Story.Other

/-! # A reply to a query in flight -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- The event `e` is the reply `m`, which answers the query `s`, sent at place `p`: `flight`, at
`place` among those in flight. It answers no other one. -/
structure Heard (run : List Event) (e : Event) (h : Nat) (x : Held) (ps : List Nat)
    (place p : Nat) (flight : lookup.Attempt) (s : Sent) (m : Dns.Message) : Prop where
  asked : x.attempts[place]? = some flight
  went : ps[place]? = some p
  by_ : SentBy x.row.question flight s
  sent : run[p]? = some (.sent h (wayOf flight.route) s)
  got : ∃ octets, e = .received (wayOf flight.route) m octets ∧
    Answers s (wayOf flight.route) m octets
  others : ∀ k flight', x.attempts[k]? = some flight' → k ≠ place →
    Unheard x.row.question e flight'

variable {set : Settings} {opened : Nat} {run : List Event} {e : Event} {h a : Nat}
  {request : Request} {path : Path} {x : Held} {ps : List Nat} {place p : Nat}
  {flight : lookup.Attempt} {s : Sent} {m : Dns.Message}

theorem Heard.other (heard : Heard run e h x ps place p flight s m) : Other h e := by
  obtain ⟨octets, rfl, -⟩ := heard.got
  constructor <;> simp [Frees]

theorem Heard.inTime (heard : Heard run e h x ps place p flight s m) :
    InTime set run a request e := fun goes => by
  obtain ⟨octets, rfl, -⟩ := heard.got
  simp [GoesOn] at goes

/-- The new event is this reply and no other one. -/
theorem Heard.same (heard : Heard run e h x ps place p flight s m) {p' : Nat} {route : Route}
    {s' : Sent} {r : Dns.Message}
    (first : FirstReply (run ++ [e]) h a p' run.length route s' r) :
    route = wayOf flight.route ∧ r = m := by
  obtain ⟨_, is_, -⟩ := heard.got
  obtain ⟨-, -, -, ⟨_, got, -⟩, -⟩ := first
  simp only [List.getElem?_concat_length, Option.some.injEq, is_] at got
  cases got
  exact ⟨rfl, rfl⟩

/-- There is a query for each reply that the lookup takes. -/
theorem Going.heard (going : Going set opened run h a request path x ps) {octets : Nat}
    (asked : x.attempts[place]? = some flight)
    (answers : ∃ s, SentBy x.row.question flight s ∧ Answers s (wayOf flight.route) m octets)
    (others : ∀ k flight', x.attempts[k]? = some flight' → k ≠ place →
      Unheard x.row.question (.received (wayOf flight.route) m octets) flight') :
    ∃ p s, Heard run (.received (wayOf flight.route) m octets) h x ps place p flight s m := by
  obtain ⟨s, by_, answers⟩ := answers
  obtain ⟨p, at_, -, -, ⟨s', by', sent, -⟩, -⟩ := pairs_at going.flying.flights.flip asked
  cases by_.unique by'
  exact ⟨p, s, asked, at_, by_, sent, ⟨octets, rfl, answers⟩, others⟩

section

variable (going : Going set opened run h a request path x ps)
  (heard : Heard run e h x ps place p flight s m)
include going heard

theorem Heard.here : path.since a run.length < p ∧ a < p ∧ p < run.length ∧
    ∃ server, x.servers[flight.server.val]? = some server ∧
      GoesTo run p epOf(server.remote) (wayOf flight.route) := by
  obtain ⟨_, at_, after, -, -, goes⟩ := pairs_at going.flying.flights heard.went
  cases heard.asked.symm.trans at_
  exact ⟨after, (going.known.start_le _).trans_lt after,
    (List.getElem?_eq_some_iff.1 heard.sent).1, goes⟩

theorem Heard.first : FirstReply (run ++ [e]) h a p
    run.length (wayOf flight.route) s m := by
  obtain ⟨-, after, inside, -⟩ := heard.here going
  obtain ⟨_, at_, -, -, ⟨s', by', sent, none_⟩, -⟩ := pairs_at going.flying.flights heard.went
  cases heard.asked.symm.trans at_
  cases by'.unique heard.by_
  obtain ⟨octets, is_, answers⟩ := heard.got
  refine ⟨after, inside, (List.getElem?_append_left inside).trans heard.sent,
    ⟨octets, by simp [is_], answers⟩, fun k r octets' late low got => ?_⟩
  exact none_ k r octets' late ((List.getElem?_append_left low).symm.trans got)

/-- Of the queries in flight, the reply is the first one to that query only. -/
theorem Heard.only {p' : Nat} (mem : p' ∈ ps) {route : Route} {s' : Sent} {r : Dns.Message}
    (first : FirstReply (run ++ [e]) h a p' run.length
      route s' r) : p' = p ∧ route = wayOf flight.route ∧ s' = s ∧ r = m := by
  obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨flight', at_', -, -, ⟨s₁, by_, sent, -⟩, -⟩ := pairs_at going.flying.flights at_
  rcases first.snoc with ⟨low, -⟩ | ⟨-, sent', -, -, ⟨octets', is_, answers⟩, -⟩
  · omega
  obtain ⟨_, is', -⟩ := heard.got
  cases is_.symm.trans is'
  rw [sent] at sent'
  injection Option.some.inj sent' with _ same same'
  subst same'
  by_cases here : k = place
  · subst here
    cases heard.asked.symm.trans at_'
    exact ⟨Option.some.inj (at_.symm.trans heard.went), rfl, by_.unique heard.by_, rfl⟩
  · exact absurd (same ▸ answers) (heard.others k flight' at_' here _ _ _ by_ (by rw [is_, same]))

theorem Heard.used {p' : Nat} {r : Dns.Message}
    (use : Usable set (run ++ [e]) h a request p' run.length
      r) : p' = p ∧ r = m := by
  have same := Same.append run [e]
  obtain ⟨route, s', first, found, -⟩ := use.reply
  rcases first.snoc with ⟨low, -⟩ | ⟨-, sent, after, before, -, -⟩
  · omega
  rcases going.flying.gone p' route s' after sent with mem | moved | lost
  · obtain ⟨is_, -, -, isM⟩ := heard.only going mem first
    exact ⟨is_, isM⟩
  · exact absurd (same.moved le_rfl moved) use.alone
  · exact absurd (same.lost le_rfl lost) found

/-- A reply that is no fault moves the lookup on from all its queries. -/
theorem Heard.moves (well : ¬ Fault request.question s m) {p' : Nat} (low : p' < run.length) :
    Moved (run ++ [e]) h a request.question p'
      (run ++ [e]).length :=
  ⟨_, p, _, s, m, low, by simp, heard.first going, .inr well⟩

theorem Heard.costs :
    Costs (run ++ [e]) h a run.length :=
  .inr ⟨p, _, s, m, heard.first going⟩

theorem Heard.uses (whole : m.header.tc = false) :
    Uses (run ++ [e]) h a path run.length m :=
  ⟨(Same.append run _).live le_rfl going.known.live, whole, p, _, s, (heard.here going).1,
    heard.first going⟩

end

end DnsResolver
