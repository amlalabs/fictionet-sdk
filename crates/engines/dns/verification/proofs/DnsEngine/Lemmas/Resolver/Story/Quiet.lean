import DnsEngine.Lemmas.Resolver.Story.Later
import DnsEngine.Lemmas.Resolver.Story.Pairs
import DnsEngine.Record.Resolver.Story

/-! # One more event, for each part of a lookup's story

`run` gets one more event, `e`. Each lemma says what one part of `Going` needs of `e`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x x' : Held} {e : Event}

theorem snoc_length : (run ++ [e]).length = run.length + 1 := by simp

theorem Known.since (known : Known run h a request path) :
    path.since a (run ++ [e]).length = path.since a run.length := by
  have old := known.old
  rw [Path.since, Path.since, Path.last_all old, Path.last_all fun step mem => by
    have := old step mem; simp; omega]

theorem Known.name (known : Known run h a request path) (q : Dns.Question) :
    path.name q (run ++ [e]).length = path.name q run.length := by
  have old := known.old
  rw [Path.name, Path.name, Path.last_all old, Path.last_all fun step mem => by
    have := old step mem; simp; omega]

theorem Known.young (known : Known run h a request path) : a < run.length := known.live.1

theorem Known.snoc (known : Known run h a request path) (stays : ¬ Frees h e) :
    Known (run ++ [e]) h a request path where
  asked := (List.getElem?_append_left known.young).trans known.asked
  live := by rw [snoc_length]; exact known.live.snoc stays
  after := known.after
  old step mem := by have := known.old step mem; rw [snoc_length]; omega

theorem Known.start_le (known : Known run h a request path) (i : Nat) : a ≤ path.since a i := by
  unfold Path.since
  cases last : path.last i with
  | none => exact le_rfl
  | some step =>
    exact (known.after step (List.mem_of_mem_filter (List.mem_of_getLast? last))).le

theorem Asking.snoc {question : Question} (known : Known run h a request path)
    (asking : Asking run request path question) : Asking (run ++ [e]) request path question :=
  ⟨by rw [known.name]; exact asking.valid, by rw [known.name]; exact asking.named, asking.type,
    asking.class⟩

theorem Bounds.snoc (known : Known run h a request path) (bounds : Bounds set opened run a request x) :
    Bounds set opened (run ++ [e]) a request x := by
  have time := (Same.append run [e]).timeAt known.young.le
  exact ⟨time ▸ bounds.start, time ▸ bounds.deadline, bounds.tcpFirst, bounds.needs, bounds.edns⟩

theorem SentBy.unique {question : Question} {flight : lookup.Attempt} {s s' : Sent}
    (by_ : SentBy question flight s) (by' : SentBy question flight s') : s = s' := by
  obtain ⟨_, cased, rfl⟩ := by_
  obtain ⟨_, cased', rfl⟩ := by'
  cases DnsEffect.Lib.ok_inj (cased.symm.trans cased')
  rfl

/-- The event `e` is no answer to `flight`, a query for `question`. -/
def Unheard (question : Question) (e : Event) (flight : lookup.Attempt) : Prop :=
  ∀ s r octets, SentBy question flight s → e = .received (wayOf flight.route) r octets →
    ¬ Answers s (wayOf flight.route) r octets

theorem Flies.snoc {p : Nat} {flight : lookup.Attempt} (known : Known run h a request path)
    (flies : Flies opened run h a path x p flight) (unheard : Unheard x.row.question e flight) :
    Flies opened (run ++ [e]) h a path x p flight := by
  have same := Same.append run [e]
  obtain ⟨after, time, ⟨s, by_, sent, none_⟩, server, at_, goes⟩ := flies
  have inside := (List.getElem?_eq_some_iff.1 sent).1
  refine ⟨by rwa [known.since], by rw [same.timeAt inside.le, time],
    ⟨s, by_, (same p inside).trans sent, fun k r octets later got => ?_⟩,
    server, at_, same.goesTo inside.le goes⟩
  rcases snoc_at got with ⟨-, got⟩ | ⟨-, is_⟩
  · exact none_ k r octets later got
  · exact unheard s r octets by_ is_

section Gone

variable {q : Dns.Question} {ps : List Nat}

/-- Only the question and the remotes of the servers count. -/
theorem Flies.row {p : Nat} {flight : lookup.Attempt} (flies : Flies opened run h a path x p flight)
    (question : x'.row.question = x.row.question) (rows : ∀ (k : Nat) s, x.servers[k]? = some s →
      ∃ s', x'.servers[k]? = some s' ∧ s'.remote = s.remote) :
    Flies opened run h a path x' p flight := by
  obtain ⟨after, time, sent, server, at_, goes⟩ := flies
  obtain ⟨s', at_', remote⟩ := rows _ _ at_
  have is_ : epOf(s'.remote) = epOf(server.remote) := by rw [remote]
  exact ⟨after, time, by rwa [question], _, at_', by rwa [is_]⟩

/-- What happened to a query still did in the longer run. -/
theorem gone_snoc (same : Same run.length run (run ++ [e])) {p : Nat} {route : Route}
    (gone : p ∈ ps ∨ Moved run h a q p run.length ∨ Lost run route p run.length) :
    p ∈ ps ∨ Moved (run ++ [e]) h a q p (run ++ [e]).length ∨
      Lost (run ++ [e]) route p (run ++ [e]).length := by
  have low : run.length ≤ (run ++ [e]).length := by simp
  exact gone.imp_right (.imp (fun moved => (same.moved le_rfl moved).mono low)
    fun lost => (same.lost le_rfl lost).mono low)

theorem Refused.snoc (known : Known run h a request path) {p : Nat} {s : Sent}
    (refused : Refused run h a path p s) : Refused (run ++ [e]) h a path p s := by
  obtain ⟨offers, k, p', route, s', r', one, two, three, first, rest⟩ := refused
  exact ⟨offers, k, p', route, s', r', by rwa [known.since], two, by simp; omega,
    (Same.append run [e]).firstReply three first, rest⟩

theorem way_tcp {route : fictionet_engine_dns.Route} :
    (∃ key, wayOf route = .tcp key) ↔ ∃ key, route = .Tcp key := by
  cases route <;> simp [wayOf]

/-- When the new event refuses the EDNS of no query in flight, only an old reply did. -/
theorem Flying.refuses (known : Known run h a request path)
    (flying : Flying opened run h a request path x ps)
    (new : ∀ p ∈ ps, ∀ route s r, FirstReply (run ++ [e]) h a p run.length route s r →
      ¬ RefusesEdns s r) (udp : x.row.tcp = false) {p : Nat} {s : Sent}
    (refused : Refused (run ++ [e]) h a path p s) : x.row.edns = false := by
  obtain ⟨offers, k, p', route, s', r', since, after, -, first, refuses⟩ := refused
  rw [known.since] at since
  rcases first.snoc with ⟨low, first⟩ | ⟨rfl, sent, -, before, -, none_⟩
  · exact flying.plain udp p s ⟨offers, k, p', route, s', r', since, after, low, first, refuses⟩
  · rcases flying.clear udp p' route s' since sent with
      mem | ⟨j, r, -, after', -, ⟨octets, got, answers⟩, -⟩ | refused
    · exact absurd refuses (new p' mem route s' r' first)
    · exact absurd answers (none_ j r octets after' got)
    · exact flying.plain udp p' s' refused

/-- An event that answers no query in flight and is none of this lookup. -/
theorem Flying.snoc (known : Known run h a request path)
    (flying : Flying opened run h a request path x ps) (quiet : ∀ route s, e ≠ .sent h route s)
    (unheard : ∀ flight ∈ x.attempts, Unheard x.row.question e flight) :
    Flying opened (run ++ [e]) h a request path x ps := by
  have same := Same.append run [e]
  refine ⟨flying.order, ?_, fun p route s after sent => ?_, flying.ways, flying.offers,
    fun udp p route s after sent => ?_, fun udp p s refused => ?_⟩
  · exact pairs_imp flying.flights fun p flight mem flies => flies.snoc known (unheard _ mem)
  · rcases snoc_at sent with ⟨-, sent⟩ | ⟨-, is_⟩
    · exact gone_snoc same (flying.gone p route s after sent)
    · exact absurd is_ (quiet route s)
  · rcases snoc_at sent with ⟨-, sent⟩ | ⟨-, is_⟩
    · rw [known.since] at after
      exact (flying.clear udp p route s after sent).imp_right (.imp
        (fun ⟨j, r, first⟩ => ⟨j, r, same.firstReply first.inside first⟩) (·.snoc known))
    · exact absurd is_ (quiet _ s)
  · refine flying.refuses known (fun p mem route s r first => ?_) udp refused
    obtain ⟨flight, mem, -, -, ⟨s', by_, sent, -⟩, -⟩ := pairs_mem flying.flights mem
    rcases first.snoc with ⟨low, -⟩ | ⟨-, sent', -, -, ⟨octets, is_, answers⟩, -⟩
    · omega
    · rw [sent] at sent'
      cases sent'
      exact absurd answers (unheard flight mem _ r octets by_ is_)

/-- No reply that the event could be is one the lookup has to take. -/
theorem Flying.unusable (flying : Flying opened run h a request path x ps)
    (unheard : ∀ flight ∈ x.attempts, Unheard x.row.question e flight) {p : Nat} {r : Dns.Message}
    (use : Usable set (run ++ [e]) h a request p run.length r) : False := by
  have same := Same.append run [e]
  obtain ⟨route, s, first, found, -⟩ := use.reply
  rcases first.snoc with ⟨low, -⟩ | ⟨-, sent, after, before, ⟨octets, is_, answers⟩, -⟩
  · omega
  rcases flying.gone p route s after sent with mem | moved | lost
  · obtain ⟨flight, mem, -, -, ⟨s', by_, sent', -⟩, -⟩ := pairs_mem flying.flights mem
    rw [sent'] at sent
    cases sent
    exact unheard flight mem s r octets by_ is_ answers
  · exact use.alone (same.moved le_rfl moved)
  · exact found (same.lost le_rfl lost)

end Gone

/-- The event costs the lookup nothing. -/
theorem Working.snoc {remaining : Nat} (working : Working set run h a remaining)
    (quiet : ¬ Spends (run ++ [e]) h a run.length) : Working set (run ++ [e]) h a remaining := by
  have same := Same.append run [e]
  refine ⟨fun some_ places apart all => working.spent some_ places apart fun k mem => ?_,
    (Same.many (fun k low => same.costs low) working.costs).mono (by simp) le_rfl⟩
  have spends := all k mem
  have inside : k < run.length := by
    have : k < (run ++ [e]).length := by
      by_contra far
      simp [Spends, List.getElem?_eq_none (Nat.not_lt.1 far)] at spends
    rcases Nat.lt_or_eq_of_le (show k ≤ run.length by simp at this; omega) with low | rfl
    · exact low
    · exact absurd spends quiet
  exact same.symm.spends inside spends

/-- The event took one unit of work, if one was left. -/
theorem Working.spend {remaining left : Nat} (working : Working set run h a remaining)
    (new : Costs (run ++ [e]) h a run.length) (less : left = remaining - 1) :
    Working set (run ++ [e]) h a left := by
  have same := Same.append run [e]
  subst less
  constructor
  · intro some_ places apart all
    have old := working.spent (by omega) (places.erase run.length) (apart.erase _) fun k mem => by
      obtain ⟨other, mem⟩ := (List.Nodup.mem_erase_iff apart).1 mem
      have spends := all k mem
      have : k < (run ++ [e]).length := by
        by_contra far
        simp [Spends, List.getElem?_eq_none (Nat.not_lt.1 far)] at spends
      exact same.symm.spends (by simp at this; omega) spends
    have := List.length_erase_le (a := run.length) (l := places)
    have := List.le_length_erase (a := run.length) (l := places)
    omega
  · have many := (Same.many (fun k low => same.costs low) working.costs).succ new
    exact many.mono (by simp) (by omega)

theorem WaitsTo.snoc {next next' : Nat} (waits : WaitsTo set run h a request next)
    (quiet : ∀ route s, e ≠ .sent h route s) (later : next ≤ next') :
    WaitsTo set (run ++ [e]) h a request next' := by
  have same := Same.append run [e]
  intro p route s after sent last
  rw [snoc_length] at last ⊢
  rcases snoc_at sent with ⟨inside, sent⟩ | ⟨-, is_⟩
  · rw [same.timeAt inside.le]
    refine (waits p route s after sent last.before).imp (by omega) (.imp ?_ ?_)
    · exact fun moved => (same.moved le_rfl moved).mono (by omega)
    · exact fun lost => (same.lost le_rfl lost).mono (by omega)
  · exact absurd is_ (quiet route s)

/-- Only a reply cut short, to a query whose EDNS no server refused, makes the lookup ask over
TCP. -/
theorem Known.overTcp (known : Known run h a request path)
    (new : ¬ OverTcp run h a request (path.since a run.length) run.length →
      ∀ p host server s r, path.since a run.length < p →
      FirstReply (run ++ [e]) h a p run.length (.udp host server) s r → r.header.tc = true →
      Refused run h a path p s) :
    OverTcp (run ++ [e]) h a request (path.since a (run ++ [e]).length) (run ++ [e]).length ↔
      OverTcp run h a request (path.since a run.length) run.length := by
  have same := Same.append run [e]
  rw [known.since, snoc_length]
  refine ⟨fun over => ?_, fun over => (same.overTcp le_rfl over).mono (by omega)⟩
  refine over.elim .inl fun ⟨p, j, host, server, s, r, after, before, first, cut, clear⟩ => ?_
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 before) with low | rfl
  · exact same.symm.overTcp le_rfl (.inr ⟨p, j, host, server, s, r, after, low, first, cut, clear⟩)
  · by_contra before
    obtain ⟨offers, k, p', route, s', r', one, two, three, first', refuses⟩ :=
      new before p host server s r after first cut
    exact absurd ⟨offers, k, p', route, s', r', one, two, three, same.firstReply three first',
      refuses⟩ clear

theorem Serving.snoc (serving : Serving set run h a request x)
    (rows : ∀ s ∈ x.servers, ∃ s' ∈ x'.servers, s'.remote = s.remote ∧
      (s.removed = true → s'.removed = true) ∧ (s'.removed = true → s.removed = true ∨
        Failed (run ++ [e]) h a request.question (run ++ [e]).length epOf(s.remote)))
    (new : ∀ p r, Usable set (run ++ [e]) h a request p run.length r → ∀ way s,
      run[p]? = some (.sent h way s) → Fault request.question s r → ∀ server,
      GoesTo run p server way → ∃ s ∈ x'.servers, epOf(s.remote) = server ∧ s.removed = true) :
    Serving set (run ++ [e]) h a request x' := by
  have same := Same.append run [e]
  constructor
  · intro server mem
    obtain ⟨s, mem, is_, failed⟩ := serving.servers server mem
    obtain ⟨s', mem', remote, -, fails⟩ := rows s mem
    refine ⟨s', mem', by rw [remote, is_], fun removed => ?_⟩
    rcases fails removed with old | new
    · exact (same.failed le_rfl (failed old)).mono (by simp)
    · exact is_ ▸ new
  · intro p j r use way s sent fault server goes
    obtain ⟨route, s', ⟨-, before, -, ⟨octets, got, -⟩, -⟩, -⟩ := use.reply
    have inside : j ≤ run.length := by
      have := (List.getElem?_eq_some_iff.1 got).1
      simp at this; omega
    have sent := (same p (by omega)).symm.trans sent
    have goes := same.symm.goesTo (by omega) goes
    rcases Nat.lt_or_eq_of_le inside with low | rfl
    · obtain ⟨s, mem, is_, removed⟩ :=
        serving.removed p j r (same.symm.usable low use) way s sent fault server goes
      obtain ⟨s', mem', remote, stays, -⟩ := rows s mem
      exact ⟨s', mem', by rw [remote, is_], stays removed⟩
    · exact new p r use way s sent fault server goes

/-- The queries that were counted for a server still count. -/
theorem Known.asked_snoc (known : Known run h a request path) {count : Nat} {tcp : Prop}
    {server : Dns.Endpoint} (many : Many count run.length (Asked run h a path tcp server)) :
    Many count run.length (Asked (run ++ [e]) h a path tcp server) := by
  have same := Same.append run [e]
  exact Same.many (fun k low ⟨after, route, s, sent, goes, way⟩ =>
    ⟨by rwa [known.since], route, s, (same k low).trans sent, same.goesTo low.le goes, way⟩) many

/-- The servers' counts stay behind the queries, when they do not grow. -/
theorem Counted.snoc (known : Known run h a request path) (counted : Counted run h a path x)
    (rows : ∀ s' ∈ x'.servers, ∃ s ∈ x.servers, s'.remote = s.remote ∧
      s'.udp_sends = s.udp_sends ∧ s'.tcp_sends = s.tcp_sends) :
    Counted (run ++ [e]) h a path x' := by
  intro s' mem
  obtain ⟨s, mem, remote, udp, tcp⟩ := rows s' mem
  have is_ : epOf(s'.remote) = epOf(s.remote) := by rw [remote]
  rw [is_, udp, tcp]
  exact ⟨(known.asked_snoc (counted s mem).1).mono (by simp) le_rfl,
    (known.asked_snoc (counted s mem).2).mono (by simp) le_rfl⟩

theorem askable_iff {sends : U32} (fits : set.sends = sends.val) {s : lookup.ServerRow} :
    askable true sends s = true ↔ CanAsk set s := by
  simp [askable, CanAsk, fits]

/-- The servers that the lookup still asks are those that `Next` allows. -/
theorem stillAsks_iff {sends : U32} (fits : set.sends = sends.val)
    (apart : (endpoints x.servers).Nodup) {server : Dns.Endpoint} :
    StillAsks set x server ↔ x.row.tcp = true ∧
      ∃ k s, Next x.row x.servers sends k s ∧ epOf(s.remote) = server := by
  refine and_congr_right fun tcp => exists_congr fun k => exists_congr fun s => ?_
  rw [next_iff apart, tcp]
  simp only [askable_iff fits]
  exact ⟨fun ⟨at_, same, can, turn⟩ => ⟨⟨at_, can, turn⟩, same⟩,
    fun ⟨⟨at_, can, turn⟩, same⟩ => ⟨at_, same, can, turn⟩⟩

/-- A server for which a connection was asked for stays one that the lookup asks, unless the new
event serves the lookup. -/
theorem Pending.snoc (pending : Pending set run h a request x)
    (new : ∀ server, e = .connect h server → StillAsks set x' server)
    (old : ∀ server, StillAsks set x server → StillAsks set x' server ∨ ∀ c, c < run.length →
      Served (run ++ [e]) h a request.question server c (run ++ [e]).length) :
    Pending set (run ++ [e]) h a request x' := by
  intro c server after connect
  rcases snoc_at connect with ⟨low, connect⟩ | ⟨-, is_⟩
  · rcases pending c server after connect with asks | served
    · exact (old server asks).imp_right (· c low)
    · exact .inr (((Same.append run [e]).served le_rfl served).mono (by simp))
  · exact .inl (new server is_)

end DnsResolver
