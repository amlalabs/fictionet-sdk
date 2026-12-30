import DnsEngine.Lemmas.Resolver.Story.Heard

/-! # A reply that is a fault of its server -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x x' : Held} {ps : List Nat} {place p : Nat} {flight : lookup.Attempt}
  {s : Sent} {m : Dns.Message} {e : Event} {server : lookup.ServerRow}
  (going : Going set opened run h a request path x ps)
  (heard : Heard run e h x ps place p flight s m) (fault : Fault request.question s m)
  (from_ : x.servers[flight.server.val]? = some server)
  (servers : x'.servers = x.servers.set flight.server.val { server with removed := true })
include going heard fault from_ servers

/-- The server of the reply is removed. -/
theorem Heard.removes : Serving set (run ++ [e]) h a request x' := by
  obtain ⟨-, -, inside, _, at_, goes⟩ := heard.here going
  cases from_.symm.trans at_
  have here : { server with removed := true } ∈ x'.servers :=
    servers ▸ List.mem_set (List.getElem?_eq_some_iff.1 from_).1 _
  refine going.serving.snoc (fun s₁ mem => ?_) fun p' r use way s' sent _ server' goes' => ?_
  · obtain ⟨k, at₁⟩ := List.getElem?_of_mem mem
    by_cases is_ : flight.server.val = k
    · subst is_
      cases from_.symm.trans at₁
      exact ⟨_, here, rfl, fun _ => rfl, fun _ => .inr ⟨p, run.length, _, s, m, by simp,
        heard.first going, (Same.append run [e]).goesTo inside.le goes, fault⟩⟩
    · exact ⟨s₁, servers ▸ List.mem_of_getElem? ((List.getElem?_set_ne is_).trans at₁), rfl, id, .inl⟩
  · obtain ⟨rfl, rfl⟩ := heard.used going use
    cases heard.sent.symm.trans sent
    exact ⟨_, here, goes.unique goes', rfl⟩

/-- With a server left the lookup goes on, and waits for its other queries. -/
theorem Heard.remains (count : x.row.attempts.val = x.attempts.length)
    (first_ : x.row.preferred = none) {now : U64}
    {left count' : Usize} (less : left.val = x.row.remaining.val - 1)
    (row : x'.row = { x.row with
      attempts := count', remaining := left, preferred := none
      next := if place + 1 = x.row.attempts.val then now else x.row.next })
    (attempts : x'.attempts = x.attempts.eraseIdx place) :
    Going set opened (run ++ [e]) h a request path x' (ps.eraseIdx place) := by
  have known := going.known
  have same := Same.append run [e]
  have first := heard.first going
  have low : run.length < (run ++ [e]).length := by simp
  have bounds := going.bounds.snoc (e := e) known
  have rows : ∀ (k : Nat) s₁, x.servers[k]? = some s₁ → ∃ s₂, x'.servers[k]? = some s₂ ∧
      s₂.remote = s₁.remote ∧ s₂.udp_sends = s₁.udp_sends ∧ s₂.tcp_sends = s₁.tcp_sends :=
    fun k s₁ at_ => by
      rw [servers]
      by_cases is_ : flight.server.val = k
      · subst is_
        cases from_.symm.trans at_
        exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 from_).1, rfl, rfl, rfl⟩
      · exact ⟨s₁, (List.getElem?_set_ne is_).trans at_, rfl, rfl, rfl⟩
  have stays : ∀ p' ∈ ps, p' = p ∨ p' ∈ ps.eraseIdx place := fun p' mem => by
    obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
    by_cases is_ : k = place
    · exact .inl (Option.some.inj (at_.symm.trans (is_ ▸ heard.went)))
    · exact .inr (List.mem_eraseIdx_iff_getElem?.2 ⟨k, is_, at_⟩)
  have gone : ∀ p' route s', a < p' → (run ++ [e])[p']? = some (.sent h route s') →
      p' ∈ ps.eraseIdx place ∨ Moved (run ++ [e]) h a request.question p' (run ++ [e]).length ∨
        Lost (run ++ [e]) route p' (run ++ [e]).length := fun p' route s' after sent => by
    rcases snoc_at sent with ⟨-, sent⟩ | ⟨-, is_⟩
    · rcases gone_snoc same (going.flying.gone p' route s' after sent) with mem | fate
      · exact (stays p' mem).symm.imp_right fun is_ =>
          .inl ⟨_, p, _, s, m, is_ ▸ first.2.1, low, first, .inl is_.symm⟩
      · exact .inr fate
    · exact absurd is_ (heard.other.sent route s')
  exact {
    state := by rw [row]; exact going.state
    known := known.snoc heard.other.frees
    asking := by rw [row]; exact going.asking.snoc known
    bounds := ⟨bounds.start, by rw [row]; exact bounds.deadline, by rw [row]; exact bounds.tcpFirst,
      by rw [row]; exact bounds.needs, by rw [row]; exact bounds.edns⟩
    flying := {
      order := going.flying.order.sublist (List.eraseIdx_sublist ..)
      flights := attempts ▸ pairs_imp (pairs_erase going.flying.flights place)
        fun p' flight' mem flies => by
          obtain ⟨k, is_, at_⟩ := List.mem_eraseIdx_iff_getElem?.1 mem
          exact (flies.snoc known (heard.others k flight' at_ is_)).row (by rw [row])
            fun k s₁ at_ => (rows k s₁ at_).imp fun _ => .imp_right And.left
      gone
      ways := fun flight' mem => by
        rw [row]; exact going.flying.ways flight' (List.mem_of_mem_eraseIdx (attempts ▸ mem))
      offers := fun flight' mem => by
        rw [row]; exact going.flying.offers flight' (List.mem_of_mem_eraseIdx (attempts ▸ mem))
      clear := fun udp p' route s' after sent => by
        rw [row] at udp
        rw [known.since] at after
        rcases snoc_at sent with ⟨-, sent⟩ | ⟨-, is_⟩
        · rcases going.flying.clear udp p' route s' after sent with mem | ⟨j, r, old⟩ | refused
          · refine (stays p' mem).symm.imp_right fun is_ => .inl ?_
            subst is_
            cases heard.sent.symm.trans sent
            exact ⟨_, m, first⟩
          · exact .inr (.inl ⟨j, r, same.firstReply old.inside old⟩)
          · exact .inr (.inr (refused.snoc known))
        · exact absurd is_ (heard.other.sent route s')
      plain := fun udp p' s' refused => by
        rw [row] at udp ⊢
        refine going.flying.refuses known (fun p₁ mem route s₁ r reply => ?_) udp refused
        obtain ⟨-, -, rfl, rfl⟩ := heard.only going mem reply
        obtain ⟨_, _, _, _, takes, _⟩ := fault
        exact takes }
    working := by rw [row]; exact going.working.spend (heard.costs going) less
    serving := heard.removes going fault from_ servers
    counted := going.counted.snoc known fun s₂ mem => by
      obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
      have inside : k < x.servers.length := by
        simpa [servers] using (List.getElem?_eq_some_iff.1 at_).1
      obtain ⟨_, at', is_⟩ := rows k _ (List.getElem?_eq_getElem inside)
      cases at_.symm.trans at'
      exact ⟨_, List.getElem_mem inside, is_⟩
    next := by
      rw [row]
      dsimp only
      split <;> rename_i final
      · refine fun p' route s' after sent last => .inr ((gone p' route s' after sent).resolve_left
          fun mem => ?_)
        obtain ⟨k, is_, at_⟩ := List.mem_eraseIdx_iff_getElem?.1 mem
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 at_
        obtain ⟨inside', is'⟩ := List.getElem?_eq_some_iff.1 heard.went
        have size := going.flying.flights.length_eq
        have sooner := List.pairwise_iff_getElem.1 going.flying.order k place inside inside' (by omega)
        rw [is'] at sooner
        exact last p _ s sooner (first.2.1.trans low)
          ((List.getElem?_append_left first.2.1).trans heard.sent)
      · exact going.next.snoc heard.other.sent le_rfl
    tcp := by
      rw [row]
      exact going.tcp.trans (known.overTcp fun _ p' host server s' r _ first cut => by
        obtain ⟨-, rfl⟩ := heard.same first
        obtain ⟨_, _, whole, _⟩ := fault
        exact absurd (whole.symm.trans cut) nofun).symm
    pending := by
      obtain ⟨-, -, inside, _, at_, goes⟩ := heard.here going
      cases from_.symm.trans at_
      refine going.pending.snoc (fun to_ is_ => absurd is_ (heard.other.connect to_))
        fun to_ ⟨tcp, k, s₁, at₁, to', can, turn⟩ => ?_
      rw [first_] at turn
      by_cases here : flight.server.val = k.val
      · rw [← here, from_] at at₁
        cases at₁
        exact .inr fun c before => .inr (.inr ⟨p, _, _, s, m, before, low, first,
          to' ▸ same.goesTo inside.le goes, fault⟩)
      · refine .inl ⟨by rw [row]; exact tcp, k, s₁,
          servers ▸ (List.getElem?_set_ne here).trans at₁, to', can, ?_⟩
        rw [row, servers]
        intro tried s' mem ask
        rcases List.mem_or_eq_of_mem_set mem with old | rfl
        · exact turn tried s' old ask
        · exact nomatch ask.1 }

end DnsResolver
