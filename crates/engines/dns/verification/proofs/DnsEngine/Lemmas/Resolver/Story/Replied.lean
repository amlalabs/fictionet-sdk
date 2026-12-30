import DnsEngine.Lemmas.Resolver.Cased
import DnsEngine.Lemmas.Resolver.Story.Heard
import DnsEngine.Lemmas.Resolver.Story.Now
import DnsEngine.Lemmas.Resolver.Says

/-! # What a lookup does with a reply to its query, in the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path path' : Path} {x x' : Held} {ps : List Nat} {place p : Nat} {flight : lookup.Attempt}
  {s : Sent} {m : Dns.Message} {e : Event}

section

variable (going : Going set opened run h a request path x ps)
  (heard : Heard run e h x ps place p flight s m)
include going heard

/-- The query offered EDNS when the lookup does. -/
theorem Heard.offers : s.payload ≠ none ↔ x.row.edns = true := by
  obtain ⟨_, -, rfl⟩ := heard.by_
  rw [← going.flying.offers flight (List.mem_of_getElem? heard.asked), Option.isSome_iff_ne_none]

/-- The lookup ends for the cause `why`. -/
theorem Heard.ends {why : Failure}
    (cause : ¬ FromReply why ∧ Lapsed set (run ++ [e]) h a request ∨
      FromReply why ∧ ∃ r, Told (run ++ [e]) h a request path r (resultOf why)) :
    Done set (run ++ [e]) h a request path (x.become (.Ended why)) why :=
  ⟨rfl, going.known.snoc heard.other.frees, going.last.snoc going.known heard.other.sent, cause⟩

/-- The lookup asks again, and waits for none of its queries. -/
theorem Heard.cleared (well : ¬ Fault request.question s m) (none_ : x'.attempts = [])
    (clear : x'.row.tcp = false → ∀ p' route s', path'.since a (run ++ [e]).length < p' →
      run[p']? = some (.sent h route s') → (∃ j r, FirstReply (run ++ [e]) h a p' j route s' r) ∨
        Refused (run ++ [e]) h a path' p' s')
    (plain : x'.row.tcp = false → ∀ p' s', Refused (run ++ [e]) h a path' p' s' →
      x'.row.edns = false) (next : Nat) :
    Flying opened (run ++ [e]) h a request path' x' [] ∧
      WaitsTo set (run ++ [e]) h a request next := by
  have moves : ∀ p' route s', (run ++ [e])[p']? = some (.sent h route s') →
      run[p']? = some (.sent h route s') ∧
        Moved (run ++ [e]) h a request.question p' (run ++ [e]).length := fun p' route s' sent => by
    rcases snoc_at sent with ⟨low, sent⟩ | ⟨-, is_⟩
    · exact ⟨sent, heard.moves going well low⟩
    · exact absurd is_ (heard.other.sent route s')
  exact ⟨⟨.nil, none_ ▸ .nil, fun p' route s' _ sent => .inr (.inl (moves p' route s' sent).2),
    by simp [none_], by simp [none_], fun udp p' route s' after sent =>
      .inr (clear udp p' route s' after (moves p' route s' sent).1), plain⟩,
    fun p' route s' _ sent _ => .inr (.inl (moves p' route s' sent).2)⟩

/-- A reply that is no fault leaves the lookup nothing to send that it had before. -/
theorem Heard.served (well : ¬ Fault request.question s m) :
    Pending set (run ++ [e]) h a request x' :=
  going.pending.snoc (fun server is_ => absurd is_ (heard.other.connect server))
    fun _ _ => .inr fun _ low => .inr (.inl (heard.moves going well low))

/-- A reply over UDP that is cut short. -/
theorem Heard.overTcp (kept : Kept set run h a request path) (cut : m.header.tc = true)
    {host remote : fictionet_core.addresses.Endpoint} (route : flight.route = .Udp host remote)
    {left : Usize} (less : left.val = x.row.remaining.val - 1) {next : U64} {count : Usize}
    {preferred : Option Usize} :
    Kept set (run ++ [e]) h a request path ∧
      Going set opened (run ++ [e]) h a request path { x with
        row := { x.row with attempts := count, next, tcp := true, remaining := left, preferred }
        attempts := [] } [] := by
  have known := going.known
  have never : ∀ p' r, ¬ Usable set (run ++ [e]) h a request p' run.length r := fun p' r use => by
    obtain ⟨-, rfl⟩ := heard.used going use
    exact Bool.false_ne_true (use.whole.symm.trans cut)
  have well : ¬ Fault request.question s m := fun ⟨_, _, whole, _⟩ =>
    Bool.false_ne_true (whole.symm.trans cut)
  have bounds := going.bounds.snoc (e := e) known
  have serving := going.serving.snoc (x' := x) (e := e)
    (fun s mem => ⟨s, mem, rfl, id, .inl⟩) fun p' r use => (never p' r use).elim
  obtain ⟨flying, waits⟩ := heard.cleared going (path' := path) (x' := { x with
    row := { x.row with attempts := count, next, tcp := true, remaining := left, preferred }
    attempts := [] }) well rfl nofun nofun (opened + next.val)
  refine ⟨kept.stays known heard.other heard.inTime fun p' r _ use => (never p' r use).elim, {
    state := going.state
    known := known.snoc heard.other.frees
    asking := going.asking.snoc known
    bounds := ⟨bounds.start, bounds.deadline, bounds.tcpFirst, bounds.needs, bounds.edns⟩
    flying, next := waits
    working := going.working.spend (heard.costs going) less
    serving := ⟨serving.servers, serving.removed⟩
    counted := going.counted.snoc known fun s mem => ⟨s, mem, rfl, rfl, rfl⟩
    tcp := iff_of_true rfl (.inr ?_)
    pending := heard.served going well }⟩
  have first := heard.first going
  have udp : x.row.tcp = false := by
    have := going.flying.ways flight (List.mem_of_getElem? heard.asked)
    simpa [route] using this
  simp only [route, wayOf] at first ⊢
  refine ⟨p, _, _, _, s, m, by rw [known.since]; exact (heard.here going).1, by simp, first, cut, ?_⟩
  rintro ⟨offers, k, p', way, s', r', since, after, low, first', refuses⟩
  rw [known.since] at since
  have old := (Same.append run [e]).symm.firstReply low first'
  have edns := going.flying.plain udp p s
    ⟨offers, k, p', way, s', r', since, after, low, old, refuses⟩
  simp [(heard.offers going).1 offers] at edns

/-- A whole reply that refuses EDNS, to a lookup that can go on without. -/
theorem Heard.withoutEdns (kept : Kept set run h a request path) (refuses : RefusesEdns s m)
    (needs : x.row.mode ≠ .Required) {left : Usize} (less : left.val = x.row.remaining.val - 1)
    {servers : List lookup.ServerRow}
    (same : servers.map (fun s => (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends)) =
      x.servers.map fun s => (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends))
    {next : U64} {count : Usize} :
    Kept set (run ++ [e]) h a request path ∧
      Going set opened (run ++ [e]) h a request path {
        row := { x.row with
          attempts := count, next, edns := false, remaining := left, preferred := none }
        servers, attempts := [] } [] := by
  have known := going.known
  have code : m.rcode ≠ Dns.Rcode.noError := by
    rcases refuses.2.2 with code | ⟨-, code | code⟩ <;> rw [code] <;> decide
  have well : ¬ Fault request.question s m := fun ⟨_, _, _, _, takes, _⟩ => takes refuses
  have bounds := going.bounds.snoc (e := e) known
  have there : ∀ s₁ ∈ x.servers, ∃ s₂ ∈ servers, s₂.remote = s₁.remote ∧
      s₂.removed = s₁.removed := fun s₁ mem => by
    have mem := List.mem_map_of_mem (f := fun s : lookup.ServerRow =>
      (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends)) mem
    rw [← same] at mem
    obtain ⟨s₂, mem, is_⟩ := List.mem_map.1 mem
    simp only [Prod.mk.injEq] at is_
    exact ⟨s₂, mem, is_.1, is_.2.2.1⟩
  have back : ∀ s₂ ∈ servers, ∃ s₁ ∈ x.servers, s₂.remote = s₁.remote ∧
      s₂.udp_sends = s₁.udp_sends ∧ s₂.tcp_sends = s₁.tcp_sends := fun s₂ mem => by
    have mem := List.mem_map_of_mem (f := fun s : lookup.ServerRow =>
      (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends)) mem
    rw [same] at mem
    obtain ⟨s₁, mem, is_⟩ := List.mem_map.1 mem
    simp only [Prod.mk.injEq] at is_
    exact ⟨s₁, mem, is_.1.symm, is_.2.2.2.1.symm, is_.2.2.2.2.symm⟩
  obtain ⟨flying, waits⟩ := heard.cleared going (path' := path) (x' := {
    row := { x.row with
      attempts := count, next, edns := false, remaining := left, preferred := none }
    servers, attempts := [] }) well rfl (fun udp p' route s' after sent => by
      rw [known.since] at after
      have low := (List.getElem?_eq_some_iff.1 sent).1
      rcases going.flying.clear udp p' route s' after sent with mem | ⟨j, r, first⟩ | refused
      · obtain ⟨flight', mem, -, -, ⟨s₁, ⟨_, -, rfl⟩, sent', -⟩, -⟩ :=
          pairs_mem going.flying.flights mem
        rw [sent] at sent'
        cases sent'
        refine .inr ⟨?_, run.length, p, _, s, m, by rw [known.since]; exact (heard.here going).1, low,
          by simp, heard.first going, refuses⟩
        rw [← Option.isSome_iff_ne_none]
        exact (going.flying.offers flight' mem).trans ((heard.offers going).1 refuses.1)
      · exact .inl ⟨j, r, (Same.append run [e]).firstReply first.inside first⟩
      · exact .inr (refused.snoc known)) (fun _ _ _ _ => rfl) (opened + next.val)
  exact ⟨kept.stays known heard.other heard.inTime fun p' r _ use leads => by
      obtain ⟨-, rfl⟩ := heard.used going use
      exact absurd leads.2.2.1 code, {
    state := going.state
    known := known.snoc heard.other.frees
    asking := going.asking.snoc known
    bounds := ⟨bounds.start, bounds.deadline, bounds.tcpFirst, bounds.needs,
      fun is_ => absurd is_ needs⟩
    flying, next := waits
    working := going.working.spend (heard.costs going) less
    serving := going.serving.snoc (fun s₁ mem =>
        let ⟨s₂, mem, remote, removed⟩ := there s₁ mem
        ⟨s₂, mem, remote, by simp [removed], fun gone => .inl (removed ▸ gone)⟩)
      fun p' r use way s' sent fault => by
        obtain ⟨rfl, rfl⟩ := heard.used going use
        cases heard.sent.symm.trans sent
        exact absurd fault well
    counted := going.counted.snoc known back
    tcp := going.tcp.trans (known.overTcp fun _ p' host server s' r _ first cut => by
      obtain ⟨-, rfl⟩ := heard.same first
      exact absurd (refuses.2.1.symm.trans cut) nofun).symm
    pending := heard.served going well }⟩

/-- A reply that leads to the name `t`. -/
theorem Heard.leadsTo (kept : Kept set run h a request path) (whole : m.header.tc = false)
    (well : ¬ Fault request.question s m) {t : Dns.Name} (valid : t.Valid) {new : names.Name}
    (named : DnsQueryWire.nameOf { x.row.question with «name» := new } = Dns.Name.flat t)
    (leads : LeadsTo request.question (path.name request.question run.length) m t) {next : U64}
    {count : Usize} :
    let path' := path ++ [⟨run.length, m, t⟩]
    Kept set (run ++ [e]) h a request path' ∧
      Going set opened (run ++ [e]) h a request path' {
        row := { x.row with
          question := { x.row.question with «name» := new }, attempts := count, next
          tcp := x.row.tcp_first, preferred := none }
        servers := x.servers.map (renewed next), attempts := [] } [] := by
  intro path'
  have known := going.known
  obtain ⟨kept', known'⟩ :=
    kept.onward known heard.other heard.inTime (heard.uses going whole) leads
  have last : path'.last (run ++ [e]).length = some ⟨run.length, m, t⟩ := by
    rw [Path.last_all known'.old]; simp
  have since : path'.since a (run ++ [e]).length = run.length := by
    rw [Path.since, last]; rfl
  have there : path'.name request.question (run ++ [e]).length = t := by
    rw [Path.name, last]; rfl
  have bounds := going.bounds.snoc (e := e) known
  obtain ⟨flying, waits⟩ := heard.cleared going (path' := path') (x' := {
    row := { x.row with
      question := { x.row.question with «name» := new }, attempts := count, next
      tcp := x.row.tcp_first, preferred := none }
    servers := x.servers.map (renewed next), attempts := [] }) well rfl
    (fun _ p' _ _ after sent => by
      have := (List.getElem?_eq_some_iff.1 sent).1
      omega)
    (fun _ p' s' ⟨_, k, p₁, _, _, _, after, _, low, first, _⟩ => by
      have := first.2.1
      simp at low
      omega) (opened + next.val)
  exact ⟨kept', {
    state := going.state
    known := known'
    asking := ⟨there ▸ valid, there ▸ named, going.asking.type, going.asking.class⟩
    bounds := ⟨bounds.start, bounds.deadline, bounds.tcpFirst, bounds.needs, bounds.edns⟩
    flying, next := waits
    working := going.working.snoc heard.other.spends
    serving := going.serving.snoc (fun s₁ mem =>
        ⟨_, List.mem_map_of_mem mem, rfl, id, .inl⟩) fun p' r use way s' sent fault => by
      obtain ⟨rfl, rfl⟩ := heard.used going use
      cases heard.sent.symm.trans sent
      exact absurd fault well
    counted := fun s₂ mem => by
      obtain ⟨s₁, -, rfl⟩ := List.mem_map.1 mem
      exact ⟨⟨[], .nil, le_rfl, by simp⟩, ⟨[], .nil, le_rfl, by simp⟩⟩
    tcp := by
      rw [since]
      refine ⟨fun first => .inl (bounds.tcpFirst.symm.trans first), fun over => ?_⟩
      rcases over with first | ⟨p', j, _, _, _, _, after, low, first, -⟩
      · exact bounds.tcpFirst.trans first
      · have := first.2.1
        simp at low
        omega
    pending := heard.served going well }⟩

end

end DnsResolver
