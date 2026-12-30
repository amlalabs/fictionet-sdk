import Dns.Witnesses.Fixtures.AuditClaude
import DnsEngine.Top.Resolver.LookupShows
import DnsEngine.Top.Resolver.SendRuns

/-! # Runs that `LookupsOk` allows and refuses

A program asks for the addresses of `q.ex`, whose server answers with the
alias `b.ex` alone. -/

set_option autoImplicit false

open Dns Dns.Resolver Dns.ClientWitnesses Dns.Satisfiable Dns.Run

namespace DnsResolver.Witness

def settings : Settings := ⟨8, 2, 2000, 300000, 10000, by decide, by decide, by decide, by decide⟩
def request : Request := ⟨loopQ, [server], 5000, false, false⟩
def route : Route := .udp own server

/-- The query for `target`, ID 30. -/
def query (target : Name) : Sent :=
  ⟨30#u16, Name.flat target, 1#u16, 1#u16, none⟩

def aliasReply : Message := ⟨hdr 30 true 0 false false 0, [loopQ], [qToB], [], []⟩
def addressReply : Message :=
  ⟨hdr 30 true 0 false false 0, [{ loopQ with qname := bN }], [bA], [], []⟩

/-- Before its deadline no lookup of these runs is over. -/
theorem in_time {events : List Event} {a i : Nat} {request : Request}
    (early : timeAt events i < request.deadline)
    (near : request.deadline ≤ 2400000 := by decide) :
    ¬ TimeOver settings events a request i := by
  have longest : settings.work * max settings.udpMost settings.tcpWait = 2400000 := by decide
  rintro (late | late) <;> omega

/-- The run up to the alias, and what the resolver makes of it. -/
def run (rest : List Event) : List Event :=
  [.asked 1 request, .sent 1 route (query qN), .drained, .clock 10,
    .received route aliasReply 60] ++ rest

/-- The alias leads on to `b.ex`. -/
theorem alias_leads : LeadsTo loopQ qN aliasReply bN := by
  refine ⟨by decide, by decide, rfl, ?_, ?_, by simp [aliasReply],
    ⟨[], qToB, by simp [aliasReply], ?_, rfl⟩, ?_⟩
  · rintro ⟨a, member, -, -, type⟩
    simp only [aliasReply, List.mem_singleton] at member
    subst member
    revert type; decide
  · rintro ⟨chain, last, t, members, -, data, r, member, same⟩
    have alone := fun x m => List.mem_singleton.1 (members x m)
    rw [alone last (by simp)] at data
    rw [alone r member] at same
    cases data
    revert same; decide
  · exact ⟨rfl, rfl, by decide, bN, rfl, trivial⟩
  · rintro ⟨a, member, -, -, same⟩
    rw [List.mem_singleton.1 member] at same
    revert same; decide

theorem alias_canonical : OneCanonical loopQ qN aliasReply := by
  intro a first b second _ _ _ _ _ _
  rw [List.mem_singleton.1 first, List.mem_singleton.1 second]
  exact ⟨bN, bN, rfl, rfl, rfl⟩

/-- `r`, asking for `target`, matches the query for it. -/
theorem query_matches (target : Name) (r : Message) {code : Fin 16}
    (header : r.header = hdr 30 true 0 false false code)
    (asks : r.question = [{ loopQ with qname := target }]) :
    Matches (query target) route r := by
  refine ⟨target, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · exact (by decide : (decodeHeader (beBytes 2 30 ++ beBytes 2 256)).qr = false)
  · rw [header]; rfl
  · rw [header]
    exact (by decide : (30 : Fin (2 ^ 16)) = (decodeHeader (beBytes 2 30 ++ beBytes 2 256)).id)
  · rw [asks]; exact ⟨⟨rfl, rfl, rfl⟩, trivial⟩

/-- The query for `target` is one for the question of the lookup. -/
theorem asks_for (target : Name) : AsksFor (query target) loopQ target :=
  ⟨target, rfl, rfl, rfl, rfl⟩

/-- The first answer to a query at place `p` is at place `p + 3`: between them
stand only `drained` and `clock`. -/
theorem first_reply (events : List Event) (p : Nat) (target : Name) (r : Message) {code : Fin 16}
    (after : 0 < p)
    (sent : events[p]? = some (.sent 1 route (query target)))
    (drained : events[p + 1]? = some .drained) (time : Nat)
    (clock : events[p + 2]? = some (.clock time))
    (received : events[p + 3]? = some (.received route r 60))
    (header : r.header = hdr 30 true 0 false false code)
    (asks : r.question = [{ loopQ with qname := target }]) :
    FirstReply events 1 0 p (p + 3) route (query target) r := by
  refine ⟨after, by omega, sent, ⟨60, received, query_matches target r header asks, ?_, ?_, ?_⟩, ?_⟩
  · rw [header]; rfl
  · simp [asks, query]
  · exact (by decide : 60 ≤ 512)
  · intro k r' octets low high at_
    obtain rfl | rfl : k = p + 1 ∨ k = p + 2 := by omega
    · rw [drained] at at_; cases at_
    · rw [clock] at at_; cases at_

theorem alias_first (rest : List Event) :
    FirstReply (run rest) 1 0 1 4 route (query qN) aliasReply :=
  first_reply _ 1 qN _ (by omega) rfl rfl 10 rfl rfl rfl rfl

/-- Every CNAME of the alias leads to `b.ex`, and none stands in the address. -/
theorem alias_target {q : Question} {n target : Name} (leads : LeadsTo q n aliasReply target) :
    target = bN := by
  obtain ⟨-, -, -, -, -, -, ⟨chain, last, members, -, data⟩, -⟩ := leads
  rw [List.mem_singleton.1 (members last (by simp))] at data
  cases data; rfl

theorem address_leads_nowhere {q : Question} {n target : Name} :
    ¬ LeadsTo q n addressReply target := by
  rintro ⟨-, -, -, -, -, -, ⟨chain, last, members, -, data⟩, -⟩
  rw [List.mem_singleton.1 (members last (by simp))] at data
  cases data

/-- The alias is no fault of its server. -/
theorem alias_no_fault : ¬ Fault loopQ (query qN) aliasReply := by
  rintro ⟨n, same, -, -, -, code | ⟨-, -, two | ⟨a, first, b, second, holds, other, -⟩⟩ |
    ⟨-, -, ns, member, -⟩⟩
  · exact code (by decide)
  · refine two fun a first b second _ _ _ _ _ _ => ?_
    rw [List.mem_singleton.1 first, List.mem_singleton.1 second]
    exact ⟨bN, bN, rfl, rfl, rfl⟩
  · rw [List.mem_singleton.1 first] at other
    exact other ⟨by decide, rfl⟩
  · cases member

/-! ## Runs that go wrong after the alias -/

/-- `rest` brings no reply before place `i`. -/
def Silent (rest : List Event) (i : Nat) : Prop :=
  ∀ k way r octets, 4 < k → k < i → (run rest)[k]? ≠ some (.received way r octets)

/-- Then the alias is the only reply. -/
theorem only_reply {rest : List Event} {i p j : Nat} {way : Route} {s : Sent}
    {r : Message} (silent : Silent rest i) (before : j < i)
    (first : FirstReply (run rest) 1 0 p j way s r) :
    p = 1 ∧ j = 4 ∧ way = route ∧ s = query qN ∧ r = aliasReply := by
  obtain ⟨after, later, sent, ⟨octets, reply, -⟩, -⟩ := first
  match j with
  | 4 =>
    cases reply
    match p with
    | 1 => cases sent; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | 2 | 3 => cases sent
    | 0 | _ + 4 => omega
  | 0 | 1 | 2 | 3 => cases reply
  | j + 5 => exact absurd reply (silent _ _ _ _ (by omega) before)

theorem silent_start (rest : List Event) : Silent rest 5 := by
  intro k _ _ _ _ _; omega

theorem never_failed {rest : List Event} {i : Nat} (silent : Silent rest i) (server : Endpoint) :
    ¬ Failed (run rest) 1 0 loopQ i server := by
  rintro ⟨p, j, way, s, r, before, first, -, fault⟩
  obtain ⟨-, -, -, rfl, rfl⟩ := only_reply silent before first
  exact alias_no_fault fault

theorem alias_usable (rest : List Event) :
    Usable settings (run rest) 1 0 request 1 4 aliasReply where
  live := by
    refine ⟨by omega, fun k e low high at_ => ?_⟩
    match k with
    | 1 | 2 | 3 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
    | 0 | _ + 4 => omega
  reply := ⟨route, query qN, alias_first _, (by rintro ⟨_, _, way, _⟩; cases way),
    show 10 < 0 + 2000 by decide⟩
  last := by
    intro k route s low high at_
    match k with
    | 2 | 3 => cases at_
    | 0 | 1 | _ + 4 => omega
  alone := by
    rintro ⟨k, _, _, _, _, _, before, first, _⟩
    have := (only_reply (silent_start rest) (by omega) first).2.1
    omega
  whole := rfl
  edns := by simp [request]
  inTime := in_time (show 10 < 5000 by decide)
  serves := ⟨_, List.mem_singleton.2 rfl,
    never_failed (fun _ _ _ _ low high => by omega) _⟩

/-- Whatever path a run gives, the alias is its last step. -/
theorem alias_is_last {rest : List Event} {i : Nat} {path : Path} (after : 4 < i)
    (silent : Silent rest i) (ok : PathOk (run rest) 1 0 loopQ path)
    (follows : ∀ p j r target, Usable settings (run rest) 1 0 request p j r →
      LeadsTo loopQ (path.name loopQ j) r target → OneCanonical loopQ (path.name loopQ j) r →
      ∃ step ∈ path, step.place = j) :
    path.last i = some ⟨4, aliasReply, bN⟩ := by
  have places : ∀ step ∈ path, step.place < i → step.place = 4 ∧ step.reply = aliasReply := by
    intro step member before
    obtain ⟨⟨-, -, p, way, s, -, first⟩, -⟩ := ok.2 step member
    have := only_reply silent before first
    exact ⟨this.2.1, this.2.2.2.2⟩
  have start : path.name loopQ 4 = qN := by
    have none_ : path.filter (·.place < 4) = [] := List.filter_eq_nil_iff.2 fun step member low => by
      have low := of_decide_eq_true low
      have := (places step member (by omega)).1
      omega
    simp only [Path.name, Path.last, none_]; rfl
  obtain ⟨step, member, place⟩ := follows 1 4 aliasReply bN (alias_usable rest)
    (start ▸ alias_leads) (start ▸ alias_canonical)
  have kept : step ∈ path.filter (·.place < i) :=
    List.mem_filter.2 ⟨member, decide_eq_true (by omega)⟩
  have is := List.getLast?_eq_some_getLast (List.ne_nil_of_mem kept)
  generalize List.getLast _ _ = last at is
  obtain ⟨inPath, low⟩ := List.mem_filter.1 (List.mem_of_getLast? is)
  obtain ⟨place, reply⟩ := places last inPath (of_decide_eq_true low)
  have target := (ok.2 last inPath).2
  rw [reply] at target
  rw [Path.last, is]
  obtain ⟨_, _, _⟩ := last
  cases place; cases reply; cases alias_target target; rfl

/-- The alias handed back as the answer, or as an absence, is refused: no
result may come from a reply that leads on. -/
theorem alias_as_result_refuted (used : Message) (result : Result) :
    ¬ LookupsOk settings (run [.ended 1 (some used) result]) := by
  intro ok
  obtain ⟨path, steps, follows, -, places⟩ := (ok.1 0 1 request rfl).1
  have live : Live (run [.ended 1 (some used) result]) 1 0 5 := by
    refine ⟨by omega, fun k e low high at_ => ?_⟩
    match k with
    | 1 | 2 | 3 | 4 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
    | 0 | _ + 5 => omega
  obtain ⟨⟨j, after, before, -⟩, -⟩ := (places 5 live).2.2.2 used result rfl
  rw [Path.since, alias_is_last (by omega) (silent_start _) steps follows] at after
  change 4 < j at after
  omega

/-- The lookup of a run that gives up at place `i`, while time and work are left,
asked its server twice for `b.ex`. -/
theorem gives_up_refuted {rest : List Event} {i : Nat} (after : 4 < i) (early : i < 8)
    (silent : Silent rest i) (live : Live (run rest) 1 0 i)
    (time : ¬ TimeOver settings (run rest) 0 request i)
    (once : ∀ k way s, 4 < k → k < i → (run rest)[k]? = some (.sent 1 way s) → k = 5)
    (ended : (run rest)[i]? = some (.ended 1 none .temporaryFailure)) :
    ¬ LookupsOk settings (run rest) := by
  intro ok
  obtain ⟨path, steps, follows, -, places⟩ := (ok.1 0 1 request rfl).1
  have may := ((places i live).2.2.1 _ ended).2
  rw [Path.since, alias_is_last after silent steps follows] at may
  rcases may with late | ⟨p, j, way, s, r, before, -, first, cut⟩ | failed | ⟨-, spent | tried⟩
  · exact time late
  · obtain ⟨-, -, -, -, rfl⟩ := only_reply silent before first
    rcases cut with ⟨tc, -⟩ | ⟨needs, -⟩
    · cases tc
    · cases needs
  · exact never_failed silent _ (failed _ (List.mem_singleton.2 rfl))
  · obtain ⟨list, distinct, enough, low⟩ := spent
    have few := (distinct.subperm (l₂ := List.range i) fun k m =>
      List.mem_range.2 (low k m).1).length_le
    rw [List.length_range] at few
    exact absurd (enough.trans few) (Nat.not_le.2 early)
  · rcases tried _ (List.mem_singleton.2 rfl) with ⟨list, distinct, enough, sends⟩ | failed
    · have few := (distinct.subperm (l₂ := [5]) fun k m => by
        obtain ⟨before, low, way, s, sent, -⟩ := sends k m
        exact List.mem_singleton.2 (once k way s low before sent)).length_le
      exact absurd (enough.trans few) (by decide)
    · exact never_failed silent _ failed

/-- Giving up at the alias is refused. -/
theorem early_failure_refuted :
    ¬ LookupsOk settings (run [.ended 1 none .temporaryFailure]) := by
  refine gives_up_refuted (i := 5) (by omega) (by omega) (silent_start _) ?_ (in_time (by decide))
    (fun k _ _ _ _ _ => by omega) rfl
  refine ⟨by omega, fun k e low high at_ => ?_⟩
  match k with
  | 1 | 2 | 3 | 4 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
  | 0 | _ + 5 => omega

/-- Asking once for the new name and giving up at once is refused. -/
theorem one_try_refuted :
    ¬ LookupsOk settings
      (run [.sent 1 route (query bN), .ended 1 none .temporaryFailure]) := by
  refine gives_up_refuted (i := 6) (by omega) (by omega) ?_ ?_ (in_time (by decide))
    (fun k _ _ _ _ _ => by omega) rfl
  · intro k _ _ _ low high at_
    obtain rfl : k = 5 := by omega
    cases at_
  · refine ⟨by omega, fun k e low high at_ => ?_⟩
    match k with
    | 1 | 2 | 3 | 4 | 5 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
    | 0 | _ + 6 => omega

/-! ## A server that failed -/

def otherServer : Endpoint := ⟨[198, 51, 100, 3], ⟨53, by decide⟩⟩

/-- A server failure in reply to the query for `q.ex`. -/
def failure : Message := ⟨hdr 30 true 0 false false 2, [loopQ], [], [], []⟩

/-- The first of two servers fails, and is asked again. -/
def askedAgain : List Event :=
  [.asked 1 { request with servers := [server, otherServer] }, .sent 1 route (query qN), .drained,
    .clock 10, .received route failure 60, .sent 1 route (query qN)]

theorem failed_server_again_refuted : ¬ LookupsOk settings askedAgain := by
  intro ok
  obtain ⟨_, -, -, fault, -⟩ := (ok.1 0 1 _ rfl).1
  have live : ∀ i, 0 < i → i ≤ 5 → Live askedAgain 1 0 i := by
    refine fun i after upTo => ⟨after, fun k e low high at_ => ?_⟩
    match k with
    | 1 | 2 | 3 | 4 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
    | 0 | _ + 5 => omega
  have replies : ∀ {p j way s r}, j < 5 → FirstReply askedAgain 1 0 p j way s r →
      j = 4 ∧ p = 1 := by
    rintro p j way s r before ⟨after, later, sent, ⟨_, reply, -⟩, -⟩
    match j with
    | 4 =>
      match p with
      | 1 => exact ⟨rfl, rfl⟩
      | 2 | 3 => cases sent
      | 0 | _ + 4 => omega
    | 0 | 1 | 2 | 3 => cases reply
    | _ + 5 => omega
  refine fault 1 4 failure ?_ route (query qN) rfl ?_ server rfl 5 route (query qN) (by omega)
    (live 5 (by omega) le_rfl) rfl rfl
  · exact {
      live := live 4 (by omega) (by omega)
      reply := ⟨route, query qN, first_reply _ 1 qN _ (by omega) rfl rfl 10 rfl rfl rfl rfl,
        (by rintro ⟨_, _, way, _⟩; cases way), show 10 < 0 + 2000 by decide⟩
      last := by
        intro k _ _ low high at_
        match k with
        | 2 | 3 => cases at_
        | 0 | 1 | _ + 4 => omega
      alone := by
        rintro ⟨k, _, _, _, _, _, before, first, _⟩
        have := (replies (by omega) first).1
        omega
      whole := rfl
      edns := by simp [request]
      inTime := in_time (show 10 < 5000 by decide)
      serves := by
        refine ⟨otherServer, by simp, ?_⟩
        rintro ⟨_, _, _, _, _, before, first, -⟩
        have := (replies (by omega) first).1
        omega }
  · exact ⟨qN, rfl, rfl, by decide, fun refuses => refuses.1 rfl, .inl (by decide)⟩

/-! ## Lookups that do not end -/

/-- A lookup that is over at place `i`, where the resolver goes on, is refused. -/
theorem goes_on_refuted {events : List Event} {h i : Nat} {request : Request}
    (asked : events[0]? = some (.asked h request)) (live : Live events h 0 i)
    (goes : GoesOn events i) (over : TimeOver settings events 0 request i) :
    ¬ LookupsOk settings events := by
  intro ok
  obtain ⟨_, -, -, -, places⟩ := (ok.1 0 h request asked).1
  exact (places i live).2.1.1 goes over

/-- One that goes on at its deadline. -/
theorem past_deadline_refuted :
    ¬ LookupsOk settings [.asked 1 request, .clock 5000, .drained] := by
  refine goes_on_refuted (i := 2) rfl ⟨by omega, fun k e low high at_ => ?_⟩
    (.inr (.inr rfl)) (.inl (by decide))
  obtain rfl : k = 1 := by omega
  cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h

/-- One whose deadline is far off, and whose resolver, 40 minutes later, has a
query to send for another lookup. -/
theorem others_first_refuted :
    ¬ LookupsOk settings [.asked 1 { request with deadline := 10000000 }, .asked 2 request,
      .clock 2400000, .sent 2 route (query qN)] := by
  refine goes_on_refuted (i := 3) rfl ⟨by omega, fun k e low high at_ => ?_⟩
    (.inl ⟨_, _, _, rfl⟩) (.inr (by decide))
  match k with
  | 1 | 2 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
  | 0 | _ + 3 => omega

/-- One that always has one more query to send. -/
def endless : List Event := .asked 1 request :: List.replicate 9 (.sent 1 route (query qN))

theorem endless_refuted : ¬ LookupsOk settings endless := by
  have sends : ∀ k, 0 < k → k < 10 → endless[k]? = some (.sent 1 route (query qN)) := by
    intro k low high
    interval_cases k <;> rfl
  intro ok
  obtain ⟨_, -, -, -, places⟩ := (ok.1 0 1 request rfl).1
  refine (places 9 ⟨by omega, fun k e low high at_ => ?_⟩).2.1.2
    (.inl ⟨_, _, sends 9 (by omega) (by omega)⟩)
    ⟨[1, 2, 3, 4, 5, 6, 7, 8], by decide, by decide, fun k member => ?_⟩
  · cases (sends k low (by omega)).symm.trans at_
    rintro (h | ⟨_, _, h⟩) <;> cases h
  · have : 0 < k ∧ k < 9 := by revert k; decide
    exact ⟨this.2, this.1, .inl ⟨_, _, sends k this.1 (by omega)⟩⟩

/-! ## Results that belong to no lookup -/

/-- Data that no reply gave is refused. -/
theorem data_from_nowhere_refuted (h : Nat) (asks : Request) (records : List RR) :
    ¬ LookupsOk settings [.asked h asks, .ended h none (.data records)] := by
  intro ok
  obtain ⟨_, -, -, -, places⟩ := (ok.1 0 h asks rfl).1
  cases ((places 1 ⟨by omega, by intros; omega⟩).2.2.1 _ rfl).1

/-- A result whose handle no lookup holds any more is refused. -/
theorem second_result_refuted (h : Nat) (asks : Request) (first second : Option Message)
    (a b : Result) :
    ¬ LookupsOk settings [.asked h asks, .ended h first a, .ended h second b] := by
  intro ok
  obtain ⟨p, _, asked, before, held⟩ := ok.2 2 h (.inr ⟨second, b, rfl⟩)
  match p with
  | 0 => exact held 1 _ (by omega) (by omega) rfl (.inr ⟨first, a, rfl⟩)
  | 1 => cases asked
  | _ + 2 => omega

/-! ## The right way -/

/-- The query for `b.ex`, its reply, and the address. -/
def followed : List Event :=
  run [.sent 1 route (query bN), .drained, .clock 20, .received route addressReply 60,
    .ended 1 (some addressReply) (.data [bA])]

theorem followed_live (i : Nat) (after : 0 < i) (upTo : i ≤ 9) : Live followed 1 0 i := by
  refine ⟨after, fun k e low high at_ => ?_⟩
  match k with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases at_; rintro (h | ⟨_, _, h⟩) <;> cases h
  | 0 | _ + 9 => omega

def followedPath : Path := [⟨4, aliasReply, bN⟩]

theorem followed_path : PathOk followed 1 0 loopQ followedPath := by
  refine ⟨List.pairwise_singleton _ _, fun step member => ?_⟩
  cases List.mem_singleton.1 member
  exact ⟨⟨followed_live 4 (by omega) (by omega), rfl, 1, route, query qN, by decide, alias_first _⟩,
    alias_leads⟩

theorem followed_ends (i : Nat) : Ends settings followed 1 0 request i := by
  refine ⟨fun goes => in_time (lt_of_le_of_lt (b := 20) ?_ (by decide)), fun gives => ?_⟩
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | _ + 10 => rcases goes with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
  · rintro ⟨list, distinct, enough, low⟩
    have upTo : i < 8 := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
      | 8 | 9 | _ + 10 => rcases gives with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
    have few := (distinct.subperm (l₂ := List.range i) fun k m =>
      List.mem_range.2 (low k m).1).length_le
    rw [List.length_range] at few
    exact absurd (enough.trans few) (Nat.not_le.2 upTo)

theorem followed_ok : LookupsOk settings followed := by
  refine ⟨fun a h asks at_ => ?_, fun i h at_ => ?_⟩
  · match a with
    | 0 =>
      cases at_
      refine ⟨⟨followedPath, followed_path, ?_, ?_, fun i live => ⟨fun way s sent => ?_,
        followed_ends i, fun result ended => ?_, fun r result ended => ?_⟩⟩,
        fun i again live asked => ?_⟩
      · rintro p j r target usable leads -
        obtain ⟨way, s, ⟨-, -, -, ⟨octets, reply, -⟩, -⟩, -⟩ := usable.reply
        match j with
        | 4 => exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
        | 8 => cases reply; exact absurd leads address_leads_nowhere
        | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 9 | _ + 10 => cases reply
      · rintro p j r usable way s sent fault server goes i route' again later - next
        obtain ⟨_, _, ⟨-, -, sent', ⟨octets, reply, -⟩, -⟩, -⟩ := usable.reply
        cases sent.symm.trans sent'
        match i with
        | 1 =>
          match j with
          | 0 => cases reply
          | _ + 1 => omega
        | 5 =>
          match j with
          | 4 =>
            cases reply
            match p with
            | 1 => cases sent; exact (alias_no_fault fault).elim
            | 5 => exact absurd usable.reply.choose_spec.choose_spec.1.2.1 (by omega)
            | 0 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | _ + 10 => cases sent
          | 0 | 1 | 2 | 3 => cases reply
          | _ + 5 => omega
        | 0 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | _ + 10 => cases next
      · match i with
        | 1 => cases sent; exact asks_for qN
        | 5 => cases sent; exact asks_for bN
        | 0 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | _ + 10 => cases sent
      · match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => cases ended
      · match i with
        | 9 =>
          cases ended
          exact ⟨⟨8, by decide, by omega, followed_live 8 (by omega) (by omega), rfl, 5, route,
            query bN, by decide, first_reply _ 5 bN _ (by omega) rfl rfl 20 rfl rfl rfl rfl⟩,
            fun ⟨_, leads⟩ => address_leads_nowhere leads,
            generalLookup_single rfl rfl rfl rfl rfl (by decide),
            fun loop => absurd loop (no_loop_of_no_cname (by simp [addressReply, RRType.cname]))⟩
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 10 => cases ended
      · match i with
        | 0 => exact absurd live.1 (by omega)
        | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => cases asked
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => cases at_
  · match i with
    | 1 | 5 | 9 =>
      rcases at_ with ⟨_, _, at_⟩ | ⟨_, _, at_⟩ <;> cases at_
      exact ⟨0, request, rfl, followed_live _ (by omega) (by omega)⟩
    | 0 | 2 | 3 | 4 | 6 | 7 | 8 | _ + 10 =>
      rcases at_ with ⟨_, _, at_⟩ | ⟨_, _, at_⟩
      all_goals cases at_

end DnsResolver.Witness
