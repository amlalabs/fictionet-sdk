import DnsEngine.Lemmas.Resolver.Cased
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.Story.Own

/-! # A lookup sends a query -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x x' : Held} {ps : List Nat}

/-- Of servers that all differ, an endpoint names one. -/
theorem same_server {servers : List lookup.ServerRow} (apart : (endpoints servers).Nodup)
    {s s' : lookup.ServerRow} (mem : s ∈ servers) (mem' : s' ∈ servers)
    (same : epOf(s.remote) = epOf(s'.remote)) : s = s' :=
  List.inj_on_of_nodup_map apart mem mem' same

variable {flight : lookup.Attempt} {wait : U64} {server : lookup.ServerRow} {s : Sent}

/-- The lookup sent the query `s`: `flight`, to `server`, and waits `wait` for the reply. -/
theorem Going.sends (kept : Kept set run h a request path)
    (going : Going set opened run h a request path x ps) {most : U32}
    (sends : x.Sent x' most flight wait) (fits : set.sends = most.val)
    (chosen : Next x.row x.servers most flight.server server) (well : server.removed = false)
    (apart : (endpoints x.servers).Nodup) (by_ : SentBy x.row.question flight s)
    (time : timeAt run run.length = opened + flight.sent.val)
    (goes : GoesTo run run.length epOf(server.remote) (wayOf flight.route))
    (way : (∃ key, flight.route = .Tcp key) ↔ x.row.tcp = true)
    (offers : flight.opt.isSome = x.row.edns) (long : set.wait (wayOf flight.route) ≤ wait.val)
    (inTime : InTime set run a request (.sent h (wayOf flight.route) s)) :
    Kept set (run ++ [.sent h (wayOf flight.route) s]) h a request path ∧
      Going set opened (run ++ [.sent h (wayOf flight.route) s]) h a request path x'
        (ps ++ [run.length]) := by
  obtain ⟨attempts, ⟨next, next_, row⟩, less, size, turns⟩ := sends
  have is_ := chosen.1
  have rows : ∀ (k : Nat) s, x.servers[k]? = some s → ∃ tried next udp tcp,
      x'.servers[k]? = some { s with tried, next, udp_sends := udp, tcp_sends := tcp } ∧
      udp.val = s.udp_sends.val + (if k = flight.server.val ∧ x.row.tcp = false then 1 else 0) ∧
      tcp.val = s.tcp_sends.val + if k = flight.server.val ∧ x.row.tcp = true then 1 else 0 :=
    fun k s at_ => let ⟨tried, next, udp, tcp, at', isUdp, isTcp, _⟩ := turns k s at_
      ⟨tried, next, udp, tcp, at', isUdp, isTcp⟩
  have known := going.known
  have e_ : ∀ e, (run ++ [Event.sent h (wayOf flight.route) s])[run.length]? = some e →
      Event.sent h (wayOf flight.route) s = e := by simp
  have same := Same.append run [.sent h (wayOf flight.route) s]
  have stays : ¬ Frees h (.sent h (wayOf flight.route) s) := by simp [Frees]
  have unheard : ∀ flight' ∈ x.attempts,
      Unheard x.row.question (.sent h (wayOf flight.route) s) flight' :=
    fun _ _ _ _ _ _ got => nomatch got
  have none_ : ∀ p r, ¬ Usable set (run ++ [.sent h (wayOf flight.route) s]) h a request p
      run.length r := fun p r use => going.flying.unusable unheard use
  have old : ∀ s₁ ∈ x.servers, ∃ s₂ ∈ x'.servers, s₂.remote = s₁.remote ∧
      s₂.removed = s₁.removed := fun s₁ mem => by
    obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨_, _, _, _, at_', -⟩ := rows k s₁ at_
    exact ⟨_, List.mem_of_getElem? at_', rfl, rfl⟩
  have tcpWay : (∃ key, wayOf flight.route = .tcp key) ↔ x.row.tcp = true := way_tcp.trans way
  have question : x'.row.question = x.row.question := by rw [row]
  have tcp : x'.row.tcp = x.row.tcp := by rw [row]
  have edns : x'.row.edns = x.row.edns := by rw [row]
  have at_ : (run ++ [Event.sent h (wayOf flight.route) s])[run.length]? =
      some (.sent h (wayOf flight.route) s) := by simp
  have goes' := same.goesTo le_rfl goes
  have costs : Costs (run ++ [.sent h (wayOf flight.route) s]) h a run.length :=
    .inl ⟨known.young, .inl ⟨_, _, at_⟩⟩
  have since : path.since a run.length < run.length := by
    unfold Path.since
    cases last : path.last run.length with
    | none => exact known.young
    | some step =>
      exact known.old step (List.mem_of_mem_filter (List.mem_of_getLast? last))
  constructor
  · simpa using kept.snoc (next := []) (fun _ => {
      steps := by simp
      follows := fun p r _ use => (none_ p r use).elim
      avoids := fun route again is_' p j r use way' s' sent fault server' goes₁ goes₂ => by
        injection is_' with _ route_ again_
        subst route_ again_
        obtain ⟨s₁, mem, same_, removed⟩ :=
          going.serving.removed p j r use way' s' sent fault server' goes₁
        have one := same_server apart mem (List.mem_of_getElem? is_)
          (same_.trans (goes₂.unique goes))
        rw [one, well] at removed
        cases removed
      place := {
        asks := fun route s' sent => by
          have sent := e_ _ sent
          injection sent with _ route_ s_
          subst route_ s_
          obtain ⟨cased, run_, rfl⟩ := by_
          obtain ⟨n, -, named, equiv⟩ := cased_named going.asking.valid going.asking.named run_
          exact ⟨n, named, equiv, going.asking.type, going.asking.class⟩
        ends := ⟨inTime.snoc known.young, fun _ => going.working.few (by omega)⟩
        fails := fun _ ended => nomatch e_ _ ended
        tells := fun _ _ ended => nomatch e_ _ ended } }) fun _ => rfl
  · exact {
      state := by rw [row]; exact going.state
      known := known.snoc stays
      asking := by rw [question]; exact going.asking.snoc known
      bounds := by
        have bounds := going.bounds.snoc (e := .sent h (wayOf flight.route) s) known
        exact ⟨bounds.start, by rw [row]; exact bounds.deadline, by rw [row]; exact bounds.tcpFirst,
          by rw [row]; exact bounds.needs, by rw [row]; exact bounds.edns⟩
      flying := {
        order := List.pairwise_append.2 ⟨going.flying.order, by simp, fun p mem q last => by
          obtain ⟨_, _, _, _, ⟨_, _, sent, _⟩, _⟩ := pairs_mem going.flying.flights mem
          rw [List.mem_singleton.1 last]
          exact (List.getElem?_eq_some_iff.1 sent).1⟩
        flights := by
          rw [attempts]
          refine List.rel_append (pairs_imp going.flying.flights fun p flight' mem flies => ?_)
            (.cons ?_ .nil)
          · exact (flies.snoc known (unheard _ mem)).row question fun k s₁ at_ =>
              let ⟨_, _, _, _, at_', _⟩ := rows k s₁ at_
              ⟨_, at_', rfl⟩
          · obtain ⟨_, _, _, _, at_', -⟩ := rows _ _ is_
            refine ⟨by rwa [known.since], (same.timeAt le_rfl).trans time,
              ⟨s, by rwa [question], at_, fun k r octets later got => ?_⟩, _, at_', goes'⟩
            have := (List.getElem?_eq_some_iff.1 got).1
            simp at this
            omega
        gone := fun p route s' after sent => by
          rcases snoc_at sent with ⟨-, sent⟩ | ⟨rfl, -⟩
          · exact gone_snoc same ((going.flying.gone p route s' after sent).imp_left (by simp [·]))
          · simp
        ways := by simpa [attempts, tcp, or_imp, forall_and] using ⟨going.flying.ways, way⟩
        offers := by simpa [attempts, edns, or_imp, forall_and] using ⟨going.flying.offers, offers⟩
        clear := fun udp p route s' after sent => by
          rw [known.since] at after
          rcases snoc_at sent with ⟨-, sent⟩ | ⟨rfl, -⟩
          · refine (going.flying.clear (tcp ▸ udp) p route s' after sent).imp
              (by simp [·]) (.imp ?_ (·.snoc known))
            exact fun ⟨j, r, first⟩ => ⟨j, r, same.firstReply first.inside first⟩
          · simp
        plain := fun udp p s' refused => by
          rw [tcp] at udp
          rw [edns]
          exact going.flying.refuses known
            (fun _ _ _ _ _ ⟨_, _, _, ⟨_, got, _⟩, _⟩ => nomatch e_ _ got) udp refused }
      working := going.working.spend costs (by omega)
      serving := going.serving.snoc (fun s₁ mem => by
        obtain ⟨s₂, mem', remote, removed⟩ := old s₁ mem
        exact ⟨s₂, mem', remote, by simp [removed], fun gone => .inl (removed ▸ gone)⟩)
        fun p r use => (none_ p r use).elim
      counted := fun s' mem => by
        obtain ⟨k, at_'⟩ := List.getElem?_of_mem mem
        obtain ⟨s₁, at₁⟩ : ∃ s₁, x.servers[k]? = some s₁ :=
          ⟨_, List.getElem?_eq_getElem (size ▸ (List.getElem?_eq_some_iff.1 at_').1)⟩
        obtain ⟨tried, next, udp, tcp', at₂, isUdp, isTcp⟩ := rows k s₁ at₁
        rw [at₂] at at_'
        cases at_'
        have counts := going.counted s₁ (List.mem_of_getElem? at₁)
        have more : ∀ {way : Prop} {old new : Nat} {c : Prop} [Decidable c],
            Many old run.length (Asked run h a path way epOf(s₁.remote)) →
            new = old + (if c then 1 else 0) → (c → k = flight.server.val ∧
              (way ↔ x.row.tcp = true)) →
            Many new (run ++ [Event.sent h (wayOf flight.route) s]).length
              (Asked (run ++ [.sent h (wayOf flight.route) s]) h a path way epOf(s₁.remote)) := by
          intro way old new c _ many is_new here
          rw [snoc_length, is_new]
          split
          · rename_i yes
            obtain ⟨rfl, over⟩ := here yes
            rw [is_] at at₁
            cases at₁
            exact (known.asked_snoc many).succ
              ⟨by rwa [known.since], _, s, at_, goes', tcpWay.trans over.symm⟩
          · exact (known.asked_snoc many).mono (by omega) le_rfl
        exact ⟨more counts.1 isUdp fun yes => ⟨yes.1, by simp [yes.2]⟩,
          more counts.2 isTcp fun yes => ⟨yes.1, by simp [yes.2]⟩⟩
      next := fun p route s' after sent last => by
        rw [row]
        simp only
        rcases snoc_at sent with ⟨inside, sent⟩ | ⟨rfl, is_⟩
        · exact absurd at_ (last _ _ _ inside (by simp))
        · injection is_ with _ route_ _
          subst route_
          left
          rw [same.timeAt le_rfl]
          omega
      tcp := by
        rw [tcp]
        exact going.tcp.trans (known.overTcp fun _ p host server' s' r _ first => by
          rcases first.snoc with ⟨low, -⟩ | ⟨-, -, -, -, ⟨octets, got, -⟩, -⟩
          · omega
          · cases got).symm
      pending := going.pending.snoc nofun fun to_ ⟨overTcp, k, s₁, at₁, to', can, turn⟩ => by
        by_cases here : k.val = flight.server.val
        · rw [here, is_] at at₁
          cases at₁
          obtain ⟨own, route⟩ := tcpWay.2 overTcp
          exact .inr fun c low => .inl
            ⟨run.length, own, s, low, by simp, route ▸ at_, to' ▸ route ▸ goes'⟩
        · obtain ⟨tried, _, _, tcp', at₂, -, isTcp, new⟩ := turns k s₁ at₁
          refine .inl ⟨tcp.trans overTcp, k, _, at₂, to',
            ⟨can.1, by simpa [isTcp, here] using can.2⟩, ?_⟩
          rw [row]
          intro again
          obtain ⟨before, open_⟩ := new here again
          refine (open_ fun s' mem ask => ?_).elim
          have first := ((next_iff apart).1 chosen).2.2
          split at turn <;> rename_i first_ <;> rw [first_] at first
          · exact absurd (congrArg _ (turn.trans first.symm)) here
          · exact turn before s' mem ((askable_iff fits).1 (overTcp ▸ ask)) }

end DnsResolver
