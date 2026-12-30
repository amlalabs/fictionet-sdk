import DnsEngine.Lemmas.Resolver.Story.Kept

/-! # What holds of a run holds of a longer one

What came before a place came before every later one. -/

open Dns

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {run : List Event} {h a : Nat} {q : Question} {request : Request}
  {i i' : Nat} {e : Event}

theorem Moved.mono {p : Nat} (low : i ≤ i') (moved : Moved run h a q p i) :
    Moved run h a q p i' := by
  obtain ⟨k, p', route, s, r, after, before, rest⟩ := moved
  exact ⟨k, p', route, s, r, after, by omega, rest⟩

theorem Lost.mono {route : Route} {p : Nat} (low : i ≤ i') (lost : Lost run route p i) :
    Lost run route p i' := by
  obtain ⟨key, k, is_, after, before, at_⟩ := lost
  exact ⟨key, k, is_, after, by omega, at_⟩

theorem Failed.mono {server : Endpoint} (low : i ≤ i') (failed : Failed run h a q i server) :
    Failed run h a q i' server := by
  obtain ⟨p, j, route, s, r, before, rest⟩ := failed
  exact ⟨p, j, route, s, r, by omega, rest⟩

theorem Served.mono {server : Endpoint} {c : Nat} (low : i ≤ i')
    (served : Served run h a q server c i) : Served run h a q server c i' := by
  refine served.imp ?_ (.imp (.mono low) ?_)
  · exact fun ⟨k, own, s, after, before, rest⟩ => ⟨k, own, s, after, by omega, rest⟩
  · exact fun ⟨p, j, route, s, r, after, before, rest⟩ => ⟨p, j, route, s, r, after, by omega, rest⟩

theorem Many.mono {count count' : Nat} {at_ : Nat → Prop} (low : i ≤ i') (few : count' ≤ count)
    (many : Many count i at_) : Many count' i' at_ := by
  obtain ⟨places, apart, enough, all⟩ := many
  exact ⟨places, apart, by omega, fun k mem => ⟨by have := (all k mem).1; omega, (all k mem).2⟩⟩

/-- One more place, after the others. -/
theorem Many.succ {count : Nat} {at_ : Nat → Prop} (many : Many count i at_) (new : at_ i) :
    Many (count + 1) (i + 1) at_ := by
  obtain ⟨places, apart, enough, all⟩ := many
  refine ⟨i :: places, List.nodup_cons.2 ⟨fun mem => by have := (all i mem).1; omega, apart⟩,
    by simp; omega, fun k mem => ?_⟩
  rcases List.mem_cons.1 mem with rfl | mem
  · exact ⟨by omega, new⟩
  · exact ⟨by have := (all k mem).1; omega, (all k mem).2⟩

theorem OverTcp.mono {b : Nat} (low : i ≤ i') (over : OverTcp run h a request b i) :
    OverTcp run h a request b i' := by
  refine over.imp_right fun ⟨p, j, host, server, s, r, after, before, rest⟩ => ?_
  exact ⟨p, j, host, server, s, r, after, by omega, rest⟩

/-- The time that one more event gives. -/
theorem timeAt_snoc : timeAt (run ++ [e]) (run.length + 1) =
    match e with | .clock t => t | _ => timeAt run run.length := by
  have whole : (run ++ [e]).take (run.length + 1) = run ++ [e] := List.take_of_length_le (by simp)
  have rest : run.take run.length = run := List.take_length
  cases e <;> simp [timeAt, whole, rest]

theorem NoQuery.snoc {j : Nat} (none_ : NoQuery run h j run.length)
    (quiet : ∀ route s, e ≠ .sent h route s) : NoQuery (run ++ [e]) h j (run.length + 1) := by
  intro k route s after before at_
  rcases snoc_at at_ with ⟨low, at_⟩ | ⟨-, is_⟩
  · exact none_ k route s after low at_
  · exact quiet route s is_

/-- The last query of the longer run was the last one before, when the event is none. -/
theorem NoQuery.before {j : Nat} (none_ : NoQuery (run ++ [e]) h j (run.length + 1)) :
    NoQuery run h j run.length :=
  (Same.append run [e]).symm.noQuery le_rfl
    fun k route s after before => none_ k route s after (by omega)

theorem Live.snoc (live : Live run h a run.length) (stays : ¬ Frees h e) :
    Live (run ++ [e]) h a (run.length + 1) := by
  refine ⟨by have := live.1; omega, fun k e' after before at_ => ?_⟩
  rcases snoc_at at_ with ⟨low, at_⟩ | ⟨-, rfl⟩
  · exact live.2 k e' after low at_
  · exact stays

/-- With all its steps behind, a path stays where it is. -/
theorem Path.last_all {path : Path} (old : ∀ step ∈ path, step.place < i) :
    path.last i = path.getLast? := by
  rw [Path.last, List.filter_eq_self.2 fun step mem => by simpa using old step mem]

/-- A query on one way goes to one server. -/
theorem GoesTo.unique {k : Nat} {one two : Dns.Endpoint} {route : Route}
    (first : GoesTo run k one route) (second : GoesTo run k two route) : one = two := by
  cases route with
  | udp host remote => exact first.symm.trans second
  | tcp key =>
    obtain ⟨c, before, at_, last⟩ := first
    obtain ⟨c', before', at_', last'⟩ := second
    rcases Nat.lt_trichotomy c c' with low | rfl | high
    · exact absurd at_' (last c' two low before')
    · rw [at_] at at_'; cases at_'; rfl
    · exact absurd at_ (last' c one high before)

theorem FirstReply.inside {p j : Nat} {route : Route} {s : Sent} {r : Message}
    (first : FirstReply run h a p j route s r) : j < run.length := by
  obtain ⟨-, -, -, ⟨octets, at_, -⟩, -⟩ := first
  exact (List.getElem?_eq_some_iff.1 at_).1

/-- The first answer to a query of the longer run: as before, or the new event. -/
theorem FirstReply.snoc {p j : Nat} {route : Route} {s : Sent} {r : Message}
    (first : FirstReply (run ++ [e]) h a p j route s r) :
    j < run.length ∧ FirstReply run h a p j route s r ∨
      j = run.length ∧ run[p]? = some (.sent h route s) ∧ a < p ∧ p < run.length ∧
        (∃ octets, e = .received route r octets ∧ Answers s route r octets) ∧
        ∀ k r' octets, p < k → run[k]? = some (.received route r' octets) →
          ¬ Answers s route r' octets := by
  have same := Same.append run [e]
  obtain ⟨after, before, sent, ⟨octets, at_, answers⟩, none_⟩ := id first
  rcases snoc_at at_ with ⟨low, -⟩ | ⟨rfl, is_⟩
  · exact .inl ⟨low, same.symm.firstReply low first⟩
  · refine .inr ⟨rfl, (same p before).symm.trans sent, after, before, ⟨octets, is_, answers⟩,
      fun k r' octets' later got => ?_⟩
    have inside := (List.getElem?_eq_some_iff.1 got).1
    exact none_ k r' octets' later inside ((same k inside).trans got)

end DnsResolver
