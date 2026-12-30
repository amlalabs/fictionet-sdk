import DnsEngine.Top.Resolver.Closing

/-! # What a rule on a run reads

Every rule of `LookupsOk` and `ClosesOk` on the place `i` of a run reads only the places before `i`. So
events that come later leave it as it is: `Same n run run'` says that the two runs have the
same first `n` events. -/

open Dns

set_option autoImplicit false

namespace DnsResolver

/-- The first `n` events are the same. -/
def Same (n : Nat) (run run' : List Event) : Prop := ∀ k, k < n → run'[k]? = run[k]?

namespace Same

variable {n : Nat} {run run' : List Event} {h a : Nat} {q : Question} {set : Settings}
  {request : Request}

theorem append (run more : List Event) : Same run.length run (run ++ more) :=
  fun _ low => List.getElem?_append_left low

theorem symm (same : Same n run run') : Same n run' run := fun k low => (same k low).symm

theorem timeAt (same : Same n run run') {i : Nat} (low : i ≤ n) :
    timeAt run' i = timeAt run i := by
  have : run'.take i = run.take i := List.ext_getElem? fun k => by
    rcases Nat.lt_or_ge k i with below | past
    · rw [List.getElem?_take_of_lt below, List.getElem?_take_of_lt below, same k (by omega)]
    · simp [Nat.not_lt.2 past]
  simp [DnsResolver.timeAt, this]

theorem live (same : Same n run run') {i : Nat} (low : i ≤ n) (live : Live run h a i) :
    Live run' h a i :=
  ⟨live.1, fun k e after before at_ => live.2 k e after before (same k (by omega) ▸ at_)⟩

theorem noQuery (same : Same n run run') {j i : Nat} (low : i ≤ n) (none_ : NoQuery run h j i) :
    NoQuery run' h j i :=
  fun k route s after before at_ => none_ k route s after before (same k (by omega) ▸ at_)

theorem firstReply (same : Same n run run') {p j : Nat} {route : Route} {s : Sent} {r : Message}
    (low : j < n) (first : FirstReply run h a p j route s r) :
    FirstReply run' h a p j route s r := by
  obtain ⟨after, before, sent, ⟨octets, received, answers⟩, none_⟩ := first
  exact ⟨after, before, (same p (by omega)).trans sent,
    ⟨octets, (same j low).trans received, answers⟩,
    fun k r' octets low' high at_ => none_ k r' octets low' high (same k (by omega) ▸ at_)⟩

theorem goesTo (same : Same n run run') {k : Nat} {server : Endpoint} {route : Route}
    (low : k ≤ n) (goes : GoesTo run k server route) : GoesTo run' k server route := by
  cases route with
  | udp _ _ => exact goes
  | tcp key =>
    obtain ⟨c, before, at_, last⟩ := goes
    exact ⟨c, before, (same c (by omega)).trans at_,
      fun m other after before at_ => last m other after before (same m (by omega) ▸ at_)⟩

theorem moved (same : Same n run run') {p i : Nat} (low : i ≤ n) (moved : Moved run h a q p i) :
    Moved run' h a q p i := by
  obtain ⟨k, p', route, s, r, after, before, first, way⟩ := moved
  exact ⟨k, p', route, s, r, after, before, same.firstReply (by omega) first, way⟩

theorem lost (same : Same n run run') {route : Route} {j i : Nat} (low : i ≤ n)
    (lost : Lost run route j i) : Lost run' route j i := by
  obtain ⟨key, k, is_, after, before, at_⟩ := lost
  exact ⟨key, k, is_, after, before, (same k (by omega)).trans at_⟩

theorem failed (same : Same n run run') {i : Nat} {server : Endpoint} (low : i ≤ n)
    (failed : Failed run h a q i server) : Failed run' h a q i server := by
  obtain ⟨p, j, route, s, r, before, first, goes, fault⟩ := failed
  exact ⟨p, j, route, s, r, before, same.firstReply (by omega) first,
    same.goesTo (by have := first.2.1; omega) goes, fault⟩

theorem timeOver (same : Same n run run') {i : Nat} (low : i ≤ n) (young : a ≤ n)
    (over : TimeOver set run a request i) : TimeOver set run' a request i := by
  simpa only [TimeOver, same.timeAt low, same.timeAt young] using over

theorem many {count i : Nat} {at_ at_' : Nat → Prop} (each : ∀ k, k < i → at_ k → at_' k)
    (many : Many count i at_) : Many count i at_' := by
  obtain ⟨places, apart, enough, all⟩ := many
  exact ⟨places, apart, enough, fun k mem => ⟨(all k mem).1, each k (all k mem).1 (all k mem).2⟩⟩

theorem spends (same : Same n run run') {k : Nat} (low : k < n) (spends : Spends run h a k) :
    Spends run' h a k := by
  simpa only [Spends, same k low] using spends

theorem costs (same : Same n run run') {k : Nat} (low : k < n) (costs : Costs run h a k) :
    Costs run' h a k := by
  rcases costs with spends | ⟨p, route, s, r, first⟩
  · exact .inl (same.spends low spends)
  · exact .inr ⟨p, route, s, r, same.firstReply low first⟩

theorem overTcp (same : Same n run run') {b i : Nat} (low : i ≤ n)
    (over : OverTcp run h a request b i) : OverTcp run' h a request b i := by
  rcases over with first | ⟨p, j, host, server, s, r, after, before, first, cut, clear⟩
  · exact .inl first
  · refine .inr ⟨p, j, host, server, s, r, after, before, same.firstReply (by omega) first, cut,
      fun ⟨offers, k, p', route, s', r', one, two, three, first', refuses⟩ => clear
        ⟨offers, k, p', route, s', r', one, two, three, same.symm.firstReply (by omega) first',
          refuses⟩⟩

theorem uses (same : Same n run run') {path : Path} {j : Nat} {r : Message} (low : j < n)
    (uses : Uses run h a path j r) : Uses run' h a path j r := by
  obtain ⟨live, whole, p, route, s, since, first⟩ := uses
  exact ⟨same.live (by omega) live, whole, p, route, s, since, same.firstReply low first⟩

theorem usable (same : Same n run run') {p j : Nat} {r : Message} (low : j < n)
    (use : Usable set run h a request p j r) : Usable set run' h a request p j r := by
  obtain ⟨route, s, first, lost, wait⟩ := use.reply
  have before := first.2.1
  have young := use.live.1
  exact {
    live := same.live (by omega) use.live
    reply := ⟨route, s, same.firstReply low first,
      fun lost' => lost (same.symm.lost (by omega) lost'), by
        rwa [same.timeAt (by omega), same.timeAt (by omega)]⟩
    last := same.noQuery (by omega) use.last
    alone := fun moved => use.alone (same.symm.moved (by omega) moved)
    whole := use.whole
    edns := use.edns
    inTime := fun over => use.inTime (same.symm.timeOver (by omega) (by omega) over)
    serves := by
      obtain ⟨server, mem, well⟩ := use.serves
      exact ⟨server, mem, fun failed => well (same.symm.failed (by omega) failed)⟩ }

theorem waited (same : Same n run run') {i : Nat} (low : i ≤ n) (waited : Waited set run h a q i) :
    Waited set run' h a q i := by
  intro p route s after before sent last
  rw [same.timeAt low, same.timeAt (by omega)]
  exact (waited p route s after before ((same p (by omega)).symm.trans sent)
    (same.symm.noQuery low last)).imp_right (.imp (same.moved low) (same.lost low))

theorem tried (same : Same n run run') {b i : Nat} {server : Endpoint} (low : i ≤ n)
    (tried : Tried set run h a request b i server) : Tried set run' h a request b i server :=
  many (fun k before ⟨after, route, s, sent, goes, way⟩ => ⟨after, route, s,
    (same k (by omega)).trans sent, same.goesTo (by omega) goes,
    way.trans ⟨same.overTcp low, same.symm.overTcp low⟩⟩) tried

theorem hopeless (same : Same n run run') {i : Nat} (low : i ≤ n)
    (hopeless : Hopeless run h a request i) : Hopeless run' h a request i := by
  obtain ⟨p, j, route, s, r, before, last, first, cause⟩ := hopeless
  exact ⟨p, j, route, s, r, before, same.noQuery low last, same.firstReply (by omega) first, cause⟩

theorem mayFail (same : Same n run run') {b i : Nat} (low : i ≤ n) (young : a ≤ n)
    (may : MayFail set run h a request b i) : MayFail set run' h a request b i := by
  refine may.imp (same.timeOver low young) (.imp (same.hopeless low) (.imp
    (fun failed server mem => same.failed low (failed server mem))
    (.imp (same.waited low) (.imp (many fun k before => same.costs (by omega)) ?_))))
  exact fun all server mem => (all server mem).imp (same.tried low) (same.failed low)

theorem served (same : Same n run run') {c i : Nat} {server : Endpoint} (low : i ≤ n)
    (served : Served run h a q server c i) : Served run' h a q server c i := by
  refine served.imp ?_ (.imp (same.moved low) ?_)
  · rintro ⟨k, own, s, after, before, sent, goes⟩
    exact ⟨k, own, s, after, before, (same k (by omega)).trans sent, same.goesTo (by omega) goes⟩
  · rintro ⟨p, j, route, s, r, after, before, first, goes, fault⟩
    exact ⟨p, j, route, s, r, after, before, same.firstReply (by omega) first,
      same.goesTo (by have := first.2.1; omega) goes, fault⟩

theorem isOpen (same : Same n run run') {i key : Nat} (low : i ≤ n) (open_ : IsOpen run i key) :
    IsOpen run' i key := by
  obtain ⟨j, server, before, at_, last⟩ := open_
  exact ⟨j, server, before, (same j (by omega)).trans at_,
    fun k after before' => same k (by omega) ▸ last k after before'⟩

theorem aborted (same : Same n run run') {i key : Nat} (low : i ≤ n)
    (aborted : Aborted run i key) : Aborted run' i key := by
  obtain ⟨j, before, at_, open_, last⟩ := aborted
  exact ⟨j, before, (same j (by omega)).trans at_, same.isOpen (by omega) open_,
    fun k after before' => same k (by omega) ▸ last k after before'⟩

theorem noneOutstanding (same : Same n run run') {i key : Nat} (low : i ≤ n)
    (none_ : NoneOutstanding set run i key) : NoneOutstanding set run' i key := by
  intro a h request p s asked live after before sent
  rw [same.timeAt low, same.timeAt (by omega)]
  exact (none_ a h request p s ((same a (by omega)).symm.trans asked) (same.symm.live low live)
    after before ((same p (by omega)).symm.trans sent)).imp_right (.imp (same.moved low)
      (same.lost low))

theorem nonePending (same : Same n run run') {i key : Nat} (low : i ≤ n)
    (none_ : NonePending run i key) : NonePending run' i key :=
  fun a h request c server asked live after before connect goes => same.served low
    (none_ a h request c server ((same a (by omega)).symm.trans asked) (same.symm.live low live)
      after before ((same c (by omega)).symm.trans connect) (same.symm.goesTo low goes))

end Same

end DnsResolver
