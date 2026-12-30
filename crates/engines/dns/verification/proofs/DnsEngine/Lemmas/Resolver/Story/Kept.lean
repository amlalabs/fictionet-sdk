import DnsEngine.Lemmas.Resolver.Story.Prefix

/-! # One more event

`Kept` is `LookupOk` with the path of the lookup named. `Adds` is all that one more event
has to do with it, and only while the lookup is live. -/

open Dns Dns.Resolver

set_option autoImplicit false

namespace DnsResolver

variable (set : Settings) (run : List Event) (h a : Nat) (request : Request) (path : Path)

/-- What `LookupOk` asks at place `i`. -/
structure PlaceOk (i : Nat) : Prop where
  asks : ∀ route s, run[i]? = some (.sent h route s) →
    AsksFor s request.question (path.name request.question i)
  ends : Ends set run h a request i
  fails : ∀ result, run[i]? = some (.ended h none result) →
    result = .temporaryFailure ∧ MayFail set run h a request (path.since a i) i
  tells : ∀ r result, run[i]? = some (.ended h (some r) result) →
    let here := { request.question with qname := path.name request.question i }
    (∃ j, path.since a i < j ∧ j < i ∧ Uses run h a path j r) ∧
    (¬ ∃ target, LeadsTo request.question here.qname r target) ∧
    GeneralLookupResultRecommended here r result ∧
    ResolverCnameLoopSignalledRecommended here r result

/-- `LookupOk`, with its path. -/
structure Kept : Prop where
  steps : PathOk run h a request.question path
  follows : ∀ p j r target, Usable set run h a request p j r →
    LeadsTo request.question (path.name request.question j) r target →
    OneCanonical request.question (path.name request.question j) r → ∃ step ∈ path, step.place = j
  avoids : ∀ p j r, Usable set run h a request p j r → ∀ way s, run[p]? = some (.sent h way s) →
    Fault request.question s r → ∀ server, GoesTo run p server way →
    ∀ i route again, j < i → Live run h a i → run[i]? = some (.sent h route again) →
      ¬ GoesTo run i server route
  places : ∀ i, Live run h a i → PlaceOk set run h a request path i

variable {set run h a request path}

theorem Kept.ok (kept : Kept set run h a request path) : LookupOk set run h a request :=
  ⟨path, kept.steps, kept.follows, kept.avoids, fun i live =>
    have at_ := kept.places i live
    ⟨at_.asks, at_.ends, at_.fails, at_.tells⟩⟩

/-- The steps after place `i` do not change where the lookup is at `i`. -/
theorem Path.last_append {path : Path} {step : Step} {i : Nat} (late : i ≤ step.place) :
    Path.last (path ++ [step]) i = path.last i := by
  simp [Path.last, List.filter_append, Nat.not_lt.2 late]

variable (set run h a request path) in
/-- What the event `e`, the next one after `run`, has to keep for a live lookup. `next` are
the steps that it adds to the path. -/
structure Adds (e : Event) (next : List Step) : Prop where
  steps : ∀ step ∈ next, next = [step] ∧ step.place = run.length ∧
    Uses (run ++ [e]) h a path run.length step.reply ∧
    LeadsTo request.question (path.name request.question run.length) step.reply step.target
  follows : ∀ p r target, Usable set (run ++ [e]) h a request p run.length r →
    LeadsTo request.question (path.name request.question run.length) r target →
    OneCanonical request.question (path.name request.question run.length) r → next ≠ []
  avoids : ∀ route again, e = .sent h route again → ∀ p j r, Usable set run h a request p j r →
    ∀ way s, run[p]? = some (.sent h way s) → Fault request.question s r →
    ∀ server, GoesTo run p server way → ¬ GoesTo run run.length server route
  place : PlaceOk set (run ++ [e]) h a request path run.length

theorem snoc_at {i : Nat} {e x : Event} (at_ : (run ++ [e])[i]? = some x) :
    i < run.length ∧ run[i]? = some x ∨ i = run.length ∧ e = x := by
  rcases Nat.lt_trichotomy i run.length with low | rfl | high
  · exact .inl ⟨low, by rwa [List.getElem?_append_left low] at at_⟩
  · exact .inr ⟨rfl, by simpa using at_⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_

theorem PlaceOk.same {run' : List Event} {path' : Path} {i : Nat}
    (same : Same run.length run run') (low : i < run.length)
    (last : path'.last i = path.last i) (young : a < i)
    (uses : ∀ j r, j < i → Uses run h a path j r → Uses run' h a path' j r)
    (ok : PlaceOk set run h a request path i) : PlaceOk set run' h a request path' i := by
  have at_ := same i low
  have there : ∀ q, path'.name q i = path.name q i := fun q => by simp [Path.name, last]
  have since : path'.since a i = path.since a i := by simp [Path.since, last]
  constructor
  · intro route s sent
    rw [there]; exact ok.asks route s (at_ ▸ sent)
  · refine ⟨fun goes over => ok.ends.1 (by simpa only [GoesOn, at_] using goes)
      (same.symm.timeOver (by omega) (by omega) over), fun spends many => ?_⟩
    exact ok.ends.2 (by simpa only [at_] using spends)
      (Same.many (fun k before => same.symm.spends (by omega)) many)
  · intro result ended
    rw [since]
    exact (ok.fails result (at_ ▸ ended)).imp_right (same.mayFail (by omega) (by omega))
  · intro r result ended
    simp only [there, since]
    obtain ⟨⟨j, after, before, use⟩, rest⟩ := ok.tells r result (at_ ▸ ended)
    exact ⟨⟨j, after, before, uses j r before use⟩, rest⟩

/-- A run with one more event keeps what a lookup had, when the event `Adds` to it. -/
theorem Kept.snoc {e : Event} {next : List Step} (kept : Kept set run h a request path)
    (adds : Live run h a run.length → Adds set run h a request path e next)
    (dead : ¬ Live run h a run.length → next = []) :
    Kept set (run ++ [e]) h a request (path ++ next) := by
  have same : Same run.length run (run ++ [e]) := .append run [e]
  have live {i : Nat} (low : i ≤ run.length) (at_ : Live (run ++ [e]) h a i) : Live run h a i :=
    same.symm.live low at_
  have new : ∀ step ∈ next, Live run h a run.length := fun step mem => by
    by_contra no; simp [dead no] at mem
  have last : ∀ i, i ≤ run.length → Path.last (path ++ next) i = path.last i := fun i low => by
    cases steps : next with
    | nil => simp
    | cons step rest =>
      have mem : step ∈ next := by simp [steps]
      obtain ⟨one, place, -⟩ := (adds (new step mem)).steps step mem
      rw [← steps, one]
      exact Path.last_append (by omega)
  have there : ∀ i, i ≤ run.length → Path.name (path ++ next) request.question i =
      path.name request.question i := fun i low => by simp [Path.name, last i low]
  have since : ∀ i, i ≤ run.length → Path.since (path ++ next) a i = path.since a i :=
    fun i low => by simp [Path.since, last i low]
  have old : ∀ step ∈ path, step.place < run.length := fun step mem => by
    obtain ⟨⟨-, -, p, route, s, -, -, -, -, ⟨octets, at_, -⟩, -⟩, -⟩ := kept.steps.2 step mem
    exact (List.getElem?_eq_some_iff.1 at_).1
  have uses : ∀ j r, j < run.length → Uses run h a path j r →
      Uses (run ++ [e]) h a (path ++ next) j r := fun j r low use => by
    obtain ⟨live, whole, p, route, s, after, first⟩ := same.uses low use
    exact ⟨live, whole, p, route, s, by rwa [since j (by omega)], first⟩
  constructor
  · refine ⟨List.pairwise_append.2 ⟨kept.steps.1, ?_, fun step mem step' mem' => ?_⟩,
      fun step mem => ?_⟩
    · cases steps : next with
      | nil => exact .nil
      | cons step rest =>
        have mem : step ∈ next := by simp [steps]
        rw [← steps, ((adds (new step mem)).steps step mem).1]
        exact List.pairwise_singleton _ _
    · rw [((adds (new step' mem')).steps step' mem').2.1]; exact old step mem
    · rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨use, leads⟩ := kept.steps.2 step mem
        have low := old step mem
        exact ⟨uses _ _ low use, by rwa [there _ (by omega)]⟩
      · obtain ⟨-, place, ⟨live, whole, p, route, s, after, first⟩, leads⟩ :=
          (adds (new step mem)).steps step mem
        rw [place, there _ le_rfl]
        exact ⟨⟨live, whole, p, route, s, by rwa [since _ le_rfl], first⟩, leads⟩
  · intro p j r target use leads one
    have inside : j < (run ++ [e]).length := by
      obtain ⟨route, s, ⟨-, -, -, ⟨octets, at_, -⟩, -⟩, -⟩ := use.reply
      exact (List.getElem?_eq_some_iff.1 at_).1
    have low : j ≤ run.length := by simp at inside; omega
    rw [there j low] at leads one
    rcases Nat.lt_or_eq_of_le low with low | rfl
    · obtain ⟨step, mem, place⟩ := kept.follows p j r target (same.symm.usable low use) leads one
      exact ⟨step, List.mem_append_left _ mem, place⟩
    · have adds := adds (live le_rfl use.live)
      obtain ⟨step, mem⟩ := List.exists_mem_of_ne_nil _ (adds.follows p r target use leads one)
      exact ⟨step, List.mem_append_right _ mem, (adds.steps step mem).2.1⟩
  · intro p j r use way s sent fault server goes i route again after live' again_ goes'
    have before : p < j := by obtain ⟨_, _, first, -⟩ := use.reply; exact first.2.1
    rcases snoc_at again_ with ⟨low, again_⟩ | ⟨rfl, is_⟩
    · exact kept.avoids p j r (same.symm.usable (by omega) use) way s
        ((same p (by omega)).symm.trans sent) fault server (same.symm.goesTo (by omega) goes) i
        route again after (live (by omega) live') again_ (same.symm.goesTo (by omega) goes')
    · exact (adds (live le_rfl live')).avoids route again is_ p j r
        (same.symm.usable (by omega) use) way s ((same p (by omega)).symm.trans sent) fault server
        (same.symm.goesTo (by omega) goes) (same.symm.goesTo le_rfl goes')
  · intro i live'
    rcases Nat.lt_trichotomy i run.length with low | rfl | high
    · exact (kept.places i (live (by omega) live')).same same low (last i (by omega)) live'.1
        fun j r before => uses j r (by omega)
    · have ok := (adds (live le_rfl live')).place
      have there := there _ le_rfl
      have since := since _ le_rfl
      refine ⟨by simpa only [there] using ok.asks, ok.ends, by simpa only [since] using ok.fails,
        fun r result ended => ?_⟩
      simp only [there, since]
      obtain ⟨⟨j, after, before, use⟩, rest⟩ := ok.tells r result ended
      exact ⟨⟨j, after, before, uses j r before (same.symm.uses before use)⟩, rest⟩
    · have none_ : (run ++ [e])[i]? = none := List.getElem?_eq_none (by simp; omega)
      exact ⟨by simp [none_], ⟨by simp [GoesOn, none_], by simp [none_]⟩, by simp [none_],
        by simp [none_]⟩

end DnsResolver
