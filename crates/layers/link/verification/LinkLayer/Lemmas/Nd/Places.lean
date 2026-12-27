import LinkLayer.Lemmas.Nd.Recv.SilentAt

/-! # The places given up in the record of a receive

Only `.evict` and `.collect` give a neighbour's place away. A receive does so at most
once, for the neighbour that the received message names: `PlacesForHeard`. -/

open _root_.Link.Calls _root_.Link.Nd

set_option autoImplicit false

namespace LinkLayerState

/-- The event gives no neighbour's place away. -/
def KeepsPlaces : Ev → Prop
  | .evict .. | .collect .. => False
  | _ => True

/-- A silent event that gives no neighbour's place away. -/
structure QuietAt (c : Config) (t : Nat) (e : Ev) : Prop extends LinkSilentAt c t e where
  keeps : KeepsPlaces e

/-- An event with no time is no `.evict` and no `.collect`. -/
theorem keeps_of_untimed {c : Config} {e : Ev} (untimed : (rfc c).time e = none) : KeepsPlaces e := by
  cases e <;> trivial

/-- The event that takes in a frame is no `.evict` and no `.collect`. -/
theorem keeps_of_below {c : Config} {e : Ev} {x} (took : (rfc c).below e = [x]) : KeepsPlaces e := by
  cases e <;> trivial

theorem silent_of_quiet {c : Config} {t : Nat} {es : List Ev} (quiet : ∀ e ∈ es, QuietAt c t e) :
    ∀ e ∈ es, LinkSilentAt c t e := fun e member => (quiet e member).toLinkSilentAt

theorem keeps_of_quiet {c : Config} {t : Nat} {es : List Ev} (quiet : ∀ e ∈ es, QuietAt c t e) :
    ∀ e ∈ es, KeepsPlaces e := fun e member => (quiet e member).keeps

/-- The claim `claim` takes the place of `v` for `x`, which had no entry in `cache` and learns `after`. -/
structure TakesFor {α : Type} (cache : Ip6 → Option Host.Entry) (x : Ip6) (after : Option α)
    (claim : EvictClaim) (v : Ip6) : Prop where
  other : v ≠ x
  named : claim = .peer x ∨ claim = .router x
  absent : cache x = none
  learned : after ≠ none

/-- The place of `a` goes to `x`, by a message that names `x`: before the message, or,
when the message is a Redirect of `a` itself, right after it. -/
inductive TakenFor (claim : EvictClaim) (a x : Ip6) : List Ev → Prop
  | before {t t' : Nat} {b f ip icmp body os disable declined router}
      (named : ip.src = x ∨ ∃ destination, body = .redirect x destination) :
      TakenFor claim a x [.evict t claim a, .nd b f t' ip icmp (.accept body os) disable declined router]
  | redirected {t t' : Nat} {b f ip icmp destination os disable declined router} (sender : ip.src = a) :
      TakenFor claim a x
        [.nd b f t' ip icmp (.accept (.redirect x destination) os) disable declined router, .evict t claim a]

/-- The record `es` gives at most one place away, for the neighbour `x` that the message
names and that had no entry before. `absent pre x` says that `x` has none after `pre`. -/
def PlacesForHeard (absent : List Ev → Ip6 → Prop) (es : List Ev) : Prop :=
  (∀ e ∈ es, KeepsPlaces e) ∨ ∃ pre taken post claim a x, es = pre ++ taken ++ post ∧
    (∀ e ∈ pre ++ post, KeepsPlaces e) ∧ absent pre x ∧ (claim = .peer x ∨ claim = .router x) ∧
    TakenFor claim a x taken

/-- `x` has no entry in the state that `pre` leads to from `q`. -/
def AbsentAfter (c : Config) (q : State) (pre : List Ev) (x : Ip6) : Prop :=
  ∃ q', Machines.Rfc.Runs (· = q) (Step c) pre q' ∧ q'.nd.cache x = none

theorem PlacesForHeard.mono {absent absent' : List Ev → Ip6 → Prop} {es : List Ev}
    (places : PlacesForHeard absent es) (weaker : ∀ pre x, absent pre x → absent' pre x) :
    PlacesForHeard absent' es :=
  places.imp_right fun ⟨pre, taken, post, claim, a, x, split, keep, new, rest⟩ =>
    ⟨pre, taken, post, claim, a, x, split, keep, weaker pre x new, rest⟩

/-- Events that keep every place may follow. -/
theorem PlacesForHeard.append {absent : List Ev → Ip6 → Prop} {es last : List Ev}
    (places : PlacesForHeard absent es) (quiet : ∀ e ∈ last, KeepsPlaces e) :
    PlacesForHeard absent (es ++ last) := by
  obtain keep | ⟨pre, taken, post, claim, a, x, rfl, keep, rest⟩ := places
  · exact .inl (List.forall_mem_append.mpr ⟨keep, quiet⟩)
  · exact .inr ⟨pre, taken, post ++ last, claim, a, x, by simp,
      by rw [← List.append_assoc]; exact List.forall_mem_append.mpr ⟨keep, quiet⟩, rest⟩

/-- Events that keep every place may come first. -/
theorem PlacesForHeard.after {c : Config} {q q' : State} {first es : List Ev}
    (places : PlacesForHeard (AbsentAfter c q') es)
    (run : Machines.Rfc.Runs (· = q) (Step c) first q') (quiet : ∀ e ∈ first, KeepsPlaces e) :
    PlacesForHeard (AbsentAfter c q) (first ++ es) := by
  obtain keep | ⟨pre, taken, post, claim, a, x, rfl, keep, ⟨q1, runs, new⟩, rest⟩ := places
  · exact .inl (List.forall_mem_append.mpr ⟨quiet, keep⟩)
  · exact .inr ⟨first ++ pre, taken, post, claim, a, x, by simp,
      by rw [List.append_assoc]; exact List.forall_mem_append.mpr ⟨quiet, keep⟩,
      ⟨q1, LinkLayerNdRecv.runs_append run runs, new⟩, rest⟩

end LinkLayerState
