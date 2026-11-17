module

public import ByteStream.Ownership

@[expose] public section

/-!
The ownership-transfer direction used at a stream boundary. Payloads and
end reasons are parameters; no transport flow-control or authentication
decision is made here. Queue storage is live state. Accepted, delivered and
abandoned bytes belong only to the proof history, never to the provider.

The executable call and the independent byte-conservation invariant cover
arbitrary offers, backpressure, half-close, failure and pulls. Closing a
direction cannot consume a descriptor or wait for data room. A failure can
discard only the suffix still owned by the provider. Ownership already
transferred to the reader is unaffected.
-/

namespace ByteStream.Transfer

open Ownership

structure Range (α : Type) where
  bytes : List α
  backing : Nat
deriving Repr, DecidableEq

def Range.footprint (r : Range α) : Footprint := ⟨r.bytes.length, r.backing⟩

def footprints (q : List (Range α)) : List Footprint := q.map Range.footprint

def contents (q : List (Range α)) : List α := q.flatMap Range.bytes

structure State (α E : Type) where
  queue : List (Range α) := []
  ending : Option E := none
  ended : Bool := false
  failed : Bool := false
deriving Repr, DecidableEq

inductive Action (α E : Type) where
  | offer (span : Range α)
  | finish (why : E)
  | pull
  | fail
deriving Repr, DecidableEq

inductive Result (α E : Type) where
  | accepted
  | refused
  | data (span : Range α)
  | ended (why : E)
  | idle
  | failed
deriving Repr, DecidableEq

def room (c : Limits) (s : State α E) : Prop :=
  s.ending = none ∧ s.failed = false ∧ Ownership.room c (footprints s.queue)

def call (c : Limits) (s : State α E) : Action α E → Result α E × State α E
  | .offer span =>
    if s.ending.isNone ∧ s.failed = false ∧ span.footprint.Fits c ∧
        s.queue.length < c.slots ∧ visible (footprints s.queue) + span.bytes.length ≤ c.bytes then
      (.accepted, { s with queue := s.queue ++ [span] })
    else (.refused, s)
  | .finish why =>
    if s.ending.isNone ∧ s.failed = false then
      (.accepted, { s with ending := some why })
    else (.refused, s)
  | .pull =>
    match s.queue with
    | span :: rest => (.data span, { s with queue := rest })
    | [] =>
      match s.ending with
      | some why =>
        if s.ended = false ∧ s.failed = false then
          (.ended why, { s with ended := true })
        else (.idle, s)
      | none => (.idle, s)
  | .fail => (.failed, { s with queue := [], failed := true })

def Fits (c : Limits) (s : State α E) : Prop :=
  Ownership.Fits c (footprints s.queue) ∧
  (s.failed = true → s.queue = []) ∧ (s.ended = true → s.queue = [] ∧ s.ending.isSome)

theorem initial_fits (c : Limits) : Fits c ({} : State α E) := by
  simp [Fits, footprints, Ownership.empty_fits]

theorem call_fits {c : Limits} {s : State α E} (h : Fits c s) (a : Action α E) :
    Fits c (call c s a).2 := by
  obtain ⟨hq, hf, he⟩ := h
  cases a with
  | offer span =>
    simp only [call]
    split
    · rename_i ha
      obtain ⟨hs, hfail, hr, hn, hb⟩ := ha
      refine ⟨?_, by simp [hfail], ?_⟩
      · have hh : Ownership.offer c (footprints s.queue) span.footprint =
            some (footprints (s.queue ++ [span])) := by
          have hp : span.footprint.Fits c ∧ (footprints s.queue).length < c.slots ∧
              visible (footprints s.queue) + span.footprint.size ≤ c.bytes :=
            ⟨hr, by simpa [footprints] using hn, hb⟩
          rw [Ownership.offer, ite_eq_left hp]
          simp [footprints]
        exact Ownership.offer_fits hq hh
      · intro ended
        have := (he ended).2
        simp_all
    · exact ⟨hq, hf, he⟩
  | finish why =>
    simp only [call]
    split
    · rename_i ha
      exact ⟨hq, hf, fun hend => ⟨(he hend).1, by simp⟩⟩
    · exact ⟨hq, hf, he⟩
  | pull =>
    cases hqueue : s.queue with
    | nil =>
      simp only [call, hqueue]
      split
      · split
        · exact ⟨by simpa [hqueue] using hq, by simp, by simp_all⟩
        · exact ⟨hq, hf, he⟩
      · exact ⟨hq, hf, he⟩
    | cons span rest =>
      simp only [call, hqueue]
      refine ⟨?_, ?_, ?_⟩
      · exact Ownership.tail_fits (by simpa [footprints, hqueue] using hq)
      · intro hfail
        have := hf hfail
        simp_all
      · intro hend
        have := (he hend).1
        simp_all
  | fail =>
    exact ⟨Ownership.empty_fits c, fun _ => rfl, fun hend => ⟨rfl, (he hend).2⟩⟩

inductive Run (c : Limits) : State α E → List (Action α E × Result α E) → State α E → Prop
  | nil {s} : Run c s [] s
  | cons {s a o next rest last} : call c s a = (o, next) →
      Run c next rest last → Run c s ((a, o) :: rest) last

theorem Run.fits {c : Limits} {s t : State α E} {tr}
    (run : Run c s tr t) (h : Fits c s) : Fits c t := by
  induction run with
  | nil => exact h
  | @cons s a o next rest last hc _ ih => exact ih (by simpa [hc] using call_fits h a)

/-- All variable-size live state is in the queue. The flags and optional
end reason have fixed size when the provider's end representation does. -/
theorem run_memory {c : Limits} {s : State α E} {tr}
    (run : Run c {} tr s) :
    s.queue.length ≤ c.slots ∧ visible (footprints s.queue) ≤ c.bytes ∧
      pinned (footprints s.queue) ≤ c.slots * c.backing := by
  have := Ownership.memory (run.fits (initial_fits c)).1
  simpa [footprints] using this

theorem room_accepts {c : Limits} {s : State α E} {span : Range α}
    (hr : room c s) (hs : span.footprint.Fits c) :
    call c s (.offer span) = (.accepted, { s with queue := s.queue ++ [span] }) := by
  have hsize := hs.2.1
  obtain ⟨hseal, hfailed, hn, hb⟩ := hr
  have hc : visible (footprints s.queue) + span.bytes.length ≤ c.bytes := by
    simp only [Range.footprint] at hsize
    omega
  have hn' : s.queue.length < c.slots := by simpa [footprints] using hn
  simp only [call]
  rw [ite_eq_left ⟨by simp [hseal], hfailed, hs, hn', hc⟩]

theorem refused_unchanged (c : Limits) (s : State α E) (a : Action α E)
    (h : (call c s a).1 = .refused) : (call c s a).2 = s := by
  cases a <;> simp only [call] at h ⊢
  all_goals repeat' first | split at h | split
  all_goals simp_all

theorem finish_without_room (c : Limits) (s : State α E) (why : E)
    (h : s.ending = none) (hf : s.failed = false) :
    call c s (.finish why) = (.accepted, { s with ending := some why }) := by
  simp [call, h, hf]

/-- The ghost history is separate from State. A failed direction may
abandon its pending suffix but cannot retract or change delivered bytes. -/
structure History (α : Type) where
  accepted : List α := []
  delivered : List α := []
  abandoned : List α := []
deriving Repr, DecidableEq

def History.advance (h : History α) (s : State α E) (a : Action α E)
    (o : Result α E) : History α :=
  match a, o with
  | .offer span, .accepted => { h with accepted := h.accepted ++ span.bytes }
  | .pull, .data span => { h with delivered := h.delivered ++ span.bytes }
  | .fail, .failed => { h with abandoned := contents s.queue ++ h.abandoned }
  | _, _ => h

def Conserves (s : State α E) (h : History α) : Prop :=
  h.accepted = h.delivered ++ contents s.queue ++ h.abandoned ∧
  (s.failed = false → h.abandoned = [])

theorem initial_conserves : Conserves ({} : State α E) ({} : History α) := by
  simp [Conserves, contents]

theorem call_conserves {c : Limits} {s : State α E} {h : History α}
    (hc : Conserves s h) (a : Action α E) :
    Conserves (call c s a).2 (h.advance s a (call c s a).1) := by
  obtain ⟨hb, ha⟩ := hc
  cases a with
  | offer span =>
    simp only [call]
    split
    · rename_i hp
      have hab := ha hp.2.1
      simp_all [Conserves, History.advance, contents, List.flatMap_append, List.append_assoc]
    · exact ⟨hb, ha⟩
  | finish why =>
    simp only [call]
    split <;> exact ⟨hb, ha⟩
  | pull =>
    cases hqueue : s.queue with
    | nil =>
      simp only [call, hqueue]
      split
      · split <;> simp_all [Conserves, History.advance]
      · exact ⟨hb, ha⟩
    | cons span rest =>
      simp only [call, hqueue, History.advance, Conserves]
      constructor
      · simpa [contents, hqueue, List.append_assoc] using hb
      · exact ha
  | fail =>
    simp only [call, History.advance, Conserves]
    constructor
    · simpa [contents, List.append_assoc] using hb
    · simp

inductive Traced (c : Limits) : State α E → History α → Prop
  | initial : Traced c {} {}
  | step {s h} (a : Action α E) : Traced c s h →
      Traced c (call c s a).2 (h.advance s a (call c s a).1)

theorem Traced.invariant {c : Limits} {s : State α E} {h : History α}
    (hr : Traced c s h) : Fits c s ∧ Conserves s h := by
  induction hr with
  | initial => exact ⟨initial_fits c, initial_conserves⟩
  | step a _ ih => exact ⟨call_fits ih.1 a, call_conserves ih.2 a⟩

/-- At every cut of any execution, the reader has exactly a prefix of the
writer's accepted bytes. Ownership transfers neither invent nor repeat. -/
theorem delivered_prefix {c : Limits} {s : State α E} {h : History α}
    (hr : Traced c s h) : h.delivered <+: h.accepted := by
  rw [hr.invariant.2.1, List.append_assoc]
  exact List.prefix_append _ _

theorem call_end_abandoned {c : Limits} {s : State α E} {h : History α}
    (fit : Fits c s) (hc : Conserves s h)
    (he : s.ended = true → h.abandoned = []) (a : Action α E) :
    (call c s a).2.ended = true →
      (h.advance s a (call c s a).1).abandoned = [] := by
  cases a with
  | offer span =>
    simp only [call]
    split <;> exact he
  | finish why =>
    simp only [call]
    split <;> exact he
  | pull =>
    cases hq : s.queue with
    | cons span rest => simpa [call, hq, History.advance] using he
    | nil =>
      simp only [call, hq]
      split
      · split
        · rename_i hp
          simpa [History.advance] using (fun (_ : True) => hc.2 hp.2)
        · exact he
      · exact he
  | fail =>
    intro ended
    have hq := (fit.2.2 ended).1
    simp [call, History.advance, hq, contents, he ended]

theorem Traced.end_abandoned {c : Limits} {s : State α E} {h : History α}
    (hr : Traced c s h) : s.ended = true → h.abandoned = [] := by
  induction hr with
  | initial => simp
  | step a prev ih => exact call_end_abandoned prev.invariant.1 prev.invariant.2 ih a

/-- An observed end certifies every accepted byte, even after a later
failure. The transport/authentication layer justifies the end reason. -/
theorem ended_complete {c : Limits} {s : State α E} {h : History α}
    (hr : Traced c s h) (ended : s.ended = true) : h.delivered = h.accepted := by
  have hq := (hr.invariant.1.2.2 ended).1
  simpa [hq, contents, hr.end_abandoned ended] using hr.invariant.2.1.symm

theorem accepted_frozen {c : Limits} {s : State α E} {h : History α}
    (closed : s.ending.isSome ∨ s.failed = true) (a : Action α E) :
    (h.advance s a (call c s a).1).accepted = h.accepted := by
  cases a <;> simp only [call]
  all_goals repeat' first | split
  all_goals simp_all [History.advance]

def holds (s : State α E) : Bool :=
  !s.queue.isEmpty || (s.ending.isSome && !s.ended && !s.failed)

theorem holds_pull (c : Limits) (s : State α E) :
    holds s = true ↔ (call c s .pull).1 ≠ .idle := by
  cases s with
  | mk q ending ended failed =>
    cases q <;> cases ending <;> cases ended <;> cases failed <;> simp [holds, call]

def pending (s : State α E) : Nat := s.queue.length + if s.ended then 0 else 1

theorem pull_decreases {c : Limits} {s : State α E}
    (h : (call c s .pull).1 ≠ .idle) : pending (call c s .pull).2 < pending s := by
  cases hq : s.queue with
  | cons span rest => simp [call, hq, pending]
  | nil =>
    simp only [call, hq] at h ⊢
    split at h
    · rename_i why hs
      split at h
      · rename_i hp
        simp [hs, hp, pending, hq]
      · simp at h
    · simp at h

/-- A bounded number of actual output transfers reaches a source with no
output. No refused command or empty pull is counted as progress. -/
theorem finite_drain (c : Limits) (s : State α E) :
    ∃ tr t, Run c s tr t ∧ tr.length ≤ pending s ∧ holds t = false ∧
      ∀ a o, (a, o) ∈ tr → a = .pull ∧ o ≠ .idle := by
  by_cases hi : (call c s .pull).1 = .idle
  · refine ⟨[], s, .nil, by simp, ?_, by simp⟩
    have := holds_pull c s
    cases hh : holds s <;> simp_all
  · obtain ⟨tr, t, hr, hn, ht, hall⟩ := finite_drain c (call c s .pull).2
    refine ⟨(.pull, (call c s .pull).1) :: tr, t, .cons rfl hr, ?_, ht, ?_⟩
    · have := pull_decreases hi
      simp only [List.length_cons]
      omega
    · intro a o hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact ⟨rfl, hi⟩
      · exact hall a o hm
termination_by pending s
decreasing_by exact pull_decreases hi

#print axioms run_memory
#print axioms delivered_prefix
#print axioms ended_complete
#print axioms accepted_frozen
#print axioms room_accepts
#print axioms finite_drain

end ByteStream.Transfer
