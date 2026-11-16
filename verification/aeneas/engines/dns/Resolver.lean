import Shape
import Slots

/-! The DNS resolver's command side, through every `step`.

The resolver has one lookup and no table. It takes a query only while it is
idle. The loop is the shared driver, so what is proved here is four small
functions, and then what the driver's theorem gives for them. -/

open Aeneas Aeneas.Std Result
open fictionet_engines dns.state DnsSpec DnsProofs ShapeProofs

namespace ResolverProofs

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false

abbrev TakesQuery := dns.Resolver.Insts.Fictionet_enginesShapeTakesResolverCommand

/-- A waiting lookup whose deadline has come ends with a timeout. -/
def tickR (r : dns.Resolver) (now : fictionet_core.Time) : Bool × dns.Resolver :=
  match r.state with
  | .Waiting q =>
    if now ≥ q.deadline then (true, { r with state := .Complete ⟨q, .Err .Timeout⟩ })
    else (false, r)
  | _ => (false, r)

def wakeR (r : dns.Resolver) : Option fictionet_core.Time :=
  match r.state with
  | .Waiting q => some q.deadline
  | _ => none

/-- Only an idle resolver has room for a query. -/
def roomR (r : dns.Resolver) : Bool :=
  match r.state with
  | .Idle => true
  | _ => false

/-- A new lookup waits if it asks for an address and is not already late. -/
def startS (now : fictionet_core.Time) (q : Query) : State :=
  if q.kind ≠ 1#u16 ∧ q.kind ≠ 28#u16 then .Complete ⟨q, .Err .Unsupported⟩
  else if now ≥ q.deadline then .Complete ⟨q, .Err .Timeout⟩
  else .Waiting q

def takeR (_r : dns.Resolver) (now : fictionet_core.Time) : ResolverCommand → dns.Resolver
  | .Query q => ⟨startS now q, false⟩

theorem tick_eq (r : dns.Resolver) (now : fictionet_core.Time) :
    TakesQuery.TimedInst.tick r now = ok (tickR r now) := by
  rcases r with ⟨state, sent⟩
  cases state with
  | Idle => simp [dns.Resolver.Insts.Fictionet_enginesShapeTimed.tick, State.expire, tickR]
  | Complete value => simp [dns.Resolver.Insts.Fictionet_enginesShapeTimed.tick, State.expire, tickR]
  | Waiting q =>
    by_cases h : now ≥ q.deadline
    · have hv : q.deadline.val ≤ now.val := h
      simp [dns.Resolver.Insts.Fictionet_enginesShapeTimed.tick, State.expire, tickR, h, hv]
    · have hv : ¬ q.deadline.val ≤ now.val := h
      simp [dns.Resolver.Insts.Fictionet_enginesShapeTimed.tick, State.expire, tickR, h, hv]

theorem wake_eq (r : dns.Resolver) : TakesQuery.TimedInst.wake r = ok (wakeR r) := by
  rcases r with ⟨state, sent⟩
  cases state <;> rfl

theorem room_eq (r : dns.Resolver) : TakesQuery.room r = ok (roomR r) := by
  rcases r with ⟨state, sent⟩
  cases state <;> rfl

theorem take_eq (r : dns.Resolver) (now : fictionet_core.Time) (c : ResolverCommand) :
    TakesQuery.take r now c = ok (takeR r now c) := by
  cases c with
  | Query q =>
    by_cases h1 : q.kind = 1#u16 <;> by_cases h28 : q.kind = 28#u16 <;>
      by_cases hl : now ≥ q.deadline <;>
      simp [dns.Resolver.Insts.Fictionet_enginesShapeTakesResolverCommand.take, State.start, takeR,
        startS, h1, h28, hl]

/-- Queries: the resolver's four functions never fail and are these. -/
theorem query_lawful : Lawful TakesQuery (fun _ => True) id tickR wakeR roomR takeR where
  tick_eq s now _ := ⟨(tickR s now).2, tick_eq s now, rfl, trivial⟩
  wake_eq s _ := wake_eq s
  room_eq s _ := room_eq s
  take_eq s now x _ _ := ⟨takeR s now x, take_eq s now x, rfl, trivial⟩

/-- Starting a lookup is the specification's command transition. -/
theorem start_spec (now : fictionet_core.Time) (q : Query) :
    Command now q .idle (observe (startS now q)) := by
  by_cases h1 : q.kind = 1#u16
  · by_cases hl : now ≥ q.deadline
    · simpa [startS, h1, hl, observe] using Command.expired (Or.inl h1) hl
    · simpa [startS, h1, hl, observe] using Command.start (Or.inl h1) (lt_of_not_ge hl)
  · by_cases h28 : q.kind = 28#u16
    · by_cases hl : now ≥ q.deadline
      · simpa [startS, h1, h28, hl, observe] using Command.expired (Or.inr h28) hl
      · simpa [startS, h1, h28, hl, observe] using
          Command.start (Or.inr h28) (lt_of_not_ge hl)
    · simpa [startS, h1, h28, observe] using Command.unsupported ⟨h1, h28⟩

/-- A resolver that has taken a query has no room for another. -/
theorem busy_after_take (r : dns.Resolver) (now : fictionet_core.Time) (c : ResolverCommand) :
    roomR (takeR r now c) = false := by
  cases c with
  | Query q =>
    simp only [takeR, startS]
    split
    · rfl
    · split <;> rfl

/-- A step on queries, from any first-in, first-out input: an idle resolver
takes the first query and leaves every later one in the input. A busy one
takes none. -/
theorem step_query {I : Type} (src : fictionet_core.Source I ResolverCommand)
    (held : I → List ResolverCommand) (valid : I → Prop) (hI : Fifo src held valid)
    (r : dns.Resolver) (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ r1 i1, valid i1 ∧
      dns.Resolver.Insts.Fictionet_coreSMResolverCommand.step src r now i =
        ok (answered tickR wakeR roomR takeR now r (held i), r1, i1) ∧
      (r1, held i1) =
        (match roomR (tickR r now).2, held i with
          | true, c :: rest => (takeR (tickR r now).2 now c, rest)
          | _, items => ((tickR r now).2, items)) := by
  have hM := query_lawful
  obtain ⟨r0, htick, hview0, hgood⟩ := hM.tick_eq r now trivial
  obtain ⟨r1, i1, hv, hstep, hview, hheld, _, _⟩ :=
    drive_refines TakesQuery src (fun _ => True) id tickR wakeR roomR takeR held valid
      hM.room_eq hM.take_eq hM.wake_eq now r r0 i
      htick hview0 hgood (fun _ => hI) hi
  refine ⟨r1, i1, hv, hstep, ?_⟩
  simp only [id, stepped] at hview hheld
  rw [hview, hheld]
  cases hroom : roomR (tickR r now).2 with
  | false => simp [feed_no_room _ _ _ _ hroom]
  | true =>
    cases held i with
    | nil => simp [feed]
    | cons c rest =>
      simp [feed, hroom, feed_no_room _ _ _ _ (busy_after_take (tickR r now).2 now c)]

end
end ResolverProofs
