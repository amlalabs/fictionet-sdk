module

public import ByteStream.Service

@[expose] public section

namespace ByteStream.Service

instance (c : Config) (s : State) : Decidable (roomWrite c s) := by
  unfold roomWrite Transfer.room Ownership.room
  infer_instance

instance (c : Config) (s : State) : Decidable (roomReceive c s) := by
  unfold roomReceive Transfer.room Ownership.room
  infer_instance

/-- The implementation may keep transport state separately. These
operations describe the owned service endpoint, whose lower calls are
already ordered and authenticated by that transport. Translation failure
is the outer none; an idle source is an Output containing none. -/
structure Implementation where
  Machine : Type
  create : Config → Option Machine
  call : Machine → Input → Option (Output × Machine)
  view : Machine → State
  writeRoom : Machine → Bool
  receiveRoom : Machine → Bool
  holds : Machine → Bool
  holdsWire : Machine → Bool
  retire : Machine → Option Machine

inductive Implementation.Reachable (i : Implementation) (c : Config) : i.Machine → Prop
  | initial {s} : i.create c = some s → Reachable i c s
  | step {s t input output} : Reachable i c s →
      i.call s input = some (output, t) → Reachable i c t

/-- Endpoint refinement is stated on actual operations and observations.
The byte-history, memory and progress theorems below are consequences;
none is an assumption in the endpoint's environment. -/
structure Obligations (i : Implementation) : Prop where
  initial : ∀ c, ∃ s, i.create c = some s ∧ i.view s = {}
  calls : ∀ c s input, i.Reachable c s →
    ∃ output t, i.call s input = some (output, t) ∧
      call c (i.view s) input = (output, i.view t)
  observations : ∀ c s, i.Reachable c s →
    i.writeRoom s = decide (roomWrite c (i.view s)) ∧
    i.receiveRoom s = decide (roomReceive c (i.view s)) ∧
    i.holds s = holds c (i.view s) ∧ i.holdsWire s = holdsWire c (i.view s)
  retirement : ∀ c s, i.Reachable c s →
    i.retire s = if (i.view s).retirable then none else some s

theorem Obligations.traced {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} (run : i.Reachable c s) :
    ∃ history, Traced c (i.view s) history := by
  induction run with
  | @initial s created =>
    obtain ⟨t, ht, hv⟩ := h.initial c
    rw [created] at ht
    cases ht
    rw [hv]
    exact ⟨{}, .initial⟩
  | @step s t input output prev hc ih =>
    obtain ⟨history, trace⟩ := ih
    obtain ⟨o, t', ht, hs⟩ := h.calls c s input prev
    rw [hc] at ht
    cases ht
    have hr := Traced.step input trace
    rw [hs] at hr
    exact ⟨_, hr⟩

theorem Obligations.memory {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} (run : i.Reachable c s) :
    Bounded c.send (i.view s).send ∧ Bounded c.recv (i.view s).recv := by
  obtain ⟨history, trace⟩ := h.traced run
  exact Service.memory trace

theorem Obligations.history {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} (run : i.Reachable c s) :
    ∃ history, Traced c (i.view s) history ∧
      history.send.delivered <+: history.send.accepted ∧
      history.recv.delivered <+: history.recv.accepted := by
  obtain ⟨history, trace⟩ := h.traced run
  exact ⟨history, trace, delivered_prefix trace⟩

inductive Implementation.Run (i : Implementation) :
    i.Machine → List (Input × Output) → i.Machine → Prop
  | nil {s} : Run i s [] s
  | cons {s input output t rest last} : i.call s input = some (output, t) →
      Run i t rest last → Run i s ((input, output) :: rest) last

theorem Implementation.Run.reachable {i : Implementation} {c : Config}
    {s t : i.Machine} {tr} (run : i.Run s tr t) (start : i.Reachable c s) :
    i.Reachable c t := by
  induction run with
  | nil => exact start
  | cons hc _ ih => exact ih (.step start hc)

theorem Obligations.lift {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} {tr : List (Input × Output)} {last : State}
    (start : i.Reachable c s) (run : Run c (i.view s) tr last) :
    ∃ t, i.Run s tr t ∧ i.view t = last := by
  generalize hv : i.view s = g at run
  induction run generalizing s with
  | nil => exact ⟨s, .nil, hv⟩
  | @cons g input output next rest last hc _ ih =>
    obtain ⟨o, t, ht, hs⟩ := h.calls c s input start
    rw [hv, hc] at hs
    cases hs
    obtain ⟨endState, hr, he⟩ := ih (.step start ht) rfl
    exact ⟨endState, .cons ht hr, he⟩

theorem Obligations.drain {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} (start : i.Reachable c s) :
    ∃ (es : List Event) (t : i.Machine),
      i.Run s (es.map fun e => (.pull, .event (some e))) t ∧
      es.length ≤ (i.view s).pending ∧ i.holds t = false := by
  obtain ⟨es, last, run, length, empty⟩ := finite_drain c (i.view s)
  obtain ⟨t, hr, ht⟩ := h.lift start run
  refine ⟨es, t, hr, length, ?_⟩
  rw [(h.observations c t (hr.reachable start)).2.2.1, ht, empty]

theorem Obligations.flush {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} (start : i.Reachable c s) :
    ∃ (ws : List Wire) (t : i.Machine),
      i.Run s (ws.map fun w => (.transmit, .wire (some w))) t ∧
      ws.length ≤ (i.view s).sendPending ∧ i.holdsWire t = false := by
  obtain ⟨ws, last, run, length, empty⟩ := finite_flush c (i.view s)
  obtain ⟨t, hr, ht⟩ := h.lift start run
  refine ⟨ws, t, hr, length, ?_⟩
  rw [(h.observations c t (hr.reachable start)).2.2.2, ht, empty]

theorem Obligations.retirement_empty {i : Implementation} (h : Obligations i)
    {c : Config} {s : i.Machine} (run : i.Reachable c s) (retired : i.retire s = none) :
    (i.view s).send.queue = [] ∧ (i.view s).recv.queue = [] := by
  obtain ⟨history, trace⟩ := h.traced run
  rw [h.retirement c s run] at retired
  split at retired
  · exact Service.retirement_empty trace (by assumption)
  · contradiction


#print axioms Obligations.memory
#print axioms Obligations.history
#print axioms Obligations.drain
#print axioms Obligations.flush
#print axioms Obligations.retirement_empty

end ByteStream.Service
