import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::step`, the one place proofs read it

`step` dispatches one input to its handler: a lookup request to `lookup`, a
connection event to `established`, `lose_connection`, `remove_opening` or
`abort_connection`, a draw to `entropy`, a size reduction to `reduce_udp`, a
cancel to `cancel`, a tick to `tick::Dns::tick` (when the clock stays below
`CLOCK_LIMIT`), and a drain to the output queue (`Queue::pop`, then
`Queued::emit`). `dns_step_effect` states a run as `DnsStepRun`, one
constructor per input and outcome; it is the only proof that unfolds
`Dns.step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `step` on an input did: the output it answered and the
resolver after. -/
inductive DnsStepRun (s : Dns L S A C Q P X) :
    Input S → Option Output → Dns L S A C Q P X → Prop
  | lookup {request : Lookup S} {o : Option Output} {s' : Dns L S A C Q P X}
      (look : Dns.lookup s request = ok (o, s')) :
      DnsStepRun s (.Lookup request) o s'
  | partialRead (key : U64) : DnsStepRun s (.PartialRead key) none s
  | established {c : Connection} {s' : Dns L S A C Q P X}
      (opened : Dns.established s c = ok s') :
      DnsStepRun s (.Established c) none s'
  | closed {key : U64} {s' : Dns L S A C Q P X}
      (lose : Dns.lose_connection s key = ok s') :
      DnsStepRun s (.Closed key) none s'
  | connectFailed {l r : Endpoint} {s' : Dns L S A C Q P X}
      (settle : Dns.remove_opening s l r = ok s') :
      DnsStepRun s (.ConnectFailed l r) none s'
  | abortConnection {key : U64} {s' : Dns L S A C Q P X}
      (abort : Dns.abort_connection s key = ok s') :
      DnsStepRun s (.AbortConnection key) none s'
  | serverIdlePolicy (ms : U64) :
      DnsStepRun s (.ServerIdlePolicy ms) none { s with server_idle := some ms }
  | entropy {id port : U16} {s' : Dns L S A C Q P X}
      (draw : Dns.entropy s id port = ok s') :
      DnsStepRun s (.Entropy id port) none s'
  /-- A drain of an empty queue. -/
  | drainEmpty {q : fictionet_core.queue.Queue Queued Q}
      (pop : fictionet_core.queue.Queue.pop s.output = ok (none, q)) :
      DnsStepRun s .Drain none { s with output := q }
  /-- A drain that takes the first queued output. -/
  | drained {q : fictionet_core.queue.Queue Queued Q} {item : Queued} {out : Output}
      (pop : fictionet_core.queue.Queue.pop s.output = ok (some item, q))
      (emit : Queued.emit item = ok out) :
      DnsStepRun s .Drain (some out) { s with output := q }
  /-- A tick that keeps the clock below `CLOCK_LIMIT`. -/
  | tick {elapsed left : U64} {s' : Dns L S A C Q P X}
      (limit : CLOCK_LIMIT - s.now = ok left)
      (fits : elapsed < left)
      (advance : tick.Dns.tick s elapsed = ok s') :
      DnsStepRun s (.Tick elapsed) none s'
  /-- A tick that would reach `CLOCK_LIMIT`: ignored. -/
  | tickLate {elapsed left : U64}
      (limit : CLOCK_LIMIT - s.now = ok left)
      (late : ¬ elapsed < left) :
      DnsStepRun s (.Tick elapsed) none s
  | reduceUdp {handle : U64} {size : U16} {s' : Dns L S A C Q P X}
      (reduce : Dns.reduce_udp s handle size = ok s') :
      DnsStepRun s (.ReduceUdp handle size) none s'
  | cancel {handle : U64} {s' : Dns L S A C Q P X}
      (drop : Dns.cancel s handle = ok s') :
      DnsStepRun s (.Cancel handle) none s'

private theorem dns_step_of_run {s s' : Dns L S A C Q P X} {input : Input S}
    {o : Option Output} (run : DnsStepRun s input o s') : Dns.step s input = ok (o, s') := by
  cases run with
  | lookup look => unfold Dns.step; exact look
  | partialRead => unfold Dns.step; rfl
  | established opened => unfold Dns.step; simp only [opened, bind_ok, bind_tc_ok]
  | closed lose => unfold Dns.step; simp only [lose, bind_ok, bind_tc_ok]
  | connectFailed settle => unfold Dns.step; simp only [settle, bind_ok, bind_tc_ok]
  | abortConnection abort => unfold Dns.step; simp only [abort, bind_ok, bind_tc_ok]
  | serverIdlePolicy => unfold Dns.step; rfl
  | entropy draw => unfold Dns.step; simp only [draw, bind_ok, bind_tc_ok]
  | drainEmpty pop =>
    unfold Dns.step; simp only [pop, bind_ok, bind_tc_ok, uncurry_apply_pair]
  | drained pop emit =>
    unfold Dns.step; simp only [pop, bind_ok, bind_tc_ok, uncurry_apply_pair, emit]
  | tick limit fits advance =>
    unfold Dns.step; simp only [limit, bind_ok, bind_tc_ok, fits, ↓reduceIte, advance]
  | tickLate limit late =>
    unfold Dns.step; simp only [limit, bind_ok, bind_tc_ok, late, ↓reduceIte]
  | reduceUdp reduce => unfold Dns.step; simp only [reduce, bind_ok, bind_tc_ok]
  | cancel drop => unfold Dns.step; simp only [drop, bind_ok, bind_tc_ok]

/-- Read the pair a run of `step` answered. -/
private theorem dns_step_pair {o o' : Option Output} {s1 s' : Dns L S A C Q P X}
    (h : (ok (o', s1) : Result (Option Output × Dns L S A C Q P X)) = ok (o, s')) :
    o = o' ∧ s' = s1 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (ok_inj h)
  exact ⟨h1.symm, h2.symm⟩

private theorem dns_step_run_of {s s' : Dns L S A C Q P X} {input : Input S}
    {o : Option Output} (h : Dns.step s input = ok (o, s')) : DnsStepRun s input o s' := by
  unfold Dns.step at h
  cases input with
  | Lookup request => exact .lookup h
  | PartialRead key =>
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .partialRead key
  | Established c =>
    obtain ⟨s1, opened, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .established opened
  | Closed key =>
    obtain ⟨s1, lose, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .closed lose
  | ConnectFailed l r =>
    obtain ⟨s1, settle, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .connectFailed settle
  | AbortConnection key =>
    obtain ⟨s1, abort, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .abortConnection abort
  | ServerIdlePolicy ms =>
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .serverIdlePolicy ms
  | Entropy id port =>
    obtain ⟨s1, draw, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .entropy draw
  | Drain =>
    obtain ⟨⟨item, q⟩, pop, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases item with
    | none =>
      obtain ⟨rfl, rfl⟩ := dns_step_pair h
      exact .drainEmpty pop
    | some item =>
      obtain ⟨out, emit, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := dns_step_pair h
      exact .drained pop emit
  | Tick elapsed =>
    obtain ⟨left, limit, h⟩ := bind_ok_inv h
    by_cases fits : elapsed < left
    · simp only [fits, ↓reduceIte] at h
      obtain ⟨s1, advance, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := dns_step_pair h
      exact .tick limit fits advance
    · simp only [fits, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := dns_step_pair h
      exact .tickLate limit fits
  | ReduceUdp handle size =>
    obtain ⟨s1, reduce, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .reduceUdp reduce
  | Cancel handle =>
    obtain ⟨s1, drop, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := dns_step_pair h
    exact .cancel drop

/-- The effect lemma of `Dns::step`. -/
theorem dns_step_effect (s : Dns L S A C Q P X) (input : Input S) (o : Option Output)
    (s' : Dns L S A C Q P X) :
    Dns.step s input = ok (o, s') ↔ DnsStepRun s input o s' :=
  ⟨dns_step_run_of, dns_step_of_run⟩

end DnsEffect.Lib
