import RfcRefines
import Router.Witnesses.Spec

/-! # `rfc/router` read as core's `Rfc`

`FictionetSpec.Router.form` reads the router rules of `rfc/router` as they
are: a relation per event over the router's state (`Rfc.ofSteps`), from the
state with nothing waiting and nothing originated (`State.initial`).

* An arrival: a packet arrives on port `p` at time `t`, with what the router
  did with it (`Decision`: its fate, the packets it put on each port's
  storage, the packets it took out of storage, what it originated). It is
  allowed when `Arrives` allows it. It takes `(p, octets)` from below and
  gives nothing: what it puts on storage leaves when a neighbor takes it.
  The arrival carries the one fact the router is told with it, whether its
  packet memory has room for a packet it originates; the link classification
  is unicast, because the links carry IP packets whole, point to point, with
  no link-layer address (RFC 1812 5.3.4: "The rules in this section that
  refer to Link Layer broadcasts apply only to Link Layer protocols that
  allow broadcasts to be distinguished").
* A handover: the neighbor on port `p` takes a waiting packet (`Hands`); it
  gives `(p, octets)` down.

Above and up: nothing. The state holds the packets waiting on each port's
storage (for the congestion rule), the times of the ICMP errors originated
(for the rate limit) and the datagrams originated (for the Identification
rules). Arrivals are timed at their step; the RFCs set no deadline on
anything, so every log is finished. -/

open Machines

namespace FictionetSpec.Router

open FictionetSpec.Ip

/-- What happens at the router's sides. -/
inductive Ev where
  /-- A packet arrives on `port` at `time`, with the memory fact and what
  the router did. -/
  | arrival (port time : Nat) (octets : Bytes) (memoryRoom : Bool) (dec : Decision)
  /-- The neighbor on `port` takes `octets` from its storage. -/
  | handover (port : Nat) (octets : Bytes)

/-- The arrival an event stands for: unicast, since the links have no
link-layer addressing. -/
def Ev.toArrival (port time : Nat) (octets : Bytes) (memoryRoom : Bool) : Arrival :=
  ⟨port, time, octets, .unicast, memoryRoom⟩

/-- One event, over the router's state, by the rules of `rfc/router`. -/
def Step (cfg : Config) (st : State) : Ev → State → Prop
  | .arrival p t w room dec, st' => Arrives cfg st (Ev.toArrival p t w room) dec st'
  | .handover p w, st' => Hands cfg st p w st'

/-- The router rules of `rfc/router` as core reads an RFC spec. -/
def form (cfg : Config) : Rfc Ev (Nat × Bytes) Empty Empty (Nat × Bytes) :=
  Rfc.ofSteps (fun st => st = State.initial cfg) (Step cfg) (fun _ => True)
    (fun
      | .arrival p _ w _ _ => [(p, w)]
      | .handover .. => [])
    (fun _ => [])
    (fun _ => [])
    (fun
      | .handover p w => [(p, w)]
      | .arrival .. => [])
    (fun
      | .arrival _ t _ _ _ => some t
      | .handover .. => none)

/-- A run of no events stays at its start. -/
theorem runs_nil {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {q : Q}
    (h : Rfc.Runs init step [] q) : init q := by
  generalize hl : ([] : List E) = l at h
  cases h with
  | nil hi => exact hi
  | snoc _ _ => simp at hl

/-- A run of one event is one step from a start. -/
theorem runs_single {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {e : E} {q : Q}
    (h : Rfc.Runs init step [e] q) : ∃ q₀, init q₀ ∧ step q₀ e q := by
  generalize hl : [e] = l at h
  cases h with
  | nil _ => cases hl
  | snoc h₀ hs =>
    rename_i log q₀ e'
    cases log with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at hl
      subst hl
      exact ⟨q₀, runs_nil h₀, hs⟩
    | cons x xs => simp at hl

/-- The empty log is allowed. -/
theorem form_nil (cfg : Config) : (form cfg).Allowed [] := ⟨_, .nil rfl⟩

open Satisfiable in
/-- The reading is satisfiable: on the router of `RouterSatisfiable`, a
datagram from 192.0.2.1 to 198.51.100.2 arrives on port 0, is forwarded on
port 1 with TTL 63, and the neighbor on port 1 takes it. -/
theorem form_satisfiable :
    (form cfg).Allowed [.arrival 0 0 (udp 64) true dec1, .handover 1 (udp 63)] := by
  refine ⟨st2, ?_⟩
  have h₀ : Rfc.Runs (fun st => st = State.initial cfg) (Step cfg) [] st0 := .nil rfl
  have h₁ := Rfc.Runs.snoc h₀ (e := Ev.arrival 0 0 (udp 64) true dec1) (q' := st1) forward_allowed
  exact Rfc.Runs.snoc h₁ (e := Ev.handover 1 (udp 63)) (q' := st2) handover_allowed

open Satisfiable in
/-- What that log hands down is the forwarded datagram on port 1. -/
theorem form_satisfiable_down :
    (form cfg).madeDown [.arrival 0 0 (udp 64) true dec1, .handover 1 (udp 63)] = [(1, udp 63)] :=
  rfl

open Satisfiable DoNothing in
/-- A router that takes a datagram whose TTL expires and does nothing with
it, sending no Time Exceeded while the restrictions, the rate limit and its
storage allow one, is not allowed (RFC 1812 5.3.1, 5.2.7.3). -/
theorem form_silent_ttl_refused :
    ¬ (form cfg).Allowed [.arrival 0 10 (udp 1) true ⟨.discard .ttl, [], .nothing, [], [], none, 0⟩] := by
  rintro ⟨q, hr⟩
  obtain ⟨q₀, rfl, hs⟩ := runs_single hr
  exact silent_ttl_refused q hs

open Satisfiable DoNothing in
/-- A router that takes a datagram it can forward and does not forward it
(discards it, or puts nothing on storage) is not allowed (RFC 1812 5.2.1.2,
5.2.4.3). -/
theorem form_drop_refused (dec : Decision) (h : dec.fate ≠ .forward ∨ dec.forwarded = []) :
    ¬ (form cfg).Allowed [.arrival 0 0 (udp 64) true dec] := by
  rintro ⟨q, hr⟩
  obtain ⟨q₀, rfl, hs⟩ := runs_single hr
  obtain ⟨hf, hw⟩ := forwardable_must_forward dec q hs
  rcases h with h | h
  · exact h hf
  · exact hw h

end FictionetSpec.Router
