import Http1Engine.Effect.Core.Octets
import Http1Engine.Effect.Core.Queue
import Http1Engine.Effect.Http1.Send
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (olen)
open fictionet_core.queue (Queue)

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- Only the application's content counts against the wire byte limit. -/
def charge : Wire B → Nat
  | .Octets bytes true => olen bytes
  | _ => 0

def frontCharge : Option (Wire B) → Nat
  | none => 0
  | some w => charge w

def queuedCharge (ws : List (Wire B)) : Nat := (ws.map charge).sum

theorem queuedCharge_append (xs ys : List (Wire B)) :
    queuedCharge (xs ++ ys) = queuedCharge xs + queuedCharge ys := by
  simp [queuedCharge]

/-- An overrun can drop a write. The counter still covers all retained bytes. -/
def WireBound (front : Option (Wire B)) (q : Queue (Wire B) WIRE) (budget : Usize) : Prop :=
  ∃ ws, QueueProofs.Holds q ws ∧ frontCharge front + queuedCharge ws ≤ budget.val

variable {front : Option (Wire B)} {q q' : Queue (Wire B) WIRE} {budget : Usize}

theorem WireBound.holds (h : WireBound front q budget) : ∃ ws, QueueProofs.Holds q ws :=
  let ⟨ws, held, _⟩ := h
  ⟨ws, held⟩

theorem WireBound.clear (h : WireBound front q budget) : WireBound none q budget := by
  obtain ⟨ws, held, bound⟩ := h
  exact ⟨ws, held, by simp [frontCharge]; omega⟩

theorem pop_charge {ws : List (Wire B)} (held : QueueProofs.Holds q ws)
    (popped : Queue.pop q = ok (front, q')) :
    QueueProofs.Holds q' ws.tail ∧ frontCharge front + queuedCharge ws.tail = queuedCharge ws := by
  obtain ⟨_, pop, after⟩ := QueueProofs.pop_spec q ws held
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (popped.symm.trans pop))
  refine ⟨after, ?_⟩
  cases ws <;> simp [frontCharge, queuedCharge]

theorem push_cases {T : Type} {q q' : Queue T WIRE} {ws : List T} {w : T}
    {answer : core.result.Result Unit T}
    (held : QueueProofs.Holds q ws) (pushed : Queue.push q w = ok (answer, q')) :
    QueueProofs.Holds q' (ws ++ [w]) ∨ q' = q := by
  obtain ⟨_, _, push, outcome⟩ := QueueProofs.push_spec q ws held w
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (pushed.symm.trans push))
  exact outcome.imp (fun h => h.2.2) (fun h => h.2.2)

theorem WireBound.pop {item} (h : WireBound front q budget)
    (popped : Queue.pop q = ok (item, q')) : WireBound front q' budget := by
  obtain ⟨ws, held, bound⟩ := h
  obtain ⟨after, amount⟩ := pop_charge held popped
  exact ⟨_, after, by omega⟩

end Http1EnginePorts
