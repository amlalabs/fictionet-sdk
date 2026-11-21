import TcpEngineSpec.Capacity

/-!
# `enqueue` of effects that are not segments

Stage 1 of the finalizer (Fable audit D4): an event whose effects carry no
segment. `enqueue` appends each such effect to one queue, in order: the
negative advice, a path discovery and a path acknowledgment go to IP for the
connection's pair, every other effect to the application (RFC 9293 section
3.9). `enqueue_plain` states both queues; it reads nothing of the TCB.
-/

namespace TcpSpec

/-- No segment among the effects. -/
def Plain (effects : List Effect) : Prop := ∀ e ∈ effects, ∀ p, e ≠ .segment p

/-- What `enqueue` gives IP for an effect that is not a segment. -/
def plainIp (pair : SocketPair) : Effect → List IpOutput
  | .negativeAdvice => [.negativeAdvice pair]
  | .pathDiscovery => [.discoverPath pair]
  | .pathAck ack => [.pathAck pair ack]
  | _ => []

/-- What `enqueue` gives the application for an effect that is not a segment. -/
def plainUser : Effect → List Effect
  | .segment _ | .negativeAdvice | .pathDiscovery | .pathAck _ => []
  | e => [e]

theorem foldl_appends {α β γ : Type} (m : β → List γ) (w : α → List γ) (P : α → Prop)
    (f : β → α → β) (step : ∀ b a, P a → m (f b a) = m b ++ w a) :
    ∀ (l : List α) (init : β), (∀ a ∈ l, P a) → m (l.foldl f init) = m init ++ l.flatMap w
  | [], _, _ => by simp
  | a :: rest, init, h => by
    rw [List.foldl_cons, foldl_appends m w P f step rest (f init a)
      (fun x hx => h x (List.mem_cons_of_mem a hx)), step init a (h a List.mem_cons_self)]
    simp

/-- `enqueue` of effects with no segment appends each to its queue. -/
theorem enqueue_plain (before : Engine) (result : Tcb × List Effect) (plain : Plain result.2) :
    (enqueue before result).ipQueue = before.ipQueue ++ result.2.flatMap (plainIp before.pair) ∧
      (enqueue before result).userQueue = before.userQueue ++ result.2.flatMap plainUser := by
  unfold enqueue
  dsimp only
  repeat' split
  all_goals
    exact ⟨foldl_appends (fun out : Engine => out.ipQueue) (plainIp before.pair)
        (fun e => ∀ p, e ≠ .segment p) _
        (fun b a h => by
          cases a with
          | segment p => exact absurd rfl (h p)
          | _ => simp [enqueueEffect, plainIp]) _ _ plain,
      foldl_appends (fun out : Engine => out.userQueue) plainUser
        (fun e => ∀ p, e ≠ .segment p) _
        (fun b a h => by
          cases a with
          | segment p => exact absurd rfl (h p)
          | _ => simp [enqueueEffect, plainUser]) _ _ plain⟩

#print axioms enqueue_plain

end TcpSpec
