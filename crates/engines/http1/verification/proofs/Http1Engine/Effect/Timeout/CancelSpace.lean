import Http1Engine.Effect.Timeout.Reserve

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

open fictionet_core.queue

theorem pop_cost {T : Type} {N : Usize} {q q' : Queue T N} {item}
    (pop : Queue.pop q = ok (item, q')) :
    q'.len.val ≤ q.len.val ∧ (item ≠ none → q'.len.val < q.len.val) := by
  unfold Queue.pop at pop
  split at pop
  · cases Result.ok_injective pop; simp
  split at pop
  · cases Result.ok_injective pop; simp
  obtain ⟨⟨_, _⟩, _, pop⟩ := bind_eq_ok.mp pop
  obtain ⟨_, _, pop⟩ := bind_eq_ok.mp pop
  obtain ⟨_, _, pop⟩ := bind_eq_ok.mp pop
  obtain ⟨_, sub, pop⟩ := bind_eq_ok.mp pop
  cases Result.ok_injective pop
  have := Http1EngineLengthBody.usub_ok sub
  dsimp only
  scalar_tac

open Http1EngineLengthBody (Ok)

private theorem cancel_loop_cost :
    ∀ (s : Engine) (left : Usize), Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left)
      (fun next => next.wire.len.val ≤ s.wire.len.val) := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) (fun next => next.wire.len.val ≤ s.wire.len.val))
  · exact Ok.admissible2 (fun (s : Engine) _ (next : Engine) => next.wire.len.val ≤ s.wire.len.val)
  · intro f ih s left next run
    dsimp only at run
    split at run
    · refine (bind_eq_ok.mp run).elim fun pair step => ?_
      obtain ⟨item, q⟩ := pair
      obtain ⟨pop, following⟩ := step
      obtain ⟨mid, moved, following⟩ := bind_eq_ok.mp following
      obtain ⟨remaining, _, later⟩ := bind_eq_ok.mp following
      refine le_trans (ih mid remaining next later) ?_
      have size := pop_cost pop
      rcases item with _ | (_ | _ | _) <;> grind only [ok.injEq, → send_cost]
    · cases Result.ok_injective run; exact le_rfl

theorem cancel_cost (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) :
    next.wire.len.val ≤ s.wire.len.val := by
  cases (cancel_requests_iff ..).mp run with
  | popped mid loop _ _ _ pop eq =>
    subst next
    have bound := cancel_loop_cost aR aM cB hH kK cC _ _ mid loop
    exact le_trans (pop_cost pop).1 bound
  | kept mid loop _ eq =>
    subst next
    have bound := cancel_loop_cost aR aM cB hH kK cC _ _ mid loop
    exact bound

end Http1Timeout
