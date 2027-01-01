import Http1Engine.Effect.Http1.TimeoutStop
import Http1Engine.Effect.Http1.TimeoutDeadline
import Http1Engine.Effect.Http1.Tick

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

structure TickEffect (s next : Engine) (w : Sending) : Prop where
  released : Released s w.number next
  sent : Http1EngineLengthBody.Pushed s.user next.user [.BodyMayProceed w.number]
  wire : next.wire = s.wire
  front : next.front = s.front
  client : next.server = s.server
  read : next.read = s.read
  segment : next.segment = s.segment
  pending : next.rules.pending = s.rules.pending
  body : next.write = .Body { w with waiting := none }
  live : next.connection = s.connection
  below : next.below = s.below
  config : next.config = s.config
  now : next.now = s.now
  last : next.last_activity = s.last_activity
  queues : RetryQueues next

theorem tick_action {w : Sending} (live : s.connection.live = true)
    (below : s.below ≠ .Failed) (held : RetryQueues s) (room : Space s 4)
    (body : s.write = .Body w) (tick : writeTickDue s.now s.write = true) :
    ∃ after, rules.Http1.advance aR aM cB hH kK cC s = ok (true, after) ∧
      TickEffect s after w := by
  have own := (own_work_iff aR aM cB hH kK cC s (some .Tick)).mpr
    (.tick ((regular_room aR aM cB hH kK cC).mpr room) tick rfl)
  let mid := { s with write := .Body { w with waiting := none } }
  have valid : RetryQueues mid := held
  obtain ⟨after, emitted⟩ := emit_returns aR aM cB hH kK cC valid (.BodyMayProceed w.number) rfl rfl
  have ran := (tick_iff aR aM cB hH kK cC s after).mpr (.body w body emitted)
  have drive := (drive_iff aR aM cB hH kK cC s after true).mpr (.tick rfl own ran)
  refine ⟨after, (advance_iff aR aM cB hH kK cC s after true).mpr (.drove live below drive rfl), ?_⟩
  have queues := emit_retryQueues aR aM cB hH kK cC valid emitted
  have space : mid.user.len.val < USER.val := by
    have enough := room.1
    change s.user.len.val < USER.val
    omega
  have sent := ((emit_core aR aM cB hH kK cC _ _ _ emitted).2.resolve_right
    (fun h => (Nat.not_le_of_gt space) h.1)).2
  cases (emit_iff aR aM cB hH kK cC _ _ _).mp emitted with
  | parked _ _ _ push _ _ _ _ _ eq | unparked _ _ _ push _ _ _ eq | overrun _ _ _ _ push eq =>
    subst after
    have cleared : ∃ old, s.write = .Body old ∧ old.number = w.number ∧
        Write.Body { w with waiting := none } = .Body { old with waiting := none } :=
      ⟨w, body, rfl, rfl⟩
    exact { released := ⟨cleared, appended valid.1 space push⟩
            sent, wire := rfl, body := rfl, live := rfl, below := rfl, config := rfl, now := rfl, last := rfl
            front := rfl, client := rfl, read := rfl, segment := rfl, pending := rfl
            queues := queues }

theorem continue_action {w : Sending} {due : U64} {now : Time} (live : s.connection.live = true)
    (below : s.below ≠ .Failed) (held : RetryQueues s) (room : Space s 4)
    (body : s.write = .Body w) (wait : w.waiting = some due) (late : due ≤ now.micros) :
    First driver s now (Released s w.number) := by
  have tick : writeTickDue (max s.now now.micros) s.write = true := by
    simp [body, writeTickDue, wait, le_trans late (le_max_right s.now now.micros)]
  obtain ⟨after, ran, post⟩ := tick_action aR aM cB hH kK cC
    (s := { s with now := max s.now now.micros }) live below held room body tick
  exact first_rule aR aM cB hH kK cC ran post.released

end Http1Timeout
