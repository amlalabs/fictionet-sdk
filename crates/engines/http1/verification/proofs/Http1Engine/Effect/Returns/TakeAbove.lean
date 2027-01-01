import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutHistory
import Http1Engine.Effect.Http1.RetryCommandReturn
import Http1Engine.Effect.Returns.Content
import Http1Engine.Effect.Returns.Finish
import Http1Engine.Effect.Returns.Preflight
import Http1Engine.Effect.Returns.HeadDispatch
import Http1Engine.Effect.Returns.Process

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns

private theorem dispatch (ops : Supplied aR aM cB hH kK cC)
    (held : RetryQueues s) (safe : WriterSafe s)
    (space : s.wire_octets.val + s.config.piece.val ≤ Usize.max) (cmd : Command B H) :
    ∃ after done, CommandStepRun aR aM cB hH kK cC s after cmd done := by
  cases cmd with
  | Request h ctx method target version room kind wait =>
    exact request_dispatch aR aM cB hH kK cC s ops held safe h ctx method target version room kind wait
  | Response h ctx version status reason room kind drain =>
    exact response_dispatch aR aM cB hH kK cC s ops held h ctx version status reason room kind drain
  | Content bytes =>
    obtain ⟨⟨_, _⟩, sent⟩ := send_data_returns aR aM cB hH kK cC s held safe space bytes
    exact ⟨_, _, .content bytes rfl sent⟩
  | Finish => exact finish_dispatch aR aM cB hH kK cC s held safe
  | FinishWith trailers room =>
    have calls := RetryCalls.of_callbacks hH kK ops.head ops.knowledge
    obtain ⟨⟨_, _⟩, endRun⟩ := send_end_with_returns aR aM cB hH kK cC trailers room
      ops.read (ops.write room) calls.heads calls.trailers held safe
    exact ⟨_, _, .finishWith trailers room rfl endRun⟩
  | Process n =>
    obtain ⟨⟨_, _⟩, ran⟩ := process_returns aR aM cB hH kK cC s safe.1 n
    exact ⟨_, _, .process n rfl ran⟩
  | Processed n =>
    obtain ⟨⟨_, _⟩, ran⟩ := processed_returns aR aM cB hH kK cC s safe.1 n
    exact ⟨_, _, .processed n rfl ran⟩
  | Close =>
    obtain ⟨⟨_, _⟩, ran⟩ := application_close_returns aR aM cB hH kK cC s held
    exact ⟨_, _, .close rfl ran⟩

local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {cfg : Config} {opened : fictionet_core.Time}
variable {turns : List (Http1 B H K C HEAD LINES PENDING USER WIRE × Http1Timeout.Call B H)}


theorem take_above_returns (ops : Supplied aR aM cB hH kK cC)
    (run : Http1Timeout.Run driver cfg opened turns s) (t : fictionet_core.Time) (cmd : Command B H) :
    Returns (Http1.take_above aR aM cB hH kK cC s t cmd) := by
  obtain ⟨available, room⟩ := room_above_returns aR aM cB hH kK cC s
  rw [Http1.take_above, room, bind_ok]
  cases available
  case false => exact ⟨_, rfl⟩
  have calls := RetryCalls.of_callbacks hH kK ops.head ops.knowledge
  obtain ⟨need, counted⟩ := short_room_returns aR aM cB hH kK cC s calls.heads ops.read cmd
  simp only [↓reduceIte, counted, bind_ok]
  cases need
  case some => exact ⟨_, rfl⟩
  have covered := Http1Timeout.history_of_run aR aM cB hH kK cC run
  have time := http1_time_eq aR aM cB hH kK cC s t
  generalize (if t.micros > s.now then { s with now := t.micros } else s) = timed at time
  have held := time_retryQueues aR aM cB hH kK cC covered.safe.1 time
  have safe := WriterSafe.time aR aM cB hH kK cC time covered.safe.2
  have command : Returns (rules.Http1.command aR aM cB hH kK cC timed cmd) := by
    apply command_returns_of_dispatch aR aM cB hH kK cC held
    intro live
    apply dispatch aR aM cB hH kK cC timed ops held safe _ cmd
    rw [http1_time_eq, ok.injEq] at time
    subst timed
    split at live <;> simp only [*, ↓reduceIte] <;> exact piece_fits aR aM cB hH kK cC s live room
  obtain ⟨_, called⟩ := command
  simp only [time, called, bind_ok]
  exact ⟨_, rfl⟩

end Http1EngineReturns
