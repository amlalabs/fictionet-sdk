import Millis
import Http1Engine.Effect.Http1.TimeoutFirst
import Http1Engine.Effect.Http1.New

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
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

/-- The initial client state before any input or output. -/
structure Opened (cfg : Config) (time : Time) (s : Engine) : Prop where
  config : s.config = cfg
  client : s.server = false
  live : s.connection.live = true
  peer : s.connection.peer_ended = false
  read : s.read = .Head
  write : s.write = .Ready
  now : s.now = time.micros
  last : s.last_activity = time.micros
  below : s.below = .Open
  segment : s.segment = none
  user : s.user.len = 0#usize
  wire : s.wire.len = 0#usize
  pending : s.rules.pending = 0#usize

theorem open_client {cfg : Config} (time : Time) (knowledge : K) (clock : C)
    {d e}
    (fits : Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC cfg false = ok true)
    (decode : fictionet_proto_http1.http1.decoder.Decoder.client HEAD LINES cfg.decoder = ok (some d))
    (encode : fictionet_proto_http1.http1.encoder.Encoder.new LINES kK knowledge cfg.decoder.limits = ok e) :
    ∃ s : Engine, (driver).new time cfg false knowledge clock = ok (some s) ∧ Opened cfg time s := by
  obtain ⟨_, table, _⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
  obtain ⟨_, wire, wireHeld⟩ := QueueProofs.new_spec (Wire B) WIRE
  obtain ⟨_, user, userHeld⟩ := QueueProofs.new_spec (Event B) USER
  simp only [native, Http1.new, fits, Machines.as_micros_eq, bind_ok, Bool.false_eq_true, ↓reduceIte,
    decode, encode, table, wire, user, connection.Rules.new]
  refine ⟨_, rfl, ?_⟩
  constructor <;> first | rfl | exact UScalar.eq_of_val_eq userHeld.1 | exact UScalar.eq_of_val_eq wireHeld.1

/-- Starting a nonempty fixed length body installs exactly the requested alarm. -/
theorem start_length (s : Engine) (number length : U64) (wait : Bool) :
    ∃ w, rules.Http1.start_request_body aR aM cB hH kK cC s number (.Length length) wait true = ok { s with write := .Body w } ∧
      w.waiting = if wait then U64.checked_add s.now s.config.continue_wait else none := by
  cases wait <;> simp [rules.Http1.start_request_body, rules.later]

end Http1Timeout
