import Http1Engine.Effect.Timeout.StreamSpace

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

private theorem read_space
    (run : rules.Http1.readable aR aM cB hH kK cC s = ok true) : ReadSpace s := by
  refine ⟨readable_room aR aM cB hH kK cC _ run, ?_⟩
  have ready : rules.Http1.read_room aR aM cB hH kK cC s = ok true := by
    cases (readable_iff ..).mp run <;> grind only
  cases (read_room_iff ..).mp ready with
  | parked _ eq => contradiction
  | checked _ _ _ room =>
    have wires := ((room_count ..).mp room).2
    simpa [rules.READ_WRITES] using wires

theorem release_safe {whole b} (safe : Safe s)
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b,next)) : Safe next := by
  cases http1_release_segment_effect aR aM cB hH kK cC _ _ _ _ run <;> subst next <;> exact safe

private theorem dispatch_safe {held at_ d event started} (room : ReadSpace s)
    (run : StepDispatchOutcome aR aM cB hH kK cC s next held at_ d event started) : Safe next := by
  cases run with
  | noneStay _ _ eq => subst next; exact room.safe
  | noneGaveUp _ _ call => exact (gave_up_space aR aM cB hH kK cC call).safe room
  | someEvent _ _ call =>
    have h := decoded_space aR aM cB hH kK cC (by exact room) call
    exact h

private theorem message_safe {b} (room : ReadSpace s)
    (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (b,next)) : Safe next := by
  cases (read_message_iff ..).mp run
  case eos => rename_i call; exact stream_safe aR aM cB hH kK cC room call
  case release => rename_i call; exact release_safe aR aM cB hH kK cC room.safe call
  case extra =>
    rename_i call eq
    rw [(Prod.mk.inj eq).2]
    have stop := closed aR aM cB hH kK cC (extra_effect aR aM cB hH kK cC _ _ call)
    simp [Safe, stop.1]
  all_goals
    rename_i turn eq
    rw [(Prod.mk.inj eq).2]
    have h := dispatch_safe aR aM cB hH kK cC (by exact room) turn.disp
    exact h

theorem receive_safe {b} (safe : Safe s)
    (run : rules.Http1.receive aR aM cB hH kK cC s = ok (b,next)) : Safe next := by
  cases (receive_iff ..).mp run
  case notReadable => rename_i eq; rw [(Prod.mk.inj eq).2]; exact safe
  case readHead ready _ call | readBody ready _ _ _ call =>
    exact message_safe aR aM cB hH kK cC (read_space aR aM cB hH kK cC ready) call
  case receiveData ready _ _ _ _ call =>
    exact (data_space aR aM cB hH kK cC call).safe (read_space aR aM cB hH kK cC ready)
  case pausedEos ready _ call | discardEos ready _ _ call =>
    exact stream_safe aR aM cB hH kK cC (read_space aR aM cB hH kK cC ready) call
  case discardUnread =>
    rename_i discard eq
    rw [(Prod.mk.inj eq).2]
    cases (discard_iff ..).mp discard <;> grind only [active_eq, ok.injEq, Safe, Reserve]
  all_goals rename_i call; exact release_safe aR aM cB hH kK cC safe call

end Http1Timeout
