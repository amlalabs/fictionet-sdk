import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Selected
import Http1Engine.Effect.Returns.Arrival
import Http1Engine.Effect.Returns.RoomBelow

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {cfg : Config} {opened : fictionet_core.Time}
variable {turns : List (Http1 B H K C HEAD LINES PENDING USER WIRE × Http1Timeout.Call B H)}


open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)

variable (t : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B)

theorem take_below_refused (full : rules.Http1.room_below aR aM cB hH kK cC s = ok false) :
    Http1.take_below aR aM cB hH kK cC s t ev = ok (.Err ev, s) := by
  rw [Http1.take_below, full, bind_ok]
  rfl

theorem take_below_iff_settle {timed start : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (room : rules.Http1.room_below aR aM cB hH kK cC s = ok true)
    (tick : rules.Http1.time aR aM cB hH kK cC s t = ok timed)
    (input : rules.Http1.receive_stream aR aM cB hH kK cC timed ev = ok start) :
    Returns (Http1.take_below aR aM cB hH kK cC s t ev) ↔
      Returns (Http1.settle_loop aR aM cB hH kK cC start false) := by
  simp only [Http1.take_below, room, tick, input, bind_ok, ↓reduceIte, Http1EngineLengthBody.settle_eq]
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨_, ran, _⟩ := bind_eq_ok.mp run
    exact ⟨_, ran⟩
  · rintro ⟨⟨_, _⟩, ran⟩
    rw [ran, bind_ok, uncurry_apply_pair]
    exact ⟨_, rfl⟩

theorem take_below_returns_unless_working (ops : Supplied aR aM cB hH kK cC)
    (run : Http1Timeout.Run driver cfg opened turns s)
    (off : ∀ timed start, rules.Http1.time aR aM cB hH kK cC s t = ok timed →
      rules.Http1.receive_stream aR aM cB hH kK cC timed ev = ok start →
      ¬ Working aR aM cB hH kK cC start) :
    Returns (Http1.take_below aR aM cB hH kK cC s t ev) := by
  obtain ⟨yes, room⟩ := room_below_returns aR aM cB hH kK cC s
  cases yes
  case false => exact ⟨_, take_below_refused aR aM cB hH kK cC s t ev room⟩
  have tick := http1_time_eq aR aM cB hH kK cC s t
  generalize (if t > s.now then { s with now := t } else s) = timed at tick
  obtain ⟨_, input⟩ := arrival_returns aR aM cB hH kK cC timed ops ev
  exact (take_below_iff_settle aR aM cB hH kK cC s t ev room tick input).mpr
    (settle_unless_working aR aM cB hH kK cC (.take run room tick input) (off _ _ tick input))

theorem take_below_failure_returns (ops : Supplied aR aM cB hH kK cC)
    (run : Http1Timeout.Run driver cfg opened turns s)
    (failure : ∃ cause, ev = .Failed cause ∨ ev = .WriteFailed cause ∨ ev = .ReadFailed cause) :
    Returns (Http1.take_below aR aM cB hH kK cC s t ev) := by
  apply take_below_returns_unless_working aR aM cB hH kK cC s t ev ops run
  intro timed start _ input work
  apply work.below
  obtain ⟨_, rfl | rfl | rfl⟩ := failure <;>
    rw [rules.Http1.receive_stream, ok.injEq] at input <;> subst start <;> rfl

theorem take_below_of_obligations
    (proof : LoopObligations aR aM cB hH kK cC HEAD LINES PENDING USER WIRE)
    (ops : Supplied aR aM cB hH kK cC) (run : Http1Timeout.Run driver cfg opened turns s)
    (t : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B) :
    Returns (Http1.take_below aR aM cB hH kK cC s t ev) := by
  obtain ⟨yes, room⟩ := room_below_returns aR aM cB hH kK cC s
  cases yes
  case false => exact ⟨_, take_below_refused aR aM cB hH kK cC s t ev room⟩
  have tick := http1_time_eq aR aM cB hH kK cC s t
  generalize (if t > s.now then { s with now := t } else s) = timed at tick
  obtain ⟨_, input⟩ := arrival_returns aR aM cB hH kK cC timed ops ev
  exact (take_below_iff_settle aR aM cB hH kK cC s t ev room tick input).mpr
    (settle_of_obligations aR aM cB hH kK cC proof ops (.take run room tick input))

theorem take_below_returns
    (ops : Supplied aR aM cB hH kK cC) (run : Http1Timeout.Run driver cfg opened turns s)
    (t : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B) :
    Returns (Http1.take_below aR aM cB hH kK cC s t ev) :=
  take_below_of_obligations aR aM cB hH kK cC s (selected_returns aR aM cB hH kK cC _ _ _ _ _) ops run t ev

end Http1EngineReturns
