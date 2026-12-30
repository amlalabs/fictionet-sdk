import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutHistory
import Http1Engine.Effect.Http1.Unpark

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

private theorem unpark_returns : Returns (rules.Http1.unpark aR aM cB hH kK cC s) := by
  simp only [Returns, Http1EngineRuns.unpark_iff]
  by_cases empty : s.parked = 0#usize
  · exact ⟨s, .zero empty rfl⟩
  obtain ⟨_, sub, _⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := s.parked) (y := 1#usize) (by scalar_tac))
  exact ⟨_, .dec empty _ sub rfl⟩

theorem give_above_returns (run : Http1Timeout.Run driver cfg opened turns s) :
    Returns (Http1.give_above aR aM cB hH kK cC s) := by
  have covered := Http1Timeout.history_of_run aR aM cB hH kK cC run
  obtain ⟨events, held⟩ := covered.safe.1.1
  obtain ⟨q, popped, _⟩ := QueueProofs.pop_spec _ _ held
  obtain ⟨_, unpark⟩ := unpark_returns aR aM cB hH kK cC { s with user := q }
  simp only [Http1.give_above, popped, bind_ok, uncurry_apply_pair]
  cases events.head? with
  | none => exact ⟨_, rfl⟩
  | some event =>
    cases event
    case' EndMessage => simp only; split
    all_goals
      try simp only [unpark, OctetsProofs.len_spec, lift, bind_ok]
      exact ⟨_, rfl⟩

end Http1EngineReturns
