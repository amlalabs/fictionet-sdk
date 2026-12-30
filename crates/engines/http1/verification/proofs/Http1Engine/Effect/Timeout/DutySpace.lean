import Http1Engine.Effect.Timeout.ResponseCost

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

private theorem error_closed {n kind bytes}
    (empty : rules.empty_body kind = ok true)
    (run : rules.Http1.start_response aR aM cB hH kK cC s n true kind true bytes = ok next) :
    next.connection.live = true → next.write = .Ended := by
  cases (start_response_iff ..).mp run <;> grind only [→ half_cost, → finish_live, ok.injEq]

private theorem error_cost {row}
    (run : rules.Http1.send_error aR aM cB hH kK cC s row = ok next) :
    next.connection.live = true → next = s ∨ (next.write = .Ended ∧ Cost s next 0 3) := by
  cases (send_error_iff ..).mp run
  case commit =>
    rename_i sentPre _ _ resumed drop start
    intro live
    have ended := error_closed aR aM cB hH kK cC (by cases row.asked <;> rfl) start live
    refine .inr ⟨ended, ?_⟩
    split at sentPre <;> grind only [Cost, → resume_cost, → drop_frame, cases Fixed,
      → send_cost, → opening_cost, ok.injEq]
  all_goals grind only [→ closed]

private theorem after_duty (space : Space s 4) (cost : Cost s next 0 3)
    (ended : next.write = .Ended) : Safe next := by
  intro live
  have h := cost live
  unfold Space at space
  cases mode : next.read <;> simp only [Margin, mode, ended] <;> constructor <;> omega

theorem error_safe {row} (space : Space s 4) (safe : Safe s)
    (run : rules.Http1.send_error aR aM cB hH kK cC s row = ok next) : Safe next := by
  intro live
  rcases error_cost aR aM cB hH kK cC run live with same | ⟨ended, cost⟩
  · subst next; exact safe live
  · exact after_duty space cost ended live

theorem continue_safe {row} (space : Space s 4) (safe : Safe s)
    (run : rules.Http1.continue_now aR aM cB hH kK cC s row = ok next) : Safe next := by
  intro live
  have h := continue_cost aR aM cB hH kK cC run live
  obtain ⟨_, _, frame, user⟩ := continue_now_effect aR aM cB hH kK cC _ _ _ run
  have prior := (safe h.1).1
  have wires := space.2
  refine ⟨?_, ?_⟩
  · rw [frame.read, frame.write, user]; exact prior
  · cases next.write <;> dsimp only <;> omega

theorem finished_safe (space : Space s 4)
    (run : rules.Http1.finish_server aR aM cB hH kK cC s = ok next) : Safe next := by
  obtain ⟨_, half, finish⟩ := (finish_server_iff ..).mp run
  intro live
  have eq := finish_live aR aM cB hH kK cC finish live
  have post := half_cost aR aM cB hH kK cC half
  exact after_duty space (by grind only [Cost]) (eq ▸ post.1) live

end Http1Timeout
