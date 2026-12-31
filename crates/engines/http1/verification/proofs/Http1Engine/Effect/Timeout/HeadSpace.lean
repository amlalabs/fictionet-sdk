import Http1Engine.Effect.Timeout.FinalSpace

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

private theorem proceed_cost {status n}
    (run : clientInterimProceed aR aM cB hH kK cC s status n = ok next) :
    Cost s next 1 0 := by
  unfold clientInterimProceed at run
  split at run
  · cases body : s.write <;> rw [body] at run
    case Body w =>
      dsimp only at run
      split at run <;> grind only [Cost, → emit_cost, ok.injEq]
    all_goals cases Result.ok_injective run; simp [Cost]
  · cases Result.ok_injective run; simp [Cost]

private theorem interim_space {status modern close faulty after}
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after =
      ok next) : Cost s next 2 0 := by
  cases (client_interim_iff ..).mp run <;>
    grind only [Cost, → closed, → proceed_cost, active_eq, ok.injEq, → emit_cost]

theorem response_space (room : ReadSpace s)
    (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) : Safe next := by
  cases (response_head_iff ..).mp run
  case final => rename_i call; exact final_space aR aM cB hH kK cC room call
  case invalidUpgrade =>
    rename_i call
    obtain ⟨r⟩ := (client_invalid_upgrade_iff ..).mp call
    simp [Safe, (closed aR aM cB hH kK cC r.hcl).1]
  case tunnel =>
    rename_i call
    obtain ⟨r⟩ := (client_tunnel_iff ..).mp call
    simp [Safe, handed aR aM cB hH kK cC r.hho]
  case interim =>
    rename_i call
    exact (interim_space aR aM cB hH kK cC call).safe room
  case idle => subst next; exact Cost.safe (by simp [Cost]) room
  case upgrade =>
    rename_i call
    apply Cost.safe _ room
    cases (client_upgrade_iff ..).mp call <;>
      grind only [Cost, → handed, → drop_frame, cases Fixed, → emit_cost]

private theorem hide_host_cost {absolute}
    (run : rules.Http1.hide_host aR aM cB hH kK cC s absolute = ok next) :
    Cost s next 0 0 := by
  obtain ⟨_, rfl⟩ := hide_host_kept aR aM cB hH kK cC run
  grind only [Cost]

theorem request_space (run : rules.Http1.server_head aR aM cB hH kK cC s = ok next) :
    Cost s next 2 0 := by
  cases (server_head_iff ..).mp run
  case accepted =>
    rename_i tail
    split at tail <;> grind only [Cost, → inserted_frame, cases Fixed, → hide_host_cost,
      active_eq, ok.injEq, → emit_cost]
  all_goals grind only [Cost, → inserted_frame, cases Fixed]

theorem rejection_space {err}
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next) : Cost s next 2 0 := by
  cases (server_rejected_iff ..).mp run <;> grind only [Cost, → emit_cost, → inserted_frame, cases Fixed]

theorem rejection_dead {framing}
    (run : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok next) :
    next.connection.live = false := by
  cases (client_rejected_iff ..).mp run <;> grind only [→ closed]

end Http1Timeout
