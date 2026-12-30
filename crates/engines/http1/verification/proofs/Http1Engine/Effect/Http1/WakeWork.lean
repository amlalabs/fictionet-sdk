import Http1Engine.Effect.Http1.WakeRead
import Http1Engine.Effect.Http1.WakeDeadline
import Http1Engine.Effect.Http1.MayCloseLocally
import Http1Engine.Effect.Rules.Oldest

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Http1EngineRules

/-- The same guarded row read supplies both the idle and the server checks. -/
private theorem wake_row (r : connection.Rules PENDING) :
    (∃ row, connection.Rules.oldest r = ok row) ∧ (∃ owed, connection.Rules.owed r = ok owed) := by
  simp only [oldest_iff, owed_iff]
  by_cases empty : r.pending = 0#usize
  · exact ⟨⟨_, .empty empty rfl⟩, ⟨_, .idleEmpty empty rfl⟩⟩
  by_cases outside : r.start ≥ PENDING
  · exact ⟨⟨_, .badStart empty outside rfl⟩, ⟨_, .idleBadStart empty outside rfl⟩⟩
  have inside : r.start.val < r.rows.val.length := by rw [rows_length]; scalar_tac
  have read := List.getElem?_eq_getElem inside
  refine ⟨⟨_, .some empty outside _ read rfl⟩, ?_⟩
  cases error : r.rows.val[r.start.val].error with
  | some _ => exact ⟨_, .error empty outside _ read (by simp [error]) rfl⟩
  | none =>
    cases due : r.rows.val[r.start.val].expect.continue_due with
    | true => exact ⟨_, .continueDue empty outside _ read error due rfl⟩
    | false => exact ⟨_, .nothing empty outside _ read error due rfl⟩

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem wake_idle_origin :
    ∃ idle, rules.Http1.idle_deadline aR aM cB hH kK cC s = ok idle ∧
      (idle = none ∨ ∃ duration, s.config.idle_timeout = some duration ∧
        idle = U64.checked_add s.last_activity duration) := by
  have stops : ∃ n, rules.Http1.stop_writes aR aM cB hH kK cC s = ok n := by
    cases write : s.write <;> cases peer : s.connection.peer_ended <;>
      simp [rules.Http1.stop_writes, write, peer]
  obtain ⟨n, count⟩ := stops
  obtain ⟨_, space⟩ := wake_room aR aM cB hH kK cC s (stopEvents s.read) n
  obtain ⟨_, oldest⟩ := (wake_row s.rules).1
  simp only [rules.Http1.idle_deadline, stop_events_eq, count, space, rules_may_close_eq,
    bind_ok, oldest, rules.later]
  have due {duration} (set : s.config.idle_timeout = some duration) :
      ∃ d, s.config.idle_timeout = some d ∧
        U64.checked_add s.last_activity duration = U64.checked_add s.last_activity d :=
    ⟨duration, set, rfl⟩
  repeat' first
    | exact ⟨_, rfl, .inl rfl⟩
    | exact ⟨_, rfl, .inr (due (by assumption))⟩
    | simp only [bind_ok]
    | split

theorem wake_idle :
    ∃ idle, rules.Http1.idle_deadline aR aM cB hH kK cC s = ok idle := by
  obtain ⟨_, run, _⟩ := wake_idle_origin aR aM cB hH kK cC s
  exact ⟨_, run⟩

theorem wake_timed_out :
    ∃ b, rules.Http1.timed_out aR aM cB hH kK cC s = ok b := by
  obtain ⟨_, idle⟩ := wake_idle aR aM cB hH kK cC s
  simp only [rules.Http1.timed_out, idle, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

theorem wake_own_work :
    ∃ work, rules.Http1.own_work aR aM cB hH kK cC s = ok work := by
  obtain ⟨_, timeout⟩ := wake_timed_out aR aM cB hH kK cC s
  obtain ⟨room, space⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES
  simp only [own_work_iff]
  cases room
  · exact ⟨_, .noRoom space _ timeout rfl⟩
  cases tick : writeTickDue s.now s.write
  case true => exact ⟨_, .tick space tick rfl⟩
  by_cases server : s.server = true ∧ s.write = .Ready
  · obtain ⟨owed, read⟩ := (wake_row s.rules).2
    cases owed with
    | Error => exact ⟨_, .sendError space server.1 server.2 read rfl⟩
    | Continue => exact ⟨_, .continueNow space server.1 server.2 read rfl⟩
    | Idle =>
      cases finish : (s.connection.peer_ended || readIsDiscard s.read) with
      | true => exact ⟨_, .finishServer space server.1 server.2 read finish rfl⟩
      | false => exact ⟨_, .timeoutChecked space tick (fun _ _ => .inr ⟨read, finish⟩) _ timeout rfl⟩
    | Nothing => exact ⟨_, .timeoutChecked space tick (fun _ _ => .inl read) _ timeout rfl⟩
  · exact ⟨_, .timeoutChecked space tick (fun a b => (server ⟨a, b⟩).elim) _ timeout rfl⟩

end Http1EngineRuns
