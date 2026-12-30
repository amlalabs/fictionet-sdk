import Http1Engine.Effect.Timeout.CancelSpace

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

theorem finish_receive_cost {rd count}
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd count = ok next) :
    Cost s next 1 0 ∧ (next.connection.live = true → next.write = s.write ∧
      ∀ r, next.read ≠ .Body r) := by
  cases (finish_receive_iff ..).mp run
  case clientClose => grind only [Cost, → closed]
  all_goals
    rename_i emit
    split at emit <;> grind only [Cost, → emit_cost, → emit_frame, cases Fixed,
      ok.injEq, Http1EngineRules.after_request_eq]

private theorem stopped_body_cost
    (run : rules.Http1.stop_body aR aM cB hH kK cC s = ok next) :
    (next.user.len.val ≤ s.user.len.val ∧ next.wire.len.val ≤ s.wire.len.val) ∨
      (next.write = .Ended ∧ next.user.len.val ≤ s.user.len.val + 1 ∧
        next.wire.len.val ≤ s.wire.len.val + 1) := by
  cases (stop_body_iff ..).mp run
  case ready cancel _ _ | ended cancel _ _ =>
    have user := (cancel_requests_core aR aM cB hH kK cC _ _ cancel).2
    grind only [→ cancel_cost]
  case body =>
    rename_i cancel _ _ _ send emit
    have user := (cancel_requests_core aR aM cB hH kK cC _ _ cancel).2
    grind only [→ cancel_cost, → send_cost, → emit_cost]

private theorem before_body {ex status kind modern closes}
    (p : ClientFinalPrefix aR aM cB hH kK cC s next ex status kind modern closes) :
    (next.user.len.val ≤ s.user.len.val + 2 ∧ next.wire.len.val ≤ s.wire.len.val) ∨
      (next.write = .Ended ∧ next.user.len.val ≤ s.user.len.val + 3 ∧
        next.wire.len.val ≤ s.wire.len.val + 1) := by
  obtain ⟨f, user⟩ := drop_frame aR aM cB hH kK cC p.hdrop
  have wire := f.wire
  have act := Result.ok_injective ((active_eq ..).symm.trans p.hact)
  have stop := p.hstop
  have head := emit_cost aR aM cB hH kK cC p.he1
  have advice := p.he2
  split at stop <;> split at advice <;> grind only [ok.injEq, → emit_cost, → stopped_body_cost]

theorem final_space {ex status kind modern closes explicit}
    (room : ReadSpace s)
    (run : rules.Http1.client_final aR aM cB hH kK cC s ex status kind modern closes explicit =
      ok next) : Safe next := by
  intro live
  unfold ReadSpace at room
  cases (client_final_iff ..).mp run with
  | body _ p _ rd _ eq =>
    subst next
    rcases before_body aR aM cB hH kK cC p with ordinary | stopped
    · apply plenty <;> dsimp only <;> omega
    · simp only [Reserve, stopped.1]; constructor <;> omega
  | empty mid p _ _ _ finish =>
    have result := finish_receive_cost aR aM cB hH kK cC finish
    have cost := result.1 live
    obtain ⟨write, done⟩ := result.2 live
    rcases before_body aR aM cB hH kK cC p with ordinary | stopped
    · rw [Reserve, write]
      cases r : next.read <;> cases w : mid.write <;> simp only <;>
        first | omega | grind only | rename_i body; cases body.waiting <;> simp <;> omega
    · rw [Reserve, write, stopped.1]
      cases r : next.read <;> grind only

end Http1Timeout
