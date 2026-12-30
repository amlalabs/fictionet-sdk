import Http1Engine.Effect.Timeout.Final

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

private theorem hand {h} (run : rules.Http1.hand_over aR aM cB hH kK cC s h = ok next) :
    next.connection.live = false ∧ next.write = s.write := by
  refine ⟨(hand_over_core aR aM cB hH kK cC _ _ _ run).not_live, ?_⟩
  cases (hand_over_iff ..).mp run
  all_goals
    rename_i tail
    have g := emit_frame aR aM cB hH kK cC tail.hemit
    try exact g.write
  rename_i _ _ _ emit
  exact g.write.trans (emit_frame aR aM cB hH kK cC emit).write

private theorem upgrade (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok next) : Receipt s next := by
  cases (client_upgrade_iff ..).mp run with
  | handOver _ _ _ _ _ _ drop emit _ _ _ _ call =>
    have h := hand aR aM cB hH kK cC call
    have g := emit_frame aR aM cB hH kK cC emit
    have d := (drop_frame aR aM cB hH kK cC drop).1
    exact ⟨.same (h.2.trans (g.write.trans d.write)), by simp [h.1]⟩
  | pending _ _ _ _ _ _ drop emit _ _ _ _ eq =>
    subst next
    have g := emit_frame aR aM cB hH kK cC emit
    obtain ⟨d, u⟩ := drop_frame aR aM cB hH kK cC drop
    have sent := emitted aR aM cB hH kK cC emit (by rw [u]; dsimp only; omega)
    rw [u] at sent
    exact .quiet (.same (g.write.trans d.write)) (by simp [Delivers])
      (g.stamp.trans d.stamp) (g.front.trans d.front) (g.wire.trans d.wire) sent (by simp [Message])

theorem response_receipt (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) : Receipt s next := by
  cases (response_head_iff ..).mp run
  case idle => subst next; exact .id clean
  case upgrade => rename_i call; exact upgrade aR aM cB hH kK cC free call
  case invalidUpgrade =>
    rename_i call
    obtain ⟨r⟩ := (client_invalid_upgrade_iff ..).mp call
    have stop := closed aR aM cB hH kK cC r.hcl
    exact .close stop.1 stop.2
  case interim =>
    rename_i ne _ call
    exact interim_receipt aR aM cB hH kK cC ne clean free call
  case tunnel =>
    rename_i call
    obtain ⟨r⟩ := (client_tunnel_iff ..).mp call
    have h := hand aR aM cB hH kK cC r.hho
    have g := emit_frame aR aM cB hH kK cC r.hemit
    have d := (drop_frame aR aM cB hH kK cC r.hdrop).1
    exact ⟨.same (h.2.trans (g.write.trans d.write)), by simp [h.1]⟩
  case final => rename_i call; exact final_receipt aR aM cB hH kK cC free call

theorem rejected_response {framing}
    (run : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok next) : Receipt s next := by
  cases (client_rejected_iff ..).mp run <;> rename_i call
  all_goals
    have stop := closed aR aM cB hH kK cC call
    exact .close stop.1 stop.2

end Http1Timeout
