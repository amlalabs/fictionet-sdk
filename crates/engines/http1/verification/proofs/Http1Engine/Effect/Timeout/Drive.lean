import Http1Engine.Effect.Timeout.Automatic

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

theorem duty {job} (own : rules.Http1.own_work aR aM cB hH kK cC s = ok (some job))
    (automatic : job ≠ .Timeout) (other : job ≠ .Tick) :
    Space s 4 ∧ s.write = .Ready := by
  cases (own_work_iff ..).mp own
  case noRoom | timeoutChecked => grind only
  case tick => grind only
  case sendError room _ ready _ _ | continueNow room _ ready _ _ | finishServer room _ ready _ _ _ =>
    exact ⟨(regular_room ..).mp room, ready⟩

theorem due_space (own : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .Timeout)) :
    s.wire.len.val < WIRE.val := by
  have timed : rules.Http1.timed_out aR aM cB hH kK cC s = ok true := by
    cases (own_work_iff ..).mp own <;> grind only
  obtain ⟨writes, count, room⟩ := timed_out_room aR aM cB hH kK cC _ timed
  have space := ((room_count ..).mp room).2
  cases w : s.write <;> cases pe : s.connection.peer_ended <;>
    simp [rules.Http1.stop_writes, w, pe] at count <;> subst writes <;> scalar_tac

theorem tick_mark (free : s.user.len.val + 2 ≤ USER.val) (clean : Delivers s.read)
    (run : rules.Http1.tick aR aM cB hH kK cC s = ok next) : Mark s next := by
  cases (tick_iff ..).mp run with
  | other _ eq => subst next; exact quiet_mark clean
  | body w body emit =>
    have frame := emit_frame aR aM cB hH kK cC emit
    have pair := proceed_frame aR aM cB hH kK cC body (by omega) emit
    have receipt : Receipt s next := .quiet pair.1 (by rw [frame.read]; exact clean)
      frame.stamp frame.front frame.wire pair.2 (by simp [Message])
    apply receipt.mark
    rw [frame.segment]
    dsimp only
    grind only [lt_irrefl]

theorem drive_mark (clean : Delivers s.read)
    (run : rules.Http1.drive aR aM cB hH kK cC s = ok (true, next)) : Mark s next := by
  cases (drive_iff ..).mp run
  case none => contradiction
  case sendErrorNone | continueNowNone => subst next; exact quiet_mark clean
  case tick _ own call =>
    exact tick_mark aR aM cB hH kK cC (own_work_room aR aM cB hH kK cC _ _ own) clean call
  case timeout _ own call =>
    exact (stop_result aR aM cB hH kK cC (due_space aR aM cB hH kK cC own) call).mark
  case sendError _ _ own _ call =>
    have post := duty aR aM cB hH kK cC own (by simp) (by simp)
    exact error_mark aR aM cB hH kK cC post.1.2 post.2 clean call
  case continueNow _ _ own _ call =>
    have post := duty aR aM cB hH kK cC own (by simp) (by simp)
    exact continue_mark aR aM cB hH kK cC post.1.2 clean call
  case finishServer _ own call =>
    obtain ⟨room, ready⟩ := duty aR aM cB hH kK cC own (by simp) (by simp)
    obtain ⟨_, half, finish⟩ := (finish_server_iff ..).mp call
    exact (half_result aR aM cB hH kK cC (by have := room.2; omega) half
      (by rw [ready]; exact finish)).mark

theorem advance_mark {b} (clean : Delivers s.read)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b, next)) : Mark s next := by
  cases (advance_iff ..).mp run
  case transportFailed =>
    rename_i call _
    obtain ⟨r⟩ := (transport_failed_iff ..).mp call
    have stop := closed aR aM cB hH kK cC r.hcl
    exact .dead stop.1 stop.2
  case transportNoRoom | deadHanded => subst next; exact quiet_mark clean
  case drove => rename_i call _; exact drive_mark aR aM cB hH kK cC clean call
  case received =>
    rename_i mid drive read
    have same : mid = s := by cases (drive_iff ..).mp drive <;> grind only
    subst mid
    exact receive_mark aR aM cB hH kK cC clean read
  case deadRelease => rename_i call; exact release_mark aR aM cB hH kK cC clean call

end Http1Timeout
