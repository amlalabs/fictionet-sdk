import Http1Engine.Effect.Timeout.ReadSpace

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

private theorem missing_end (reserve : Reserve s)
    (run : rules.Http1.abandon_response aR aM cB hH kK cC s = ok next) :
    next.user.len.val + 2 ≤ USER.val := by
  have users := reserve.1
  cases (abandon_response_iff ..).mp run
  case notBody | serverDiscard =>
    subst next
    cases read : s.read <;> simp only [read] at users <;> omega
  all_goals grind only [→ emit_cost]

theorem stop_safe (safe : Safe s) (up : s.connection.live = true)
    (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) : Safe next := by
  intro live
  have reserve := (safe up).reserve
  have free : s.wire.len.val < WIRE.val := by
    have bound := reserve.2
    cases w : s.write <;> simp only [w] at bound <;> omega
  have stop := stop_result aR aM cB hH kK cC free run
  obtain ⟨h⟩ := stop_effect aR aM cB hH kK cC _ _ run
  have missing := missing_end aR aM cB hH kK cC reserve h.abandon
  have half := half_cost aR aM cB hH kK cC h.half_close
  have fresh : s.write ≠ .Ended := by
    cases (finish_closure_iff ..).mp h.finish_closure with
    | close _ _ call => cases (closed aR aM cB hH kK cC call).1.symm.trans live
    | keep no _ => exact fun w => no ⟨by simp [w, writeEnded], half.1⟩
  have writes := (stop_cost aR aM cB hH kK cC run live).2.2
  have eq := finish_live aR aM cB hH kK cC h.finish_closure live
  simp only [Margin, stop.1, (stop.2 live).1, Nat.add_zero]
  refine ⟨by rw [eq, half.2.2.1]; exact missing, ?_⟩
  have bound := reserve.2
  cases w : s.write <;> grind only

theorem tick_safe (safe : Safe s) (up : s.connection.live = true)
    (own : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .Tick))
    (call : rules.Http1.tick aR aM cB hH kK cC s = ok next) : Safe next := by
  have due : writeTickDue s.now s.write = true := by
    cases (own_work_iff ..).mp own <;> grind only
  cases (tick_iff ..).mp call with
  | other _ eq => subst next; exact safe
  | body w body emit =>
    intro _
    have room := safe up
    have frame := emit_frame aR aM cB hH kK cC emit
    have length := (emit_cost aR aM cB hH kK cC emit).1
    cases alarm : w.waiting with
    | none => simp [writeTickDue, body, alarm] at due
    | some due =>
      simp only [Margin, body, alarm, frame.write, frame.wire, frame.read, Option.isSome_some,
        Option.isSome_none, Bool.toNat_true, Bool.toNat_false] at room ⊢
      dsimp only at length
      constructor <;> omega

end Http1Timeout
