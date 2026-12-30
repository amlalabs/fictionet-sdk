import Http1Engine.Effect.Timeout.Output
import Http1Engine.CommandWait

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

def CommandMark (s next : Engine) : Prop :=
  (next.write = s.write ∧ occupied next = occupied s ∧ next.last_activity = s.last_activity) ∨
  (next.connection.live = true → occupied s < occupied next ∧ next.last_activity = s.now)

def HeadMark (s next : Engine) : Prop :=
  CommandMark s next ∧ (s.write ≠ .Ready → next.write = s.write)

theorem wrote {item} (send : rules.Http1.send aR aM cB hH kK cC s item = ok next) :
    s.wire.len.val < WIRE.val →
      occupied next = occupied s + 1 ∧ next.now = s.now ∧ next.last_activity = s.last_activity ∧
      next.wire.len.val ≤ s.wire.len.val + 1 := by
  intro room
  have h := outgoing aR aM cB hH kK cC send room
  exact ⟨h.count, h.now, h.stamp, h.length⟩

theorem half_more {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (half : rules.Http1.half_close aR aM cB hH kK cC s = ok mid)
    (finish : rules.Http1.finish_closure aR aM cB hH kK cC mid false = ok next) :
    s.wire.len.val < WIRE.val → next.connection.live = true →
      occupied s ≤ occupied next ∧ next.last_activity = s.last_activity ∨
      occupied s < occupied next ∧ next.last_activity = s.now := by
  intro room live
  cases (finish_closure_iff ..).mp finish with
  | close _ _ call => cases (closed aR aM cB hH kK cC call).1.symm.trans live
  | keep _ eq =>
    subst next
    cases (half_close_iff ..).mp half with
    | alreadyEnded _ _ _ eq => subst mid; exact .inl ⟨le_rfl, rfl⟩
    | sendFinish _ _ _ send =>
      have h := outgoing aR aM cB hH kK cC send room
      exact .inr ⟨Nat.lt_of_succ_le h.count.ge, h.stamp⟩

theorem handed {h} (run : rules.Http1.hand_over aR aM cB hH kK cC s h = ok next) :
    next.connection.live = false :=
  (hand_over_core aR aM cB hH kK cC _ _ _ run).not_live

theorem finish_mark {w} (call : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) :
    s.wire.len.val < WIRE.val → next.connection.live = true →
      occupied s ≤ occupied next ∧ next.last_activity = s.now := by
  cases (finish_sending_iff ..).mp call <;>
    grind only [→ half_more, → handed, active_eq, ok.injEq, occupied]

theorem end_mark {trailers done} (free : s.wire.len.val + 6 ≤ WIRE.val)
    (call : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done,next)) :
    CommandMark s next := by
  cases (send_end_iff ..).mp call
  case run tail =>
    cases tail <;> grind only [CommandMark, → wrote, → finish_mark, occupied]
  all_goals grind only [CommandMark]

theorem close_end_mark {done w} (body : s.write = .Body w) (free : s.wire.len.val + 6 ≤ WIRE.val)
    (call : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done,next)) :
    CommandMark s next := by
  cases (send_close_delimited_end_iff ..).mp call with
  | client _ eq => cases eq; exact .inl ⟨rfl, rfl, rfl⟩
  | server _ _ _ half finish eq =>
    cases eq
    have h := half_result aR aM cB hH kK cC (by omega) half (by rw [body]; exact finish)
    exact .inr (fun live => ⟨(h.2 live).2.2, (h.2 live).2.1⟩)

end Http1Timeout
