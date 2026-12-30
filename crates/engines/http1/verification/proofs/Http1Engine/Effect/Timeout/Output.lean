import Http1Engine.Effect.Timeout.Activity
import Http1Engine.Effect.Http1.TimeoutDeadline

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

def occupied (s : Engine) := s.wire.len.val + s.front.isSome.toNat

theorem output_changed (lt : occupied s < occupied next) :
    next.front.isSome ≠ s.front.isSome ∨ next.wire.len ≠ s.wire.len := by
  by_contra! same
  simp [occupied, same.1, same.2] at lt

structure Outgoing (s next : Engine) : Prop where
  write : next.write = s.write
  read : next.read = s.read
  now : next.now = s.now
  stamp : next.last_activity = s.last_activity
  count : occupied next = occupied s + 1
  length : next.wire.len.val ≤ s.wire.len.val + 1

theorem outgoing {w} (call : rules.Http1.send aR aM cB hH kK cC s w = ok next)
    (room : s.wire.len.val < WIRE.val) : Outgoing s next := by
  cases (send_iff ..).mp call with
  | front empty _ eq =>
    subst next
    constructor <;> first | rfl | simp [occupied, empty]
  | queued _ _ _ _ push eq | overrun _ _ _ _ _ push eq =>
    subst next
    have sent := ((Http1EngineLengthBody.push_ok _ _ _ push).resolve_left
      (fun h => (Nat.not_le_of_gt room) h.1)).2.2
    have len := sent.len
    simp only [List.length_singleton] at len
    constructor <;> first | rfl | simp only [occupied]; omega

/-- Closing either ends HTTP or leaves an active half-close with a
newly queued finish and the reader at the discard barrier. -/
def Halved (s next : Engine) : Prop :=
  next.write = .Ended ∧ (next.connection.live = true →
    next.read = .Discard ∧ next.last_activity = s.now ∧ occupied s < occupied next)

theorem half_result {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (room : s.wire.len.val < WIRE.val)
    (half : rules.Http1.half_close aR aM cB hH kK cC s = ok mid)
    (finish : rules.Http1.finish_closure aR aM cB hH kK cC mid (writeEnded s.write) = ok next) :
    Halved s next := by
  cases (finish_closure_iff ..).mp finish with
  | close _ _ call =>
    have dead := closed aR aM cB hH kK cC call
    exact ⟨dead.2, by simp [dead.1]⟩
  | keep no eq =>
    subst next
    cases (half_close_iff ..).mp half with
    | alreadyEnded w _ _ eq =>
      subst mid
      exact (no ⟨by simp [w,writeEnded], rfl⟩).elim
    | sendFinish w _ _ send =>
      have h := outgoing aR aM cB hH kK cC send room
      have conn : mid.connection = s.connection := by
        cases (send_iff ..).mp send <;> subst mid <;> rfl
      have peer : s.connection.peer_ended = false := by
        have bad := fun e => no ⟨e, h.write⟩
        rw [conn] at bad
        simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr bad)).1
      have count : occupied mid = occupied s + 1 := h.count
      exact ⟨h.write, fun _ => ⟨by rw [h.read]; simp [halfCloseRead, peer], h.stamp, by omega⟩⟩

theorem Halved.mark (h : Halved s next) : Mark s next := by
  cases live : next.connection.live with
  | false => exact .dead live h.1
  | true =>
    obtain ⟨read, stamp, count⟩ := h.2 live
    exact .wrote (.stop h.1) (by simp [read, Delivers]) stamp (output_changed count)

theorem stop_result (room : s.wire.len.val < WIRE.val)
    (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) : Halved s next := by
  obtain ⟨r⟩ := stop_effect aR aM cB hH kK cC _ _ run
  have frame : Fixed s r.s_ab := by
    cases (abandon_response_iff ..).mp r.abandon
    case notBody _ eq | serverDiscard _ _ _ _ eq => rw [eq]; constructor <;> rfl
    all_goals
      rename_i emit
      have g := emit_frame aR aM cB hH kK cC emit
      exact { write := g.write, read := g.read, connection := g.connection, stamp := g.stamp,
              now := g.now, front := g.front, wire := g.wire, segment := g.segment }
  have finish := r.finish_closure
  rw [← frame.write] at finish
  have h := half_result aR aM cB hH kK cC (by rw [frame.wire]; exact room) r.half_close finish
  simpa only [Halved, occupied, frame.now, frame.wire, frame.front] using h

end Http1Timeout
