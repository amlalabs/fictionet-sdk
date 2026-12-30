import Http1Engine.Effect.Timeout.Delivery
import Http1Engine.Effect.Returns.Wake

import Http1Engine.Effect.Returns.SendError
import Http1Engine.ErrorSpace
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

open Http1EngineReturns

private def ResponseFront (s : Engine) : Prop :=
  ∃ head, s.front = some (.Octets (.Short head) false)

private def BeforeErrorHead (s : Engine) : Prop :=
  ResponseFront s ∨ (s.front = none ∧ fictionet_core.queue.Queue.is_empty s.wire = ok true)

private theorem put_head {head} (before : BeforeErrorHead s)
    (send : rules.Http1.send aR aM cB hH kK cC s (.Octets (.Short head) false) = ok next) :
    ResponseFront next := by
  cases (send_iff ..).mp send with
  | front _ _ eq => subst next; exact ⟨_, rfl⟩
  | queued _ empty busy _ _ eq | overrun _ empty busy _ _ _ eq =>
    subst next
    rcases before with first | ⟨none, zero⟩
    · exact first
    rw [zero, ok.injEq] at empty
    simp [none, ← empty, core.option.Option.is_none] at busy

private theorem half_head (first : ResponseFront s)
    (half : rules.Http1.half_close aR aM cB hH kK cC s = ok next) : ResponseFront next := by
  cases (half_close_iff ..).mp half
  case alreadyEnded => subst next; exact first
  rename_i send
  cases (send_iff ..).mp send
  case front =>
    obtain ⟨_, front⟩ := first
    grind only
  all_goals subst next; exact first

private theorem start_head {n kind head}
    (empty : rules.empty_body kind = ok true) (before : BeforeErrorHead s)
    (start : rules.Http1.start_response aR aM cB hH kK cC s n true kind true (.Short head) = ok next)
    (live : next.connection.live = true) : next.write = .Ended ∧ ResponseFront next := by
  cases (start_response_iff ..).mp start
  case emptyKeep => contradiction
  case body => rename_i bad _ _; cases Result.ok_injective (bad.symm.trans empty)
  rename_i active _ send _ half finish
  rw [active_eq, ok.injEq] at active
  subst_vars
  rw [finish_live aR aM cB hH kK cC finish live]
  exact ⟨(half_cost aR aM cB hH kK cC half).1,
    half_head aR aM cB hH kK cC (put_head aR aM cB hH kK cC (by exact before) send) half⟩

theorem error_output {row : connection.Info} {ex}
    (front : s.front = none) (empty : fictionet_core.queue.Queue.is_empty s.wire = ok true)
    (err : row.error ≠ none) (hit : s.exchanges.get s.oldest = ok (some ex))
    (call : rules.Http1.send_error aR aM cB hH kK cC s row = ok next) :
    next.connection.live = false ∨
      (next.write = .Ended ∧ ∃ head, next.front = some (.Octets (.Short head) false)) := by
  cases live : next.connection.live
  · exact .inl rfl
  right
  cases (send_error_iff ..).mp call
  case noError => contradiction
  case noExchange => rename_i get _; cases Result.ok_injective (get.symm.trans hit)
  case encodeNone => rename_i close; cases (closed aR aM cB hH kK cC close).1.symm.trans live
  case commit =>
    rename_i s1 s2 s3 n r _ _ _ _ _ prefixCall _ _ resumed drop start
    have pre : BeforeErrorHead s1 := by
      split at prefixCall
      · cases Result.ok_injective prefixCall; exact .inr ⟨front, empty⟩
      · exact .inl (put_head aR aM cB hH kK cC (by exact .inr ⟨front, empty⟩) prefixCall)
    obtain ⟨_, _, f, w⟩ := resume aR aM cB hH kK cC resumed
    have frame := (drop_frame aR aM cB hH kK cC drop).1
    apply start_head aR aM cB hH kK cC (by cases row.asked <;> rfl) _ start live
    unfold BeforeErrorHead ResponseFront
    rw [frame.front, frame.wire, f, w]
    exact pre

end Http1Timeout
