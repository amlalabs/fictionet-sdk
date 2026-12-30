import Http1Engine.IdleOrigin
import Http1Engine.Effect.Http1.TimeoutFirst
import Http1Engine.Effect.Http1.RetryFinishSending

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem appended {T : Type} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {item : T} {answer} (held : ∃ items, QueueProofs.Holds q items)
    (space : q.len.val < N.val) (run : fictionet_core.queue.Queue.push q item = ok (answer, q')) :
    ∃ items, QueueProofs.Holds q items ∧ QueueProofs.Holds q' (items ++ [item]) := by
  obtain ⟨items, valid⟩ := held
  obtain ⟨_, after, push, outcome⟩ := QueueProofs.push_spec q items valid item
  have same := (Prod.mk.inj (Result.ok_injective (push.symm.trans run))).2
  subst after
  rw [valid.1] at space
  have pushed := outcome.resolve_right (fun full => (Nat.not_le_of_gt space) full.1)
  exact ⟨items, valid, pushed.2.2⟩

theorem abandon_returns (held : RetryQueues s) :
    ∃ mid, rules.Http1.abandon_response aR aM cB hH kK cC s = ok mid := by
  simp only [abandon_response_iff]
  cases read : s.read with
  | Body rd =>
    cases server : s.server
    · obtain ⟨_, emit⟩ := emit_returns aR aM cB hH kK cC
        (s := { s with abandoned := some rd.number }) held (.Error rd.number .Incomplete) rfl rfl
      exact ⟨_, .clientEmit rd read server emit⟩
    cases discard : rd.discard
    · obtain ⟨_, emit⟩ := emit_returns aR aM cB hH kK cC held (.Error rd.number .Incomplete) rfl rfl
      exact ⟨_, .serverEmit rd read server discard emit⟩
    · exact ⟨s, .serverDiscard rd read server discard rfl⟩
  | _ => exact ⟨s, .notBody (by simp [read]) rfl⟩

private theorem abandon_frame (run : rules.Http1.abandon_response aR aM cB hH kK cC s = ok next) :
    next.write = s.write ∧ next.connection = s.connection ∧ next.wire = s.wire := by
  cases (abandon_response_iff aR aM cB hH kK cC _ _).mp run with
  | notBody _ eq | serverDiscard _ _ _ _ eq => subst next; exact ⟨rfl, rfl, rfl⟩
  | serverEmit _ _ _ _ emit | clientEmit _ _ _ emit =>
    cases (emit_iff aR aM cB hH kK cC _ _ _).mp emit <;> subst next <;> exact ⟨rfl, rfl, rfl⟩

private def FinishSent (s next : Engine) : Prop :=
  next.front = some .Finish ∨
    ∃ ws, QueueProofs.Holds s.wire ws ∧ QueueProofs.Holds next.wire (ws ++ [.Finish])

private theorem sent_finish
    (run : rules.Http1.send aR aM cB hH kK cC s .Finish = ok next)
    (held : RetryQueues s) (space : s.wire.len.val < WIRE.val) : FinishSent s next := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp run with
  | front _ _ eq => subst next; exact .inl rfl
  | queued _ _ _ _ push eq | overrun _ _ _ _ _ push eq =>
    subst next
    exact .inr (appended held.2.holds space push)

private theorem finish (held : RetryQueues s) (space : s.wire.len.val < WIRE.val)
    (run : rules.Http1.half_close aR aM cB hH kK cC s = ok next) :
    next.write = .Ended ∧ next.connection = s.connection ∧
    (s.write ≠ .Ended → FinishSent s next) := by
  cases (half_close_iff aR aM cB hH kK cC _ _).mp run with
  | alreadyEnded ended _ _ eq =>
    subst next
    exact ⟨rfl, rfl, fun h => (h ended).elim⟩
  | sendFinish _ _ _ sent =>
    have frame := send_core aR aM cB hH kK cC _ _ next sent
    have placed := sent_finish aR aM cB hH kK cC sent held space
    exact ⟨frame.1.write, frame.1.connection, fun _ => placed⟩

theorem stop_returns (held : RetryQueues s) (enabled : CanStop s) :
    ∃ after, rules.Http1.stop aR aM cB hH kK cC s = ok after ∧ Stopped s after := by
  obtain ⟨mid, ab⟩ := abandon_returns aR aM cB hH kK cC held
  obtain ⟨write, conn, wire⟩ := abandon_frame aR aM cB hH kK cC ab
  have valid := abandon_response_retryQueues aR aM cB hH kK cC held ab
  obtain ⟨state, half⟩ := half_close_returns aR aM cB hH kK cC valid
  have space : mid.wire.len.val < WIRE.val := by
    rw [wire]
    have bound := enabled.2.1
    split at bound <;> split at bound <;> omega
  obtain ⟨ended, kept, sent⟩ := finish aR aM cB hH kK cC valid space half
  have both : (state.connection.peer_ended || writeEnded s.write) = true ↔
      s.write = .Ended ∨ s.connection.peer_ended = true := by
    rw [kept, conn]
    cases s.write <;> simp [writeEnded]
  simp only [stop_eq, ab, bind_ok, half, finish_closure_iff]
  by_cases close : s.write = .Ended ∨ s.connection.peer_ended = true
  · obtain ⟨after, ran⟩ := close_returns aR aM cB hH kK cC
      (half_close_retryQueues aR aM cB hH kK cC valid half)
    have post := close_core aR aM cB hH kK cC _ after ran
    have stopped : Stopped s after := by
      refine ⟨post.write, fun _ => post.not_live, ?_⟩
      intro active peer
      exact False.elim (Bool.false_ne_true (peer.symm.trans (close.resolve_left active)))
    exact ⟨after, .close (both.mpr close) ended ran, stopped⟩
  have stopped : Stopped s state := by
    refine ⟨ended, fun h => (close h).elim, fun openWrite _ => ?_⟩
    have output := sent (write ▸ openWrite)
    unfold FinishSent at output
    rw [wire] at output
    exact output
  exact ⟨state, .keep (fun h => close (both.mp h.1)) rfl, stopped⟩

end Http1Timeout
