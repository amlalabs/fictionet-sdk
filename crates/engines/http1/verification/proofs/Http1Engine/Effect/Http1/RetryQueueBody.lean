import Http1Engine.Effect.Http1.RetryQueueClose
import Http1Engine.Effect.Http1.FinishSending
import Http1Engine.Effect.Http1.SendCloseDelimitedEnd
import Http1Engine.Effect.Http1.SendData
import Http1Engine.Effect.Http1.SendEnd

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem active_retryQueues (held : RetryQueues s)
    (run : rules.Http1.active aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  rw [active_eq, ok_eq_ok] at run
  subst next
  exact held

theorem hand_over_retryQueues {hand} (held : RetryQueues s)
    (run : rules.Http1.hand_over aR aM cB hH kK cC s hand = ok next) : RetryQueues next := by
  have finish {mid} (tail : HandOverTail aR aM cB hH kK cC mid next hand)
      (queued : RetryQueues mid) : RetryQueues next := by
    refine emit_retryQueues aR aM cB hH kK cC ?_ tail.hemit
    exact queued
  cases (hand_over_iff aR aM cB hH kK cC s next hand).mp run with
  | server _ tail | clientIdle _ _ tail => exact finish tail held
  | clientPending _ _ _ recovery tail =>
    exact finish tail (emit_retryQueues aR aM cB hH kK cC held recovery)

theorem finish_sending_retryQueues {w} (held : RetryQueues s)
    (run : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) : RetryQueues next := by
  cases (finish_sending_iff aR aM cB hH kK cC s next w).mp run with
  | closing _ _ _ active _ _ half finish =>
    have before := active_retryQueues aR aM cB hH kK cC held active
    refine finish_closure_retryQueues aR aM cB hH kK cC ?_ finish
    refine half_close_retryQueues aR aM cB hH kK cC ?_ half
    exact before
  | ready _ _ active _ _ _ eq =>
    have before := active_retryQueues aR aM cB hH kK cC held active
    subst next
    exact before
  | handOver _ _ _ active _ _ _ hand =>
    have before := active_retryQueues aR aM cB hH kK cC held active
    refine hand_over_retryQueues aR aM cB hH kK cC ?_ hand
    exact before

theorem send_close_delimited_end_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  cases (send_close_delimited_end_iff aR aM cB hH kK cC s (done, next)).mp run with
  | client _ eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    exact held
  | server _ _ _ half finish eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    exact finish_closure_retryQueues aR aM cB hH kK cC
      (half_close_retryQueues aR aM cB hH kK cC held half) finish

theorem send_end_retryQueues {trailers done} (held : RetryQueues s)
    (run : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done, next)) :
    RetryQueues next := by
  cases (send_end_iff aR aM cB hH kK cC s trailers (done, next)).mp run
  case run htail =>
    cases htail
    all_goals
      rename_i eq
      have same := (Prod.mk.inj eq).2
      subst next
    case noneOk send finish | someOk send finish =>
      refine finish_sending_retryQueues aR aM cB hH kK cC ?_ finish
      refine send_retryQueues aR aM cB hH kK cC ?_ send
      exact held
    all_goals exact held
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact held

theorem content_queued {bytes length cost} (held : RetryQueues s)
    (size : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
    (send : rules.Http1.send aR aM cB hH kK cC s (.Octets bytes true) = ok next)
    (added : next.wire_octets + length = ok cost) :
    RetryQueues { next with wire_octets := cost } := by
  have sizeEq := Http1EngineLengthBody.octets_len aR bytes length size
  obtain ⟨user, bound⟩ := send_bound aR aM cB hH kK cC (budget := cost)
    held.2 send (by
      rw [Http1EngineLengthBody.uadd_ok added, sizeEq]
      exact Nat.le_refl _)
  exact ⟨user.symm ▸ held.1, bound⟩

theorem send_data_sent_retryQueues {bytes length before} (held : RetryQueues s)
    (size : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
    (turn : SendDataSent aR aM cB hH kK cC s next bytes length before) :
    RetryQueues next := by
  have prefixQueued : RetryQueues turn.s1 := by
    have prefixRun := turn.hs1
    split at prefixRun
    · obtain ⟨_, _, send⟩ := bind_eq_ok.mp prefixRun
      refine send_retryQueues aR aM cB hH kK cC ?_ send
      exact held
    · rw [← ok_eq_ok.mp prefixRun]
      exact held
  have queued := content_queued aR aM cB hH kK cC prefixQueued size turn.hs2 turn.hwire
  have suffixQueued : RetryQueues turn.s3 := by
    have suffixRun := turn.hs3
    unfold sendDataSuffix at suffixRun
    split at suffixRun
    · split at suffixRun
      · obtain ⟨_, _, send⟩ := bind_eq_ok.mp suffixRun
        refine send_retryQueues aR aM cB hH kK cC ?_ send
        exact queued
      · rw [← ok_eq_ok.mp suffixRun]
        exact queued
    · rw [← ok_eq_ok.mp suffixRun]
      exact queued
  exact active_retryQueues aR aM cB hH kK cC suffixQueued turn.hact

theorem send_data_retryQueues {bytes done} (held : RetryQueues s)
    (run : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done, next)) :
    RetryQueues next := by
  cases (send_data_iff aR aM cB hH kK cC s bytes (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case noneSent sent | someKeep sent =>
    have queued := send_data_sent_retryQueues aR aM cB hH kK cC held (by assumption) sent
    exact queued
  case someFinish =>
    rename_i sent _ _ _ finish
    have queued := send_data_sent_retryQueues aR aM cB hH kK cC held (by assumption) sent
    refine finish_sending_retryQueues aR aM cB hH kK cC ?_ finish
    exact queued
  all_goals exact held

end Http1EnginePorts
