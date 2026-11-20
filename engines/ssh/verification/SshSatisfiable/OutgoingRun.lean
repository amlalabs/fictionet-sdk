import SshSatisfiable.ConnectionFacts
import SshSatisfiable.OutgoingCapacity

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def localGlobalQueued : State :=
  { s20 with ready := s20.ready ++ [.globalRequest true global] }

noncomputable def localGlobalSent : State := SshSpec.flushService config localGlobalQueued
noncomputable def localGlobalAccounted : State :=
  accounted localGlobalSent localGlobalQueued (.globalRequest true global)
noncomputable def localGlobalReceived : State :=
  SshSpec.receive config localGlobalAccounted (incoming .requestFailure)
noncomputable def localGlobalAnswered : State := process config localGlobalReceived
noncomputable def localGlobalFirstNotice : State :=
  { localGlobalAnswered with notices := localGlobalAnswered.notices.tail }
noncomputable def localGlobalDelivered : State :=
  { localGlobalFirstNotice with notices := localGlobalFirstNotice.notices.tail }

theorem local_global_valid : config.codec.messageSendValid (.globalRequest true global) = true :=
  (services.messageSendValid _).mpr (by
    refine ⟨Or.inl rfl, ?_⟩
    dsimp only [Msg.SendValid, GlobalReq.SendValid, global]
    decide +kernel)

theorem local_global_enqueued : impl.step (config, s20) (.globalRequest true global) =
    some (.none, (config, localGlobalQueued)) := by
  have step := EngineStep.globalRequest (c := config) s20 true global
    (by decide +kernel) (by unfold readyRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
    local_global_valid (by decide +kernel)
  apply chosen_transition (Transition.step _ _ _ config_valid step)
  intro o t transition
  cases transition with
  | step _ _ _ enabled => cases enabled; exact ⟨rfl, rfl⟩
  | refused _ _ _ disabled => exact False.elim (disabled ⟨_, step⟩)
  | silentFailure _ _ _ _ _ _ _ _ input => simp at input

theorem local_global_sent : impl.step (config, localGlobalQueued) .flushService =
    some (.none, (config, localGlobalSent)) :=
  flush_service_step localGlobalQueued (.globalRequest true global) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) local_global_valid (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem local_global_accounted : impl.step (config, localGlobalSent)
    (.transmitted localGlobalQueued.sendEpoch (packetBytes localGlobalQueued (.globalRequest true global))) =
    some (.none, (config, localGlobalAccounted)) :=
  account_step localGlobalSent localGlobalQueued (.globalRequest true global)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem local_global_reply_received : impl.step (config, localGlobalAccounted)
    (.receive (incoming .requestFailure)) = some (.none, (config, localGlobalReceived)) :=
  receive_step localGlobalAccounted .requestFailure (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unfold receiveRoom; decide +kernel) (by decide +kernel)

theorem local_global_reply_processed : impl.step (config, localGlobalReceived) .process =
    some (.none, (config, localGlobalAnswered)) :=
  process_plain_step localGlobalReceived ⟨incoming .requestFailure, 5, true, .other⟩ []
    (by decide +kernel) (by decide +kernel) (by unfold transportRoom; decide +kernel) (by unfold readyBatchRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem local_global_result_delivered :
    impl.step (config, localGlobalAnswered) .drainNotice =
      some (.notice (some (.authenticated alice serviceConnection)), (config, localGlobalFirstNotice)) ∧
    impl.step (config, localGlobalFirstNotice) .drainNotice =
      some (.notice (some (.globalResult global false [])), (config, localGlobalDelivered)) ∧
    localGlobalDelivered.notices = [] :=
  ⟨drain_notice localGlobalAnswered, drain_notice localGlobalFirstNotice, rfl⟩

theorem local_global_reply_decoded :
    impl.deliver localGlobalAccounted (encodeMsg .requestFailure) = .receive (incoming .requestFailure) :=
  deliver_of (by decide +kernel) (by apply ok_of_check; decide +kernel)

theorem local_global_slots : pendingGlobalReplies localGlobalQueued = 1 ∧
    pendingGlobalReplies localGlobalSent = 1 ∧ pendingGlobalReplies localGlobalAccounted = 1 ∧
    pendingGlobalReplies localGlobalAnswered = 0 := by decide +kernel

theorem local_global_reachable : Engine.Reachable impl config (config, localGlobalDelivered) :=
  .step (.step (.step (.step (.step (.step (.step (reachable 20 (by decide))
    local_global_enqueued) local_global_sent) local_global_accounted)
    local_global_reply_received) local_global_reply_processed)
    local_global_result_delivered.1) local_global_result_delivered.2.1

noncomputable def localNoReplyQueued : State :=
  { s20 with ready := s20.ready ++ [.globalRequest false global] }

noncomputable def localNoReplySent : State := SshSpec.flushService config localNoReplyQueued

theorem local_no_reply_valid : config.codec.messageSendValid (.globalRequest false global) = true :=
  (services.messageSendValid _).mpr (by
    refine ⟨Or.inl rfl, ?_⟩
    dsimp only [Msg.SendValid, GlobalReq.SendValid, global]
    decide +kernel)

theorem local_no_reply_enqueued : impl.step (config, s20) (.globalRequest false global) =
    some (.none, (config, localNoReplyQueued)) := by
  have step := EngineStep.globalRequest (c := config) s20 false global
    (by decide +kernel) (by unfold readyRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
    local_no_reply_valid (by decide +kernel)
  apply chosen_transition (Transition.step _ _ _ config_valid step)
  intro o t transition
  cases transition with
  | step _ _ _ enabled => cases enabled; exact ⟨rfl, rfl⟩
  | refused _ _ _ disabled => exact False.elim (disabled ⟨_, step⟩)
  | silentFailure _ _ _ _ _ _ _ _ input => simp at input

theorem local_no_reply_sent : impl.step (config, localNoReplyQueued) .flushService =
    some (.none, (config, localNoReplySent)) :=
  flush_service_step localNoReplyQueued (.globalRequest false global) []
    (by decide +kernel) (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) local_no_reply_valid (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem local_no_reply_slots : pendingGlobalReplies localNoReplyQueued = 1 ∧
    pendingGlobalReplies localNoReplySent = 0 := by decide +kernel

theorem local_no_reply_reachable : Engine.Reachable impl config (config, localNoReplySent) :=
  .step (.step (reachable 20 (by decide)) local_no_reply_enqueued) local_no_reply_sent

#print axioms local_global_enqueued
#print axioms local_global_sent
#print axioms local_global_reply_decoded
#print axioms local_global_slots
#print axioms local_global_result_delivered
#print axioms local_global_reachable
#print axioms local_no_reply_enqueued
#print axioms local_no_reply_sent
#print axioms local_no_reply_slots
#print axioms local_no_reply_reachable

end SshSpec.Satisfiable.Session
