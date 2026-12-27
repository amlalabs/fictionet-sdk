import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # TcpLayerTopTimersRowEmitResidual: TIME-WAIT anchor, keep-alive and user-timeout deadlines, SND state and owed replies after a sent entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section PostSlot

/-- `twAnchor` is unchanged by appending a `.sent` event once already in `TIME-WAIT`. -/
theorem twAnchor_snoc_sent_in_tw (a : Agreed) (p : List Event) (tx : Tx)
    (htw : timeWait a p = true) :
    twAnchor a (p ++ [.sent tx]) = twAnchor a p := by
  unfold twAnchor
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> simp [htw]

/-- `keepAliveDeadline` strictly below `seq.FAR` implies full eligibility and strict progress. -/
theorem keepAliveDeadline_lt_far {B E : Type} (row' : conn.Conn B E)
    (hlt : keepAliveDeadline row' < seq.FAR.val)
    (hka_pos : row'.keep_alive_ms ≠ seq.FAR → 1 ≤ row'.keep_alive_ms.val)
    (_hintvl_pos : 0 < row'.probes_unanswered.val →
      1 ≤ row'.settings.keep_alive_intvl_ms.val ∨ 1 ≤ row'.rtt.rto.val := by
      intro _; right; omega) :
    row'.keep_alive_ms ≠ seq.FAR ∧
    row'.keep_alive_owed = conn.KeepAlive.No ∧
    (row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2) ∧
    row'.send.max = row'.send.una ∧
    row'.keep_alive_from.val < keepAliveDeadline row' := by
  have interval : 0 < row'.probes_unanswered.val →
      0 < max row'.settings.keep_alive_intvl_ms.val (min row'.rtt.rto.val seq.FAR.val) := by
    intro probed
    have := _hintvl_pos probed
    have := seq.FAR_val
    omega
  unfold keepAliveDeadline at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hcond hpu hlka
  · exact absurd hlt (Nat.lt_irrefl _)
  all_goals
    have hka_ne : row'.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
    have helig : row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2 := by
      cases hs : row'.state <;> simp [hs] at hcond ⊢
    have hmu : row'.send.max = row'.send.una :=
      Classical.not_not.mp (fun h => hcond (Or.inr (Or.inr (Or.inl h))))
    have howed : row'.keep_alive_owed = conn.KeepAlive.No := by
      cases ho : row'.keep_alive_owed <;> simp [ho] at hcond ⊢
    have h1 := hka_pos hka_ne
    refine ⟨hka_ne, howed, helig, hmu, ?_⟩
  · have passed := (fullMs_reached le_rfl (max_lt_iff.mp hlt).2).1
    exact lt_max_of_lt_right ((Nat.lt_add_of_pos_right (interval ‹_›)).trans_le passed)
  · exact (Nat.lt_add_of_pos_right h1).trans_le (fullMs_reached le_rfl hlt).1
  · have passed := (fullMs_reached le_rfl (max_lt_iff.mp (max_lt_iff.mp hlt).1).2).1
    exact lt_max_of_lt_left (lt_max_of_lt_right ((Nat.lt_add_of_pos_right (interval ‹_›)).trans_le passed))
  · have passed := (fullMs_reached le_rfl (max_lt_iff.mp hlt).1).1
    exact lt_max_of_lt_left ((Nat.lt_add_of_pos_right h1).trans_le passed)

/-- `userTimeoutDeadline` strictly below `seq.FAR` implies full activity and strict progress. -/
theorem userTimeoutDeadline_lt_far {B E : Type} (row' : conn.Conn B E)
    (hlt : userTimeoutDeadline row' < seq.FAR.val)
    (hft' : HasFourTuple row'.state)
    (hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val) :
    row'.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row'.state ∧
    ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
       row'.send.una ≠ row'.send.iss) ∧
    (TcpEffect.undelivered row' = true ∨
     (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val)) ∧
    min (min row'.retrans.retry_since.val row'.retrans.probe_since.val) row'.keep_alive_from.val <
      userTimeoutDeadline row' := by
  have since := TcpEffect.le_undeliveredSince row'
  change min row'.retrans.retry_since.val row'.retrans.probe_since.val ≤ _ at since
  unfold userTimeoutDeadline at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hc1 hc2 hc3 hho hz hleft hc4
  · exact absurd hlt (Nat.lt_irrefl _)
  · exact absurd hlt (Nat.lt_irrefl _)
  · exact absurd hlt (Nat.lt_irrefl _)
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    exact ⟨hut_ne, hft', hnot_zwp, Or.inl hc3, by omega⟩
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    have hle := Nat.le_max_left (min (row'.retrans.retry_since.val + row'.user_timeout_ms.val) seq.FAR.val)
      row'.incarnation.timers.retransmit.val
    exact ⟨hut_ne, hft', hnot_zwp, Or.inl hc3, by omega⟩
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    exact ⟨hut_ne, hft', hnot_zwp, Or.inl hc3, by omega⟩
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    have afterProbe := (max_lt_iff.mp hlt).2
    unfold TcpEffect.fullMs at afterProbe
    refine ⟨hut_ne, hft', hnot_zwp, Or.inr hc4, lt_max_of_lt_right ?_⟩
    unfold TcpEffect.fullMs
    omega
  · exact absurd hlt (Nat.lt_irrefl _)

theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none ∧ (sndState a p).synAcked = false := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton init e ih =>
    unfold sndState
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hinit : ourSyns init = [] := by
      cases e with
      | sent t =>
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at h
        cases hsyn : t.seg.isSyn <;> simp [hsyn] at h; exact h
      | _ =>
        simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          Event.tx?, List.append_nil] at h
        exact h
    obtain ⟨hi, hsa⟩ := ih hinit
    change (sndStep a (sndState a init) (init, e)).iss = none ∧
      (sndStep a (sndState a init) (init, e)).synAcked = false
    cases e with
    | sent t =>
      have hnsyn : t.seg.isSyn = false := by
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at h
        cases hsyn : t.seg.isSyn <;> simp [hsyn] at h; rfl
      unfold sndStep
      dsimp only
      split
      · exact ⟨hi, hsa⟩
      · simp [hi, hnsyn, hsa]
    | received r =>
      unfold sndStep
      dsimp only
      simp [hi, hsa]
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      exact ⟨hi, hsa⟩

/-- `owedStep` on `.sent` never creates an owed reply from an empty list. -/
theorem owedReplies_ne_nil_of_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hne : owedReplies a (p ++ [.sent tx]) ≠ []) :
    owedReplies a p ≠ [] := by
  rw [TcpLayerTopTimersSendRfc.owedReplies_snoc_sent] at hne
  intro h0
  rw [h0] at hne
  unfold TcpProtoSpec.owedStep at hne
  dsimp only at hne
  split at hne <;> simp [removeAnsweredRst] at hne

end PostSlot

end TcpLayerTopTimersRowEmitResidual
