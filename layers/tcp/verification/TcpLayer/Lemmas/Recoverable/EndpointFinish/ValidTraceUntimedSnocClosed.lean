import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section EndpointFinish
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem ackDeferredBelow_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat} {r : Rx}
    (h : HostCalls.AckDeferredBelow l nm r) :
    HostCalls.AckDeferredBelow (l ++ extra) nm r := by
  obtain ⟨t_def, hmem, h1, h2⟩ := h
  exact ⟨t_def, List.mem_append_left _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (h : HostCalls.AckDeadlinesOkCalls l nm a p) :
    HostCalls.AckDeadlinesOkCalls (l ++ extra) nm a p := by
  intro i j r hij hi hna hge
  rcases h i j r hij hi hna hge with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (ackDeferredBelow_append_right h2)

theorem finishedAckOkCalls_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (h : HostCalls.FinishedAckOkCalls l nm a p) :
    HostCalls.FinishedAckOkCalls (l ++ extra) nm a p := by
  intro i r hi hna
  rcases h i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | ⟨k, e, hik, hk, htime, hend⟩
  · exact Or.inl ⟨k, tx, hik, hk, htime.imp id ackDeferredBelow_append_right, hacks⟩
  · exact Or.inr ⟨k, e, hik, hk, htime.imp id ackDeferredBelow_append_right, hend⟩

/-- Appending `.closed t cause` preserves `ValidTraceUntimed` for ANY `CloseCause`
satisfying `CloseOk` (and `EventOk`'s forced-close checks). -/
theorem validTraceUntimed_snoc_closed (net : Network) (a : Agreed) (p : List Event)
    (t : Nat) (cause : CloseCause)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hpa : pendingAbort a p = true → cause = .abort)
    (hla : lastAck a p = true → ourFinAcked a p = true → cause = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → cause = .timeWaitDone)
    (hclose : CloseOk a p t cause) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t cause]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t cause) hTimes ht
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.closed t cause]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t cause t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_closed] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t cause]).take n = p ++ [Event.closed t cause] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_closed _ _ p t cause a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => ⟨t, by rw [hpa h]⟩,
        fun h1 h2 => ⟨t, by rw [hla h1 h2]⟩,
        fun h1 h2 => ⟨t, by rw [htw h1 h2]⟩,
        hclose⟩

theorem ackDeadlinesOkCalls_and_finishedAck_snoc_closed
    {l : List (HostCalls.CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {t : Nat} {cause : CloseCause}
    (hackd : HostCalls.AckDeadlinesOkCalls l nm a p)
    (hno_missed : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      (∃ k tx, i < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) :
    HostCalls.AckDeadlinesOkCalls l nm a (p ++ [.closed t cause]) ∧
    HostCalls.FinishedAckOkCalls l nm a (p ++ [.closed t cause]) := by
  constructor
  · intro i j r hij hi hna ⟨e, hj, hle⟩
    have hjlt : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    have hilt : i < p.length := by omega
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    by_cases hjeq : j = p.length
    · subst hjeq
      have he' : e = .closed t cause := Option.some.inj (by simpa using hj.symm)
      subst he'
      rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · rcases htime with hkt | hdef
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact Or.inl ⟨k, tx, hik, hklt, by rwa [getElem?_snoc_lt hklt], hkt,
            by rwa [take_snoc_le p _ (by omega)]⟩
        · exact Or.inr hdef
      · exact False.elim (by simp [Event.time] at hle; omega)
      · exact Or.inr hdef
    · have hj' : j < p.length := by omega
      rw [getElem?_snoc_lt hj'] at hj
      rcases hackd i j r hij hi hna ⟨e, hj, hle⟩ with ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hkt,
          by rwa [take_snoc_le p _ (by omega)]⟩
      · exact Or.inr hdef
  · intro i r hi hna
    have hilt := lt_of_getElem?_snoc_ne hi (by simp)
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [getElem?_snoc_lt hklt], htime,
        by rwa [take_snoc_le p _ (by omega)]⟩
    · refine Or.inr ⟨p.length, .closed t cause, hilt, by simp, Or.inl hlt_t, ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact ended_snoc_closed p t cause
    · refine Or.inr ⟨p.length, .closed t cause, hilt, by simp, Or.inr hdef, ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact ended_snoc_closed p t cause

end EndpointFinish
end TcpLayerTopRecoverable
