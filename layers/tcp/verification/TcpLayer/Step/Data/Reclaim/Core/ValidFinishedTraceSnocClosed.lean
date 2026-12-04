import TcpProtoSpec.ResetProgress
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
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataReclaimCore

/-! ## `AckDeadlinesOk` and `ValidTrace` preservation for non-arrival events at time `t` -/

/-- Appending any non-`received` event at time `t` preserves `AckDeadlinesOk`
whenever every unacked past arrival still has `t < rx.t + ackDelayMs`. -/
theorem ackDeadlinesOk_snoc_noRx_lt {e : Event} (he : e.rx? = none) (a : Agreed) (p : List Event)
    (hdead : AckDeadlinesOk a p)
    (hfresh : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      r.t + ackDelayMs ≤ e.time →
      ∃ k tx, i < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) :
    AckDeadlinesOk a (p ++ [e]) := by
  intro i j r hij hi hn ⟨x, hx, hlate⟩
  have hilen : i < p.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp only [List.length_append, List.length_singleton] at this
    rcases Nat.lt_or_ge i p.length with h' | h'
    · exact h'
    · exfalso
      have hi' : i = p.length := by omega
      subst hi'
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [Event.rx?] at he
  have hi' : p[i]? = some (.received r) := by rwa [List.getElem?_append_left hilen] at hi
  have htake : (p ++ [e]).take i = p.take i := List.take_append_of_le_length (Nat.le_of_lt hilen)
  rw [htake] at hn ⊢
  rcases Nat.lt_or_ge j p.length with hj | hj
  · rw [List.getElem?_append_left hj] at hx
    obtain ⟨k, tx, hik, hkj, hk, htime, hacks⟩ := hdead i j r hij hi' hn ⟨x, hx, hlate⟩
    exact ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, htime, hacks⟩
  · have hjl : j = p.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst hjl
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hx
    subst hx
    obtain ⟨k, tx, hik, hkl, hk, htime, hacks⟩ := hfresh i r hi' hn hlate
    exact ⟨k, tx, hik, hkl, by rw [List.getElem?_append_left hkl]; exact hk, htime, hacks⟩

theorem validFinishedTrace_snoc_closed {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat} {c : CloseCause}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hdead : AckDeadlinesOk a p)
    (hend : ended p = false)
    (haw : awaitingRstClose p = false)
    (hpa : pendingAbort a p = true → c = .abort)
    (hla : lastAck a p = true → ourFinAcked a p = true → c = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → c = .timeWaitDone)
    (hclose : CloseOk a p t c)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ t)
    (hfresh : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      r.t + ackDelayMs ≤ t →
      ∃ k tx, i < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) :
    ValidFinishedTrace cfgOf secret net tolPpm a (p ++ [.closed t c]) := by
  have hv_u := validTraceUntimed_snoc_closed hv hend haw hpa hla htw hclose htime
  have hdead' := ackDeadlinesOk_snoc_noRx_lt (e := .closed t c) rfl a p hdead hfresh
  have hvalid : ValidTrace cfgOf secret net tolPpm a (p ++ [.closed t c]) :=
    ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, hv_u.2.2.2.1, hv_u.2.2.2.2.1, hv_u.2.2.2.2.2.1,
     hv_u.2.2.2.2.2.2.1, hv_u.2.2.2.2.2.2.2.1, hv_u.2.2.2.2.2.2.2.2.1, hdead',
     hv_u.2.2.2.2.2.2.2.2.2.1, hv_u.2.2.2.2.2.2.2.2.2.2⟩
  have hend' : ended (p ++ [.closed t c]) = true := by
    rw [ended_append]; simp
  refine ⟨hvalid, ?_, ?_, ?_, fun _ => hend'⟩
  · rw [owedReplies_append]; rfl
  · simp [pendingAbort]
  · intro i r hi hn
    have hlti : i < p.length := by
      have h1 := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at h1
      by_contra hge
      have heq : i = p.length := by omega
      subst heq; simp at hi
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
    by_cases hle : r.t + ackDelayMs ≤ t
    · obtain ⟨k, tx, hik, hkl, hk, htk, hacks⟩ := hfresh i r hi hn hle
      exact Or.inl ⟨k, tx, hik, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
    · refine Or.inr ⟨p.length, .closed t c, hlti, ?_, by simp [Event.time]; omega, ?_⟩
      · simp
      · have hlen : (p ++ [Event.closed t c]).length = p.length + 1 := by simp
        rw [List.take_of_length_le (by omega)]
        exact hend'

#print axioms ackDeadlinesOk_snoc_noRx_lt
#print axioms validFinishedTrace_snoc_closed

end TcpLayerTopDataReclaimCore
