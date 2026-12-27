import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed

/-! # TcpLayerTopCloseArriveTwRfc: AckDeadlinesOkCalls and the FIN after a TIME-WAIT stay or reset -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseArriveRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

theorem ack_and_fin_snoc_tw_stay {Message : Type}
    {l es : List (CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {x : Rx} {t : Nat}
    (hack : AckDeadlinesOkCalls l nm a p)
    (hlive : ∀ idx rx, p[idx]? = some (Event.received rx) →
      needsAck a (p.take idx) rx = true →
      (∃ k tx, idx < k ∧ p[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx) ∧
        acksRx a (p.take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx)
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true)
    (hxt : x.t = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    (∀ idx rx, (p ++ [Event.received x])[idx]? = some (Event.received rx) →
      needsAck a ((p ++ [Event.received x]).take idx) rx = true →
      (∃ k tx, idx < k ∧ (p ++ [Event.received x])[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) nm rx) ∧
        acksRx a ((p ++ [Event.received x]).take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) nm rx) := by
  constructor
  · intro i j rx hij hri hna hej
    have hilt : i < p.length := by
      have hi_le : i < p.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hri).1; simp at this; omega
      by_cases hieq : i = p.length
      · subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq, Event.received.injEq] at hri
        subst hri
        rw [List.take_append_of_le_length (le_refl _), List.take_length,
          needsAck_tw_false hrs hdone] at hna
        cases hna
      · omega
    rw [List.getElem?_append_left hilt] at hri
    rw [List.take_append_of_le_length (le_of_lt hilt)] at hna ⊢
    by_cases hjlt : j < p.length
    · rcases hej with ⟨ev, hev, hle⟩
      rw [List.getElem?_append_left hjlt] at hev
      rcases hack i j rx hij hri hna ⟨ev, hev, hle⟩ with ⟨k, tx, hik, hkj, hk, htm, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [List.getElem?_append_left (by omega)], htm, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · rcases hej with ⟨ev, hev, hle⟩
      have hjeq : j = p.length := by
        have := (List.getElem?_eq_some_iff.mp hev).1; simp at this; omega
      subst hjeq
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hev
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hev
      subst hev
      have hle' : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle
      rcases hlive i rx hri hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt_t | hdef
      · have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
        rcases htm with hlt_tx | hdef
        · exact Or.inl ⟨k, tx, hik, hklt, by rwa [List.getElem?_append_left hklt], hlt_tx, hacks⟩
        · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
      · omega
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
  · intro idx rx hri hna
    have hilt : idx < p.length := by
      have hi_le : idx < p.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hri).1; simp at this; omega
      by_cases hieq : idx = p.length
      · subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq, Event.received.injEq] at hri
        subst hri
        rw [List.take_append_of_le_length (le_refl _), List.take_length,
          needsAck_tw_false hrs hdone] at hna
        cases hna
      · omega
    rw [List.getElem?_append_left hilt] at hri
    rw [List.take_append_of_le_length (le_of_lt hilt)] at hna ⊢
    rcases hlive idx rx hri hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [List.getElem?_append_left hklt],
        htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr (Or.inl hlt_t)
    · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))

theorem ack_and_fin_snoc_tw_reset {Message : Type}
    {l es : List (CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {x : Rx} {t : Nat}
    (hack : AckDeadlinesOkCalls l nm a p)
    (hlive : ∀ idx rx, p[idx]? = some (Event.received rx) →
      needsAck a (p.take idx) rx = true →
      (∃ k tx, idx < k ∧ p[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx) ∧
        acksRx a (p.take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx)
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true)
    (hxt : x.t = t) (hend : ended (p ++ [Event.received x]) = true) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    FinishedAckOkCalls (l ++ es) nm a (p ++ [Event.received x]) := by
  have h1 := (ack_and_fin_snoc_tw_stay (es := es) (x := x) hack hlive hrs hdone hxt).1
  refine ⟨h1, fun idx rx hri hna => ?_⟩
  have hilt : idx < p.length := by
    have hi_le : idx < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hri).1; simp at this; omega
    by_cases hieq : idx = p.length
    · subst hieq
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Event.received.injEq] at hri
      subst hri
      rw [List.take_append_of_le_length (le_refl _), List.take_length,
        needsAck_tw_false hrs hdone] at hna
      cases hna
    · omega
  rw [List.getElem?_append_left hilt] at hri
  rw [List.take_append_of_le_length (le_of_lt hilt)] at hna ⊢
  rcases hlive idx rx hri hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
  · have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
    exact Or.inl ⟨k, tx, hik, by rwa [List.getElem?_append_left hklt],
      htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
  · right
    refine ⟨p.length, Event.received x, hilt, by simp, Or.inl ?_, ?_⟩
    · rw [Event.time, hxt]; exact hlt_t
    · rw [List.take_of_length_le (by simp)]; exact hend
  · right
    refine ⟨p.length, Event.received x, hilt, by simp,
      Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef), ?_⟩
    rw [List.take_of_length_le (by simp)]; exact hend

end TcpLayerTopCloseArriveTwRfc
