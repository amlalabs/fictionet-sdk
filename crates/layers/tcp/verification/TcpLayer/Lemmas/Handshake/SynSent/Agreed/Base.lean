import TcpProtoSpec.ResetProgress
import RfcFormTcpCalls

import RfcFormTcpCalls.Bridge
/-! # Phase 1 (`Handshake`), SYN-SENT: the agreed values do not matter before a segment is processed

A connection's `Agreed` (send MSS, window shifts, timestamps) is fixed by the
SYN exchange (RFC 9293 §3.10.7.3, RFC 7323 §2.2-§3.2). An active OPEN starts
its log before any peer SYN, with a placeholder `Agreed`; when the SYN,ACK (or
a crossing SYN) is processed the log has to be read with the values that
exchange fixes. This module starts the proof that every rule of the log reads
the same for any two `Agreed` values while no received segment was processed
(`NoProc`), which is the case for every log before the peer's SYN is processed
(RFC 9293 §3.10.7.3: in SYN-SENT only a SYN is processed).

* `NoProc`, closed under taking a prefix.
* `sndState_agreed_noProc`: the whole send state, not only its core.
* `peerSyn_none_of_noProc`, `receiveState_none_of_noProc`.
* `sendMssNow`, `rcvShiftNow`, `sndShiftNow`, `tsOkNow`, `AgreedOk` under `NoProc`.
-/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedBase

/-- No received segment of the log was processed. -/
def NoProc (p : List Event) : Prop := ∀ r ∈ rxs p, r.d.action ≠ .process

theorem rxs_append' (xs ys : List Event) : rxs (xs ++ ys) = rxs xs ++ rxs ys := by
  unfold rxs; rw [List.filterMap_append]

theorem noProc_append_left {p q : List Event} (h : NoProc (p ++ q)) : NoProc p :=
  fun r hr => h r (by rw [rxs_append']; exact List.mem_append_left _ hr)

theorem noProc_snoc_received {p : List Event} {x : Rx} (h : NoProc (p ++ [.received x])) :
    x.d.action ≠ .process :=
  h x (by rw [rxs_append']; simp [rxs, Event.rx?])

theorem sndState_agreed_noProc (a a' : Agreed) :
    ∀ (p : List Event), NoProc p → sndState a p = sndState a' p := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (noProc_append_left hnp)
    unfold sndState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
    cases e with
    | received x =>
      have hne := noProc_snoc_received hnp
      have hb : (x.d.action == .process) = false := beq_false_of_ne hne
      simp [sndStep, hb]
    | sent t => simp only [sndStep]
    | closed _ _ => simp only [sndStep]
    | cwndReduced _ => simp only [sndStep]
    | pathMtuReduced _ _ => simp only [sndStep]
    | pathMtuConfirmed _ _ => simp only [sndStep]
    | pathProbeRequested _ _ _ => simp only [sndStep]
    | closeRequested _ => simp only [sndStep]

/-- With no segment processed, our SYN is not acknowledged. -/
theorem synAcked_noProc (a : Agreed) :
    ∀ (p : List Event), NoProc p → (sndState a p).synAcked = false := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (noProc_append_left hnp)
    unfold sndState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e
    case received x =>
      have hb : (x.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received hnp)
      simp [sndStep, hb, ih']
    case sent t =>
      simp only [sndStep]
      repeat' split
      all_goals simp [ih']
    all_goals (simp only [sndStep]; exact ih')

/-- The ACK check's reach reads the send state only while no segment is processed. -/
theorem ackReach_agreed_noProc (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) : ackReach cfg a p = ackReach cfg a' p := by
  unfold ackReach
  simp only [sndState_agreed_noProc a a' p h, synAcked_noProc a' p h, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- The zero-window regime reads the send state only. -/
theorem zeroWindowRegime_agreed_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    zeroWindowRegime a p = zeroWindowRegime a' p := by
  simp only [zeroWindowRegime, adoptedZero, effectiveWindow, sndState_agreed_noProc a a' p h]

theorem peerSyn_none_of_noProc {p : List Event} (h : NoProc p) : peerSyn p = none := by
  unfold peerSyn
  rw [List.find?_eq_none]
  intro r hr hsyn
  simp only [Bool.and_eq_true, beq_iff_eq] at hsyn
  exact h r hr hsyn.2

theorem handshakeSeen_false_of_noProc {p : List Event} (h : NoProc p) : handshakeSeen p = false := by
  unfold handshakeSeen; simp [peerSyn_none_of_noProc h]

theorem taken_false_of_ne {x : Rx} (hne : x.d.action ≠ .process) : x.taken = false := by
  unfold Rx.taken; simp [beq_false_of_ne hne]

theorem receiveState_none_of_noProc (a : Agreed) :
    ∀ (p : List Event), NoProc p → receiveState a p = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (noProc_append_left hnp)
    unfold receiveState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
    cases e with
    | received x =>
      simp [receiveStep, receiveArrival, taken_false_of_ne (noProc_snoc_received hnp)]
    | sent t => simp [receiveStep]
    | _ => simp [receiveStep]

theorem sendMssNow_noProc (v : IpVersion) (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sendMssNow v a p = sendMssNow v a' p := by
  unfold sendMssNow; simp [peerSyn_none_of_noProc h]

theorem rcvShiftNow_noProc (a : Agreed) {p : List Event} (h : NoProc p) : rcvShiftNow a p = 0 := by
  unfold rcvShiftNow; simp [handshakeSeen_false_of_noProc h]

theorem sndShiftNow_noProc (a : Agreed) {p : List Event} (h : NoProc p) : sndShiftNow a p = 0 := by
  unfold sndShiftNow; simp [handshakeSeen_false_of_noProc h]

theorem tsOkNow_noProc (a : Agreed) {p : List Event} (h : NoProc p) : tsOkNow a p = false := by
  unfold tsOkNow; simp [handshakeSeen_false_of_noProc h]

theorem agreedOk_noProc (v : IpVersion) (r : Nat) (a : Agreed) {p : List Event} (h : NoProc p) :
    AgreedOk v r p a := by
  unfold AgreedOk
  refine ⟨fun ps hps => (by rw [peerSyn_none_of_noProc h] at hps; cases hps), fun hs => ?_⟩
  rw [handshakeSeen_false_of_noProc h] at hs; cases hs

end TcpLayerTopHandshakeSynSentAgreedBase
