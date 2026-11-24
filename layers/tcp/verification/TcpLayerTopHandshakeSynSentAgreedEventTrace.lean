import TcpLayerTopHandshakeSynSentAgreedEventRecv
import TcpLayerTopHandshakeSynSentAgreedEventSend
import RfcFormTcp

/-! # Phase 1 (`Handshake`), SYN-SENT: `EventOk` and `ValidTraceUntimed` before a segment is processed

An active OPEN starts its log before any peer SYN, with a placeholder
`Agreed`; when the peer's SYN is processed (RFC 9293 §3.10.7.3) the log is
read with the values that exchange fixes (RFC 9293 §3.7.1, RFC 7323 §2.2,
§3.2). This module shows the log read so far stays correct under the new
values: every per-entry rule (`EventOk`), the ACK count (`AckCountOk`,
RFC 5681 §4.2) and so the untimed log rules (`ValidTraceUntimed`) hold for
any `Agreed` once they hold for one, as long as no received segment of the
log was processed (`NoProc`).
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedEventCommon
open TcpLayerTopHandshakeSynSentAgreedEventRecv TcpLayerTopHandshakeSynSentAgreedEventSend

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedEventTrace

theorem closeOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (t : Nat)
    (c : CloseCause) : CloseOk a p t c = CloseOk a' p t c := by
  cases c <;> simp only [CloseOk, abortMayRst_false a h, abortMayRst_false a' h,
    pendingAbort_agreed a a' h, timeWait_false a h, timeWait_false a' h,
    lastAck_false a h, lastAck_false a' h, ourFinAcked_agreed a a' h,
    twAnchor_agreed a a' h, phase_agreed a a' h]

/-- One entry's rules, read with any `Agreed`, when no received segment up to
and including it was processed. -/
theorem eventOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed)
    {pe : List Event × Event} (hpe : NoProc (pe.1 ++ [pe.2])) (hok : EventOk net cfg a pe) :
    EventOk net cfg a' pe := by
  obtain ⟨p, e⟩ := pe
  dsimp only at hpe hok ⊢
  have h := noProc_append_left hpe
  obtain ⟨_, hend, hawait, hpend, hlast, htw, hev⟩ := hok
  refine ⟨agreedOk_noProc net.version cfg.rcvShiftWanted a' hpe, hend, hawait, ?_, ?_, ?_, ?_⟩
  · rw [← pendingAbort_agreed a a' h]; exact hpend
  · rw [lastAck_false a' h]; intro hf; cases hf
  · rw [timeWait_false a' h]; intro hf; cases hf
  · cases e with
    | sent x => exact sendOk_agreed net cfg a a' hpe hev
    | received x => exact cast (recvOk_agreed net cfg a a' hpe) hev
    | cwndReduced _ => exact hev
    | closeRequested _ => exact hev
    | pathMtuReduced _ _ => exact hev
    | pathMtuConfirmed _ _ => exact hev
    | pathProbeRequested _ seq n =>
      obtain ⟨h1, h2, h3, h4⟩ := hev
      exact ⟨by rw [← sndState_agreed_noProc a a' p h]; exact h1, h2, h3, h4⟩
    | closed t c => exact cast (closeOk_agreed a a' h t c) hev

/-- RFC 5681 §4.2's ACK count, read with any `Agreed`, on a log where no
received segment was processed. -/
theorem ackCountOk_agreed (a a' : Agreed) {tr : List Event} (h : NoProc tr)
    (hok : AckCountOk a tr) : AckCountOk a' tr := by
  obtain ⟨h1, h2⟩ := hok
  refine ⟨fun n => ?_, fun pe hm => ?_⟩
  · rw [← acksSpent_agreed a a' (noProc_take h n)]; exact h1 n
  · have hp := noProc_fst_of_mem_withPrefix h hm
    have h2' := h2 pe hm
    obtain ⟨p, e⟩ := pe
    cases e with
    | sent t =>
      simp only [bareAck_agreed a a' hp, windowUpdate_agreed a a' hp,
        ackAllowance_agreed a a' hp] at h2'
      exact h2'
    | _ => trivial

/-- The untimed log rules (`ValidTraceUntimed`) of a log where no received
segment was processed hold for any `Agreed` once they hold for one. -/
theorem validTraceUntimed_agreed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (a a' : Agreed) {tr : List Event}
    (h : NoProc tr) (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr) :
    ValidTraceUntimed cfgOf secret net tolPpm a' tr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hv
  refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8, h9, ackCountOk_agreed a a' h h10,
    fun pe hm => eventOk_agreed net (cfgOf secret) a a' (noProc_of_mem_withPrefix h hm) (h11 pe hm)⟩
  intro cap hcap
  rw [← sndState_agreed_noProc a a' tr h]
  exact h4 cap hcap

end TcpLayerTopHandshakeSynSentAgreedEventTrace
