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

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTick

variable {Message : Type}

/-! # Frozen RFC trace and host-log snoc preservation for `.timerExpired` and `.negativeAdvice`

Pure `TcpProtoSpec` / `HostForm` snoc preservation and observer lemmas for
retransmission/idle timer expiry (`.timerExpired t`) and R1 negative advice
(`.negativeAdvice t`):
* `endpointTraceUntimed_snoc_timerExpired` (all 44 conjuncts, parameterized by
  `NoPendingEndpointObligations`, timestamp monotonicity, and the single new
  `EceTimerOk` lower bound at `k = tr.length`)
* `endpointTraceUntimed_snoc_negativeAdvice` (all 44 conjuncts, zero extra
  side conditions beyond `NoPendingEndpointObligations` and monotonicity)
* `recReads_snoc_last_timerExpired`, `hostReads_snoc_conn_timerExpired`
* `recReads_snoc_last_negativeAdvice`, `hostReads_snoc_conn_negativeAdvice`
* Pure observer snoc lemmas (`proj`, `dupAcks`, `inRecovery`, `lossEpisode`,
  `rtoRecoveryPoint`, `sackedBlocksSinceRto`, `congestionNow`, `sentNew`,
  `written`, `receivedStream`, `lastReductionOffset`, `reducedThisWindow`,
  settings observers, and `connectionLive`).
-/

/-! ## Unified predicate `IsTimerOrAdvice` -/

/-- Auxiliary timer and advice records leave the wire log and last call unchanged. -/
def IsTimerOrAdvice (e : Entry Message) : Prop :=
  (∃ t, e = .timerExpired t) ∨ (∃ t, e = .negativeAdvice t) ∨
    (∃ t, e = .ecnHoldReleased t) ∨ (∃ t, e = .probeExpired t)

theorem isTimerOrAdvice_event?_none {e : Entry Message} (he : IsTimerOrAdvice e) :
    e.event? = none := by
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem isTimerOrAdvice_isReaction_false {e : Entry Message} (he : IsTimerOrAdvice e) :
    e.isReaction = false := by
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem ta_ne_sent {e : Entry Message} (he : IsTimerOrAdvice e) (s : Tx) (n : SendMore) :
    e ≠ .sent s n := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_received {e : Entry Message} (he : IsTimerOrAdvice e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_rtt {e : Entry Message} (he : IsTimerOrAdvice e) (t' r : Nat) :
    e ≠ .rtt t' r := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_wire {e : Entry Message} (he : IsTimerOrAdvice e) (ev : Event) :
    e ≠ .wire ev := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_cong {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (c : CongestionVars) :
    e ≠ .congestion t' c := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_report {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (r : Report) :
    e ≠ .report t' r := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_icmp {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t' ic := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_user {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (c : UserCall) :
    e ≠ .user t' c := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
theorem ta_ne_loss {e : Entry Message} (he : IsTimerOrAdvice e) (t' : Nat) (y : UInt32) :
    e ≠ .lossDetected t' y := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h

theorem congestionNow_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    congestionNow (tr ++ [e]) = congestionNow tr := by
  unfold congestionNow
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

end TcpLayerTopDataRfcTick
