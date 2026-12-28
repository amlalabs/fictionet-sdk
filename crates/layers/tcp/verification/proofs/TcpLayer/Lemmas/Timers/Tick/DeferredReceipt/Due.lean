import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape

/-! # R1 and R2 at an expiry of the retransmission timer, as the probes' timeout reads them -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv (expiryEntries)
open TcpLayerRetransmitTimeout (firstR1 r1Reached r2Due since)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (r1Reached_clear r2Due_clear)
open TcpLayerTopTimersTickRtoShape (RtoR1Due RtoR2Hit)

set_option autoImplicit false

namespace TcpLayerTopTimersTickDeferredReceipt

variable {B E M : Type}

theorem r2Due_iff (row : conn.Conn B E) (now : U64) :
    ∃ el, seq.sub0 now (since row) = ok el ∧ (r2Due row el = true ↔ RtoR2Hit row now) :=
  ⟨_, TcpEffect.sub0_eq _ _, r2Due_clear row now _ (TcpEffect.sub0_val (TcpEffect.sub0_eq _ _))⟩

/-- The endpoint entries logged by `backoff_waiting_first` on a waiting deferred handoff:
`.timerExpired now.val`, plus `.negativeAdvice now.val` when `RtoR1Due`, plus
`.report now.val .excessiveRetransmission` when R1 is newly crossed with reports on. -/
noncomputable def waitingBackoffEntries (row : conn.Conn B E) (now : U64) : List (Entry M) :=
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  rtoBackoffEntries now.val none false na rep

theorem waitingBackoffEntries_eq (row : conn.Conn B E) (now : U64) :
    (waitingBackoffEntries row now : List (Entry M)) = expiryEntries (.timerExpired now.val) now.val (r1Reached row)
      (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row) := by
  have due : @decide (RtoR1Due row now) (Classical.propDecidable _) = r1Reached row := by
    rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact (r1Reached_clear row).symm
  unfold waitingBackoffEntries firstR1 TcpLayerRetransmitTimeout.reportsOn
  rw [due]
  cases row.settings.reports <;> rfl

end TcpLayerTopTimersTickDeferredReceipt
