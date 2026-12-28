import TcpLayer.Inv.TopInv.RowDefs.WindowProbeExpired
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Rfc
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # What the timers of a tick leave in the log

The entries they log (`TimerOnly`) are no segment and no call and add nothing to the protocol log. After them the
same text and FIN wait for a closed window, its probes are answered as before, and a user timeout that had not run
out has not run out. -/

open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx userTimeoutExpiredAt_snoc_nonTxRx windowWaits_snoc_nonTxRx
  windowProbesAnswered_snoc_nonTxRx)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {M : Type}

/-- An entry of a timer that runs out: the expiry, the advice to IP and the report. -/
def TimerOnly : Entry M → Prop
  | .timerExpired _ | .ecnHoldReleased _ | .probeExpired _ | .negativeAdvice _ | .report _ _ => True
  | _ => False

theorem TimerOnly.nonWire {e : Entry M} (timer : TimerOnly e) : IsNonWireTxRx e := by
  cases e <;> simp_all [TimerOnly, IsNonWireTxRx]

theorem timerOnly_of_mem {t : Nat} {advice report : Bool} {e : Entry M}
    (member : e ∈ probeEntries t advice report) : TimerOnly e := by
  have cases_ : e = .probeExpired t ∨ e = .negativeAdvice t ∨
      e = .report t .excessiveRetransmission := by
    cases advice <;> cases report <;> simp [expiryEntries] at member <;> tauto
  rcases cases_ with rfl | rfl | rfl <;> trivial

section append
variable (a : Agreed) (tr : List (Entry M)) (es : List (Entry M)) (timers : ∀ e ∈ es, TimerOnly e)
include timers

theorem proj_append_timerOnly : proj (tr ++ es) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append, show proj es = [] from List.filterMap_eq_nil_iff.mpr fun e member => ?_,
    List.append_nil]
  have timer := timers e member
  cases e <;> first | rfl | exact timer.elim

theorem windowWaits_append_timerOnly : windowWaits a (tr ++ es) = windowWaits a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton init e ih =>
    have timer := timers e (by simp)
    rw [← List.append_assoc, windowWaits_snoc_nonTxRx a _ e timer.nonWire (by rintro _ _ _ _ rfl; exact timer)
      (by rintro _ rfl; exact timer), ih fun e' he => timers e' (by simp [he])]

theorem probePutOff_append_timerOnly : probePutOff a (tr ++ es) = probePutOff a tr := by
  have origin : deferredRtoOrigin a (tr ++ es) = deferredRtoOrigin a tr := by
    induction es using List.reverseRecOn with
    | nil => rw [List.append_nil]
    | append_singleton init e ih =>
      have timer := timers e (by simp)
      rw [← List.append_assoc, TcpLayerTopTimersTickCloseR2Rfc.deferredRtoOrigin_snoc_metadata a _ e timer.nonWire
        (by rintro _ _ _ rfl; exact timer) (by rintro _ _ rfl; exact timer),
        ih fun e' he => timers e' (by simp [he])]
  rw [probePutOff, probePutOff, windowWaits_append_timerOnly a tr es timers, origin]

theorem windowProbesAnswered_append_timerOnly :
    windowProbesAnswered a (tr ++ es) = windowProbesAnswered a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton init e ih =>
    have timer := timers e (by simp)
    have before : ∀ e' ∈ init, TimerOnly e' := fun e' he => timers e' (by simp [he])
    rw [← List.append_assoc, windowProbesAnswered_snoc_nonTxRx a _ e timer.nonWire (by rintro _ _ _ rfl; exact timer)
      (by rw [List.append_assoc, windowWaits_append_timerOnly a tr _ timers, windowWaits_append_timerOnly a tr _ before]),
      ih before]

/-- An expiry counts for the user timeout only on a connection that goes back to LISTEN. -/
theorem userTimeoutExpiredAt_append_timerOnly (t : Nat)
    (counts : relistens a (proj tr) = false ∨ ∀ e ∈ es, ∀ t', e ≠ .timerExpired t')
    (runs : userTimeoutExpiredAt a tr t = false) : userTimeoutExpiredAt a (tr ++ es) t = false := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton init e ih =>
    have timer := timers e (by simp)
    have before : ∀ e' ∈ init, TimerOnly e' := fun e' he => timers e' (by simp [he])
    rw [← List.append_assoc]
    refine userTimeoutExpiredAt_snoc_nonTxRx a _ e t timer.nonWire (by rintro _ _ _ rfl; exact timer)
      (TcpLayerTopTimersTickCloseR2Rfc.deferredRtoOrigin_snoc_metadata a _ e timer.nonWire
        (by rintro _ _ _ rfl; exact timer) (by rintro _ _ rfl; exact timer))
      (by rw [List.append_assoc, proj_append_timerOnly tr _ timers, proj_append_timerOnly tr _ before]) ?_
      (by rintro _ _ rfl; exact timer)
      (by rw [List.append_assoc, windowWaits_append_timerOnly a tr _ timers, windowWaits_append_timerOnly a tr _ before])
      (ih before (counts.imp_right fun others e' he => others e' (by simp [he])))
    rw [proj_append_timerOnly tr _ before]
    exact counts.imp_right fun others => others e (by simp)

end append

end TcpLayerTopTimersTickProbe
