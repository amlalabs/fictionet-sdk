import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Timers.ExpiryInTime
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # An entry that neither sends nor counts leaves a timeout in time -/

open TcpProtoSpec
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

set_option autoImplicit false

namespace TcpLayerExpiryInTime

theorem ExpiryInTime.snoc {p : RtoProfile} {a : Agreed} {M : Type} {tr : List (Entry M)} {e : Entry M} {t : Nat}
    (old : ExpiryInTime p a tr t) (quiet : IsNonWireTxRx e) (same : proj (tr ++ [e]) = proj tr)
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (noExpiry : ∀ t, e ≠ .timerExpired t) (noSample : ∀ t r, e ≠ .rtt t r) : ExpiryInTime p a (tr ++ [e]) t := by
  have position : earliestRtoPosition a (tr ++ [e]) = earliestRtoPosition a tr := by
    unfold earliestRtoPosition
    rw [same, origin]
  refine ⟨fun y t0 r0 first last => old.1 y t0 r0 (by rwa [same] at first) ?_,
    fun y since acked open_ first began => ?_⟩
  · rwa [TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt p a tr e y
      (by cases e <;> first | trivial | exact quiet.1 _ _ rfl | exact noSample _ _ rfl)
      (by cases e <;> first | trivial | exact absurd rfl (quiet.2.1 _ _))] at last
  · rw [same] at acked open_
    rw [position] at first
    have clock : rtoStallSince a (tr ++ [e]) y = rtoStallSince a tr y := by
      rw [rtoStallSince, rtoStallSince, same, ite_eq_right (by simp [open_]), ite_eq_right (by simp [open_])]
      cases sent : earliestOutstanding a (proj tr) with
      | some z =>
        obtain rfl : z = y := by simpa [earliestRtoPosition, sent] using first
        rw [ordinaryRtoStallSince, ordinaryRtoStallSince, origin,
          TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a tr e z quiet
            (TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding sent)]
      | none =>
        obtain ⟨o, put, rfl⟩ : ∃ o, deferredRtoOrigin a tr = some o ∧ o.seq = y := by
          simpa [earliestRtoPosition, sent] using first
        simp [ordinaryRtoStallSince, origin, put, Option.filter_some]
    rw [retransmissionTimeouts_snoc_other a tr y e noExpiry quiet.2.1, position, first]
    simpa using old.2 y since acked open_ first (clock ▸ began)

end TcpLayerExpiryInTime
