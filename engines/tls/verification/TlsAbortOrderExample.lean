import TlsKeyUpdateExample
import TlsFlightEnabled
import TlsAbortOrder

/-! # Decision 5 on a real run

`mHeld` (the Rust lane's counterexample state): the client of `mainAuthRun`
holds its Certificate record for `.flush`. An internal failure there is
`Abort.held`: no alert, the held record dropped. After the flush, the same
failure seals its alert under the key the Certificate record advanced, one
sequence number later.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-! ## 1. `mHeld` -/

section Held

attribute [local simp] postConfig config start shared pAfterHello
  pAfterServerHello pAfterExtensions readTraffic writeTraffic recordTraffic trafficSuite
attribute [local simp] mRecv mRequested mCertified mVerified mFinished
  commitMessage applyMessage append bumpRead bump installApplication setTraffic

theorem mHeld_failed : mHeld.failed = false := by
  simp [mHeld, bumpWrite]

theorem mHeld_writeClosed : mHeld.writeClosed = false := by
  simp [mHeld, bumpWrite]

theorem mHeld_holds : mHeld.outgoing.any Effect.isWire = true := by
  simp [mHeld, heldEffects, Effect.isWire]

/-- An internal failure with the Certificate record held sends no alert. -/
theorem mHeld_internalFailure :
    Step postCodec crypto postConfig mHeld .internalFailure (erase mHeld)
      [.log 80, .failed 80, .closeWrite] :=
  Step.internalFailure _ _ _ mHeld_failed
    (Abort.held _ _ mHeld_writeClosed mHeld_holds)

/-- And it is the only internal failure there. -/
theorem mHeld_internalFailure_only {d : State} {effects : List Effect}
    (step : Step postCodec crypto postConfig mHeld .internalFailure d effects) :
    effects = [.log 80, .failed 80, .closeWrite] := by
  cases step with
  | internalFailure =>
    rename_i abort
    rcases reachable_abort_alert postSupported mHeld_reachable mHeld_failed
      mHeld_writeClosed abort with ⟨nothing, _⟩ | ⟨_, shape⟩
    · rw [mHeld_holds] at nothing; cases nothing
    · exact shape

/-- After the flush. -/
def mFlushed : State := { mHeld with outgoing := [] }

theorem mFlushed_reachable : Reachable postCodec crypto postConfig ⟨mFlushed, []⟩ := by
  have flush := Step.flush (w := postCodec) (k := crypto) (cfg := postConfig) mHeld
    heldEffects [] mHeld_failed (by simp [heldEffects]) (by simp [mHeld])
  have t := Transition.input mHeld mFlushed [] heldEffects .flush flush
    (by simp [heldEffects, compatibilityEffects, messageEffects, postConfig, config])
  rw [queueAfter_nil] at t
  exact (Path.drain postCodec crypto postConfig mFlushed heldEffects).reachable
    (Reachable.step mHeld_reachable t)

/-- After the flush, an internal failure seals its alert, and every internal
failure there does. -/
theorem mFlushed_internalFailure :
    (∃ sealed wire, SendRecord postCodec crypto postConfig mFlushed 21
        (Tls.alertG.enc ⟨2, 80⟩) sealed wire ∧
      Step postCodec crypto postConfig mFlushed .internalFailure (erase mFlushed)
        [.wire wire, .log 80, .failed 80, .closeWrite]) ∧
    ∀ d effects, Step postCodec crypto postConfig mFlushed .internalFailure d effects →
      ∃ wire, effects = [.wire wire, .log 80, .failed 80, .closeWrite] := by
  constructor
  · obtain ⟨sealed, wire, record⟩ := reachable_alert_record postSupported mFlushed_reachable
      mHeld_failed mHeld_writeClosed ⟨2, 80⟩
    exact ⟨sealed, wire, record, Step.internalFailure _ _ _ mHeld_failed
      (Abort.alert _ sealed 80 wire mHeld_writeClosed rfl record)⟩
  · intro d effects step
    cases step with
    | internalFailure =>
      rename_i abort
      rcases reachable_abort_alert postSupported mFlushed_reachable mHeld_failed
        mHeld_writeClosed abort with ⟨_, wire, shape⟩ | ⟨held, _⟩
      · exact ⟨wire, shape⟩
      · cases held

/-- The alert after the flush is sealed one record after the held
Certificate record, under the same key. -/
theorem mFlushed_alert_key :
    recordTraffic postConfig mFlushed 21 =
      { recordTraffic postConfig mFinished 22 with
        sequence := (recordTraffic postConfig mFinished 22).sequence + 1 } := by
  simp [mFlushed, mHeld, bumpWrite]

end Held

#print axioms mHeld_internalFailure_only
#print axioms mFlushed_internalFailure
#print axioms mFlushed_alert_key

end

end HandshakeExample

end TlsEngine
