import Http3EngineSpec.ProtocolStepLifting

namespace Http3Spec

theorem push_id_allowed (connection : ConnState) (push : Nat)
    (within : beyondMaxPushId connection.maxPushId push = false)
    (unused : push ∉ connection.pushStreamIds)
    (clear : (goawayCovers connection.sentGoaway push ||
      pushUnusable connection.promised push connection.pushUsability) = false) :
    Allowed (step connection .awaitingPushId (.pushId push)) .ok := by
  rw [step_checked_stream _ _ (.pushId push) trivial]
  have conditions := Bool.or_eq_false_iff.mp clear
  cases method : promisedMethod connection.promised push <;>
    simp [refreshStream, checkedStreamStep, checkPushResult, streamStep, within, unused,
      deferredPushCheck, method, Allowed, errIf, conditions.1, conditions.2]

theorem push_id_cancel_allowed (connection : ConnState) (push : Nat)
    (within : beyondMaxPushId connection.maxPushId push = false)
    (unused : push ∉ connection.pushStreamIds) :
    Allowed (step connection .awaitingPushId (.pushId push))
      (.reject (some H3Error.requestCancelled.code)) := by
  rw [step_checked_stream _ _ (.pushId push) trivial]
  cases method : promisedMethod connection.promised push <;>
    simp [refreshStream, checkedStreamStep, checkPushResult, streamStep, within, unused,
      deferredPushCheck, method, Allowed, errIf, H3Error.code, knownErrorCode,
      H3Error.all, CanSendCode, varintMax, Wire.Varint.max]

#print axioms push_id_allowed
#print axioms push_id_cancel_allowed

end Http3Spec
