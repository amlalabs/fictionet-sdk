import Http3PushCancellationRules

namespace Http3Spec

theorem client_push_stop_code :
    CanSendCode .client (.stopSending .push) false false .requestCancelled := by
  simp [CanSendCode]

#print axioms client_push_stop_code

end Http3Spec
