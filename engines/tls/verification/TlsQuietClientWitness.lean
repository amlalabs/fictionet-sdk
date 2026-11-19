import TlsQuietClient
import TlsClientFlightWitness

/-! # A witness for `quiet_client_window`

At `mainAuthRun.states 8` (`mFinished`, reachable, the server asked for a
certificate, no early data) every hypothesis of `quiet_client_window` holds:
`ClientMessagesInv` from `reachable_clientMessagesInv`, and the early-data
case is out because the run offered none. So from that state, after any
history, own events reach a state that has sent its Finished and owes QUIC
nothing.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

theorem mFinished_quiet (past : List QuicEvent) :
    ∃ events d, EventPath postCodec crypto postConfig mFinished events d ∧
      OwnEvents postCodec crypto postConfig mFinished past events ∧
      QuietAfter postConfig (past ++ events) d ∧ d.clientFinished = true ∧ d.failed = false := by
  have owes := mFinished_owes
  have inv := reachable_clientMessagesInv mFinished_reachable owes.1 owes.2.1 owes.2.2.1
  have noEarly : ¬ (mFinished.earlyAccepted = true ∧ mFinished.earlyEnded = false) := by
    simp [mFinished, mVerified, mCertified, mRequested, mRecv, commitMessage, applyMessage,
      append, bumpRead, bump, installApplication, setTraffic, pAfterExtensions, pAfterServerHello,
      pAfterHello, shared, start, postConfig, config]
  exact quiet_client_window postSupported inv owes.1 ⟨owes.2.1, owes.2.2.1⟩ owes.2.2.2.1 noEarly past

#print axioms mFinished_quiet

end

end HandshakeExample

end TlsEngine
