import TlsQuietWalk
import TlsQuicH3Example

/-! # A witness for `quiet_client_position` at a real walk (R6)

`h3Service` is a checked QUIC client walk that negotiates `h3`. Its position
8 holds the server's Finished and not the client's own (`clientState6`). Every
hypothesis of `quiet_client_position` is a fact of the service: `h3Supported`,
the client side, `zeroRtt = false`, and the position's own flags. No state
invariant is assumed. -/

namespace TlsEngine.QuicExample.H3

theorem h3_quiet_position :
    ∃ events d, EventPath h3Codec certCrypto h3ClientConfig clientState6 events d ∧
      OwnEvents h3Codec certCrypto h3ClientConfig clientState6 (h3Events.take 8) events ∧
      QuietAfter h3ClientConfig (h3Events.take 8 ++ events) d ∧
      d.clientFinished = true ∧ d.failed = false ∧
      ∀ pre l m post, events = pre ++ .sent l m :: post → l ≠ .initial →
        ∃ s, QuicEvent.secret l true s ∈ h3Events.take 8 ++ pre := by
  have six := clientState6_is
  exact quiet_client_position h3Service h3Supported rfl rfl (p := 8) (c := clientState6) rfl
    ⟨six.2.2.2.2.2.2.1, six.2.2.2.2.2.1⟩ six.2.2.2.2.2.2.2.2.2.1

#print axioms h3_quiet_position

end TlsEngine.QuicExample.H3
