import Quic.Witnesses.Fixtures

section

namespace QuicSpec
/- RFC 9000 §8.2.3, verbatim:

   If an endpoint sends a PATH_CHALLENGE frame in a datagram that is not
   expanded to at least 1200 bytes and if the response to it validates
   the peer address, the path is validated but not the path MTU.  As a
   result, the endpoint can now send more than three times the amount of
   data that has been received.  However, the endpoint MUST initiate
   another path validation with an expanded datagram to verify that the
   path supports the required MTU.
-/
/-- RFC 9000 8.2.3: a response to a small challenge lifts amplification
limits but leaves the expanded validation due even with no later send. -/
example :
    let s := pathValidationState false [
      .received 40 [],
      .sent ⟨true, [ofHex "0000000000000000"], 100, False⟩,
      .received 100 [ofHex "0000000000000000"]]
    s.needsExpanded = true ∧ s.CanExpand := by
  dsimp only
  unfold PathValidationState.CanExpand
  decide

/- RFC 9000 §8.2.3, verbatim:

   Path validation succeeds when a PATH_RESPONSE frame is received that
   contains the data that was sent in a previous PATH_CHALLENGE frame.
   A PATH_RESPONSE frame received on any network path validates the path
   on which the PATH_CHALLENGE was sent.

   If an endpoint sends a PATH_CHALLENGE frame in a datagram that is not
   expanded to at least 1200 bytes and if the response to it validates
   the peer address, the path is validated but not the path MTU.  As a
   result, the endpoint can now send more than three times the amount of
   data that has been received.  However, the endpoint MUST initiate
   another path validation with an expanded datagram to verify that the
   path supports the required MTU.
-/
/-- RFC 9000 8.2.3: an expanded probe's delayed response validates the
MTU even if a small probe was sent in the meantime. -/
example :
    let s := pathValidationState false [
      .received 400 [],
      .sent ⟨true, [ofHex "0000000000000000"], 1200, True⟩,
      .received 100 [],
      .sent ⟨true, [ofHex "0100000000000000"], 100, False⟩,
      .received 100 [ofHex "0000000000000000"]]
    s.mtuValidated = true ∧ s.needsExpanded = false := by decide

end QuicSpec

end

section

namespace QuicSpec.Satisfiable
open QuicSpec QuicSpec.WireProofs
/-- Where the RFC requires an endpoint to act, the endpoint that does
nothing breaks the rule:
* RFC 9000 19.17: no PATH_RESPONSE to a PATH_CHALLENGE;
* RFC 9001 4.1.2: no HANDSHAKE_DONE from a server whose handshake is
  complete;
* RFC 9000 13.2.1: no acknowledgment of an ack-eliciting packet;
* RFC 9000 2.2: received bytes that can never be delivered;
* RFC 9000 8.2.1, 8.2.3: no second, expanded path validation after a small
  one validated the address;
* RFC 9002 6.2.4: no probe when the PTO expires (and nothing declared
  lost). -/
theorem do_nothing_fails :
    ¬ FrameResponsesOk clientRecv (.pathChallenge challenge) [] ∧
    ¬ Connection.HandshakeDoneSent .server true [] ∧
    ¬ Connection.AckSentInTime .oneRtt 25 10 none ∧
    ¬ Streams.DeliveryAvailable streamBytes (fun n => n = 0) ∧
    ¬ PathMtuRevalidated false smallOnly ∧
    ¬ Recovery.ProbeOk .appData [] false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h.1 _ .pathResponse
    simp at this
  · intro h
    obtain ⟨p, rest, e, -⟩ := (h ⟨rfl, rfl⟩).1
    cases e
  · intro h
    obtain ⟨t, e, -⟩ := h
    cases e
  · intro h
    have := h 3 (fun i lt => by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [streamBytes, request])
    simp at this
  · intro h
    rcases h.2 3 (by simp [smallOnly]) (by decide) (by
      unfold PathValidationState.CanExpand
      decide) with ⟨j, d, le, hj, _, big⟩ | ⟨j, le, hj, mtu⟩
    · have : j = 3 ∨ 3 < j := by omega
      rcases this with rfl | lt
      · simp [smallOnly] at hj
      · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
        have h3 : j < 3 := by simpa [smallOnly] using hlt
        omega
    · have : j = 3 := by simp [smallOnly] at hj; omega
      subst this
      revert mtu
      decide
  · intro h
    simp [Recovery.ProbeOk] at h

end QuicSpec.Satisfiable

end
