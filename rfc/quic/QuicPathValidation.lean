import QuicProtoSpec

namespace QuicSpec

/- RFC 9000 §8.2.1, verbatim:

   An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
   to at least the smallest allowed maximum datagram size of 1200 bytes,
   unless the anti-amplification limit for the path does not permit
   sending a datagram of this size.  Sending UDP datagrams of this size
   ensures that the network path from the endpoint to the peer can be
   used for QUIC; see Section 14.

   When an endpoint is unable to expand the datagram size to 1200 bytes
   due to the anti-amplification limit, the path MTU will not be
   validated.  To ensure that the path MTU is large enough, the endpoint
   MUST perform a second path validation by sending a PATH_CHALLENGE
   frame in a datagram of at least 1200 bytes.  This additional
   validation can be performed after a PATH_RESPONSE is successfully
   received or when enough bytes have been received on the path that
   sending the larger datagram will not result in exceeding the anti-
   amplification limit.
-/
/-- One datagram this endpoint sent on a network path, as the second path
validation rule reads it. -/
structure PathDatagram where
  /-- It carries a PATH_CHALLENGE frame. -/
  challenge : Bool
  /-- RFC 9000 8.2.1 and 19.17: the actual challenge values carried by
  this sent datagram, for matching subsequent responses. -/
  challengeData : List Bytes
  /-- Its length in bytes. -/
  len : Nat
  /-- When it was sent, the anti-amplification limit allowed a datagram of
  1200 bytes on the path (`AmpAllows c 1200`). -/
  ampAllows1200 : Prop

/- RFC 9000 §8.2.3, verbatim:

   Path validation succeeds when a PATH_RESPONSE frame is received that
   contains the data that was sent in a previous PATH_CHALLENGE frame.
   A PATH_RESPONSE frame received on any network path validates the path
   on which the PATH_CHALLENGE was sent.
-/
/-- RFC 9000 8.2.1 to 8.2.3: path validation observes incoming datagrams
as well as outgoing ones. Received sizes count bytes attributed to this
connection; responses are authenticated PATH_RESPONSE values. -/
inductive PathValidationEvent
  | sent (datagram : PathDatagram)
  | received (size : Nat) (responses : List Bytes)
  /-- RFC 9000 8.2.3: a response can arrive on any path. Such a response
  validates this challenge's path without adding bytes to its budget. -/
  | responseOnOtherPath (data : Bytes)

/- RFC 9000 §8, verbatim:

   The primary defense against amplification attacks is verifying that a
   peer is able to receive packets at the transport address that it
   claims.  Therefore, after receiving packets from an address that is
   not yet validated, an endpoint MUST limit the amount of data it sends
   to the unvalidated address to three times the amount of data received
   from that address.  This limit on the size of responses is known as
   the anti-amplification limit.
-/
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
/-- RFC 9000 8 and 8.2: the path's byte budget, outstanding challenge
values, and requirement for a second validation at the minimum MTU. -/
structure PathValidationState where
  sentBytes : Nat
  receivedBytes : Nat
  addressValidated : Bool
  challenges : List Bytes
  expandedChallenges : List Bytes
  mtuValidated : Bool
  needsExpanded : Bool

/- RFC 9000 §8.2.1, verbatim:

   An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
   to at least the smallest allowed maximum datagram size of 1200 bytes,
   unless the anti-amplification limit for the path does not permit
   sending a datagram of this size.  Sending UDP datagrams of this size
   ensures that the network path from the endpoint to the peer can be
   used for QUIC; see Section 14.
-/
/-- RFC 9000 8.2.1: whether the current path budget allows the expanded
challenge, including the lifting of the limit by a matching response. -/
def PathValidationState.CanExpand (s : PathValidationState) : Prop :=
  s.addressValidated = true ∨ s.sentBytes + 1200 ≤ 3 * s.receivedBytes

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

   Receipt of an acknowledgment for a packet containing a PATH_CHALLENGE
   frame is not adequate validation, since the acknowledgment can be
   spoofed by a malicious peer.
-/
/-- RFC 9000 8.2.1 to 8.2.3: a matching response validates the address;
only sending a challenge in a datagram of at least 1200 bytes discharges
the obligation to initiate validation of the minimum MTU. -/
def PathValidationState.step (s : PathValidationState) : PathValidationEvent → PathValidationState
  | .sent d =>
      { s with
        sentBytes := s.sentBytes + d.len
        challenges := s.challenges ++ d.challengeData
        expandedChallenges := if 1200 ≤ d.len then s.expandedChallenges ++ d.challengeData else s.expandedChallenges
        needsExpanded := if d.challengeData = [] then s.needsExpanded
          else !s.mtuValidated && decide (d.len < 1200) }
  | .received size responses =>
      let mtu := s.mtuValidated || responses.any (fun d => decide (d ∈ s.expandedChallenges))
      { s with
        receivedBytes := s.receivedBytes + size
        addressValidated := s.addressValidated || responses.any (fun d => decide (d ∈ s.challenges))
        mtuValidated := mtu
        needsExpanded := s.needsExpanded && !mtu }
  | .responseOnOtherPath data =>
      let mtu := s.mtuValidated || decide (data ∈ s.expandedChallenges)
      { s with
        addressValidated := s.addressValidated || decide (data ∈ s.challenges)
        mtuValidated := mtu
        needsExpanded := s.needsExpanded && !mtu }

/- RFC 9000 §8, verbatim:

   The primary defense against amplification attacks is verifying that a
   peer is able to receive packets at the transport address that it
   claims.  Therefore, after receiving packets from an address that is
   not yet validated, an endpoint MUST limit the amount of data it sends
   to the unvalidated address to three times the amount of data received
   from that address.  This limit on the size of responses is known as
   the anti-amplification limit.
-/
/- RFC 9000 §8.2, verbatim:

   Path validation is used by both peers during connection migration
   (see Section 9) to verify reachability after a change of address.  In
   path validation, endpoints test reachability between a specific local
   address and a specific peer address, where an address is the 2-tuple
   of IP address and port.
-/
/-- RFC 9000 8.1 and 8.2: complete path history from its initial state;
the client's initial server address is already validated, whereas a new
unvalidated path starts with no amplification credit. -/
def pathValidationState (initiallyValidated : Bool) (h : List PathValidationEvent) : PathValidationState :=
  h.foldl PathValidationState.step ⟨0, 0, initiallyValidated, [], [], false, false⟩

/- RFC 9000 §8.2.1, verbatim:

   When an endpoint is unable to expand the datagram size to 1200 bytes
   due to the anti-amplification limit, the path MTU will not be
   validated.  To ensure that the path MTU is large enough, the endpoint
   MUST perform a second path validation by sending a PATH_CHALLENGE
   frame in a datagram of at least 1200 bytes.  This additional
   validation can be performed after a PATH_RESPONSE is successfully
   received or when enough bytes have been received on the path that
   sending the larger datagram will not result in exceeding the anti-
   amplification limit.
-/
/- RFC 9000 §8.2.3, verbatim:

   If an endpoint sends a PATH_CHALLENGE frame in a datagram that is not
   expanded to at least 1200 bytes and if the response to it validates
   the peer address, the path is validated but not the path MTU.  As a
   result, the endpoint can now send more than three times the amount of
   data that has been received.  However, the endpoint MUST initiate
   another path validation with an expanded datagram to verify that the
   path supports the required MTU.
-/
/-- 8.2.1: "When an endpoint is unable to expand the datagram size to 1200
bytes due to the anti-amplification limit, the path MTU will not be
validated. To ensure that the path MTU is large enough, the endpoint MUST
perform a second path validation by sending a PATH_CHALLENGE frame in a
datagram of at least 1200 bytes. This additional validation can be performed
after a PATH_RESPONSE is successfully received or when enough bytes have
been received on the path that sending the larger datagram will not result
in exceeding the anti-amplification limit." 8.2.3: "the endpoint MUST
initiate another path validation with an expanded datagram to verify that
the path supports the required MTU."

`h` is the complete send and receive history of this path. Once the
address is validated or enough bytes have arrived, a pending second
validation requires a later expanded challenge even if the endpoint would
otherwise send nothing. A still-blocked budget cannot require an illegal
transmission. A successful response to an already sent expanded challenge
also satisfies the MTU requirement, including when that response arrives
after a later small probe (8.2.3). -/
def PathMtuRevalidated (initiallyValidated : Bool) (h : List PathValidationEvent) : Prop :=
  (∀ i d, h[i]? = some (.sent d) →
    (d.challenge = true ↔ d.challengeData ≠ []) ∧
    (∀ data ∈ d.challengeData, data.length = 8) ∧
    (d.ampAllows1200 ↔ (pathValidationState initiallyValidated (h.take i)).CanExpand)) ∧
  (∀ i, i ≤ h.length →
    (pathValidationState initiallyValidated (h.take i)).needsExpanded = true →
    (pathValidationState initiallyValidated (h.take i)).CanExpand →
    (∃ j d, i ≤ j ∧ h[j]? = some (.sent d) ∧ d.challengeData ≠ [] ∧ 1200 ≤ d.len) ∨
    (∃ j, i ≤ j ∧ j ≤ h.length ∧ (pathValidationState initiallyValidated (h.take j)).mtuValidated = true))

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

